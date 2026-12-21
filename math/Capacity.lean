import math.Composite

/-!
# Quantum theory passes the tests of Part one

Part one of the page starts from a list of rules and ends with the textbook theory:
states are density matrices, reversible changes are unitary matrices, and probabilities come
from the trace rule. This file checks the other direction for some of those rules. It starts
from the textbook theory of a system with `N` levels and proves that the rules hold.

* The capacity of `N` levels. `capacity_le`: no measurement tells more than `N` pure states of
  an `N`-level system apart perfectly. `capacity_le_mixed`: the same for any states, pure or
  mixed. `capacity_attained`, `capacity_le_mixed_attained`: `N` states can be told apart. (The
  finite state geometry rule of the page is a different statement, that a state is fixed by
  finitely many numbers; see `Symmetries.FiniteShape`.)
* Valid odds. `born_probability_valid`: the trace rule `P(E) = tr(ρE)` always returns
  a real number between 0 and 1. `probabilities_sum_to_one`: the chances of the outcomes of
  one measurement add up to 1.
* Reversible changes. `unitary_keeps_states`, `unitary_keeps_probabilities`: a unitary matrix
  sends states to states, keeps pure states pure, and changes no probability when the state
  and the measurement are changed together.
* Step 5. `chsh_product_states`, `chsh_separable`: a pair prepared without entanglement never
  beats the bound 2 in the CHSH game, even with shared randomness, for sharp measurements with
  readings `±1`. `chsh_product_states_unsharp`, `chsh_separable_unsharp`: the same for any
  two-outcome measurements, with observables between `-1` and `1`.

Conventions. A state is a matrix `ρ` that is positive semidefinite with trace 1. An outcome of
a measurement is a matrix `E` with `E` and `1 - E` positive semidefinite. A pure state is a
column of numbers `ψ`, and the chance of the outcome `E` in the state `ψ` is
`star ψ ⬝ᵥ (E *ᵥ ψ)`.
-/

namespace Theory.Capacity

open Matrix
open scoped ComplexOrder MatrixOrder Kronecker

/-! ## An `N`-level system holds exactly `N` distinguishable states -/

/-- **The capacity of `N` levels, the upper bound.** Take a system with `N` levels, `k` pure
states `ψ i`, and `k` outcomes `E j` of one measurement. Suppose the measurement tells the
states apart perfectly: in the state `ψ i` the outcome `E i` is certain, and every other
outcome is impossible. Then
`k ≤ N`. A system with `N` levels never holds more than `N` perfectly distinguishable
pure states. `capacity_le_mixed` extends this to mixed states. -/
theorem capacity_le {N k : ℕ} (ψ : Fin k → (Fin N → ℂ)) (E : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hE : ∀ j, (E j).PosSemidef)
    (hyes : ∀ i, star (ψ i) ⬝ᵥ (E i *ᵥ ψ i) = 1)
    (hno : ∀ i j, i ≠ j → star (ψ i) ⬝ᵥ (E j *ᵥ ψ i) = 0) : k ≤ N := by
  -- an impossible outcome sends the state to zero
  have hzero : ∀ i j, i ≠ j → E j *ᵥ ψ i = 0 := fun i j hij =>
    ((hE j).dotProduct_mulVec_zero_iff (ψ i)).mp (hno i j hij)
  -- a certain outcome does not
  have hne : ∀ j, E j *ᵥ ψ j ≠ 0 := by
    intro j h0
    have h1 := hyes j
    rw [h0, dotProduct_zero] at h1
    exact zero_ne_one h1
  -- so no state is a combination of the others
  have hli : LinearIndependent ℂ ψ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hsum : ∑ i, E j *ᵥ (c i • ψ i) = E j *ᵥ (c j • ψ j) :=
      Finset.sum_eq_single j
        (fun i _ hij => by rw [Matrix.mulVec_smul, hzero i j hij, smul_zero])
        (fun hj => absurd (Finset.mem_univ j) hj)
    have h1 : E j *ᵥ (∑ i, c i • ψ i) = c j • (E j *ᵥ ψ j) := by
      rw [Matrix.mulVec_sum, hsum, Matrix.mulVec_smul]
    rw [hc, Matrix.mulVec_zero] at h1
    rcases smul_eq_zero.mp h1.symm with h | h
    · exact h
    · exact absurd h (hne j)
  have hcard := hli.fintype_card_le_finrank
  simpa using hcard

/-- **The capacity of `N` levels, the bound is reached.** A system with `N` levels has `N`
states and one measurement with `N` outcomes that tells them apart perfectly. The outcomes
are valid: each is positive and together they add up to the identity. With `capacity_le` this
says that `N` levels means exactly `N` perfectly distinguishable states. -/
theorem capacity_attained (N : ℕ) :
    ∃ (ψ : Fin N → (Fin N → ℂ)) (E : Fin N → Matrix (Fin N) (Fin N) ℂ),
      (∀ j, (E j).PosSemidef) ∧ (∑ j, E j = 1) ∧
      (∀ i, star (ψ i) ⬝ᵥ (E i *ᵥ ψ i) = 1) ∧
      (∀ i j, i ≠ j → star (ψ i) ⬝ᵥ (E j *ᵥ ψ i) = 0) := by
  have key : ∀ i j : Fin N,
      star (Pi.single i (1 : ℂ) : Fin N → ℂ) ⬝ᵥ
          (Matrix.single j j (1 : ℂ) *ᵥ (Pi.single i (1 : ℂ) : Fin N → ℂ))
        = if i = j then 1 else 0 := by
    intro i j
    rw [Matrix.single_mulVec_eq, dotProduct_smul, dotProduct_single_one]
    by_cases h : i = j
    · subst h
      simp
    · simp [h]
  refine ⟨fun i => Pi.single i 1, fun j => Matrix.single j j 1, ?_, Matrix.sum_single_one,
    ?_, ?_⟩
  · intro j
    show (Matrix.single j j (1 : ℂ)).PosSemidef
    rw [← Matrix.diagonal_single]
    refine Matrix.PosSemidef.diagonal fun l => ?_
    by_cases h : l = j
    · subst h
      simp
    · simp [Pi.single_eq_of_ne h]
  · intro i
    exact (key i i).trans (if_pos rfl)
  · intro i j hij
    exact (key i j).trans (if_neg hij)

/-- The counting step behind both capacity bounds. If `k` vectors `ψ i` and `k` matrices `E j`
satisfy `E j ψ i = 0` for `i ≠ j` and `E i ψ i ≠ 0`, the vectors are linearly independent,
so `k ≤ N`. -/
theorem card_le_of_separating {N k : ℕ} (ψ : Fin k → (Fin N → ℂ))
    (E : Fin k → Matrix (Fin N) (Fin N) ℂ) (hzero : ∀ i j, i ≠ j → E j *ᵥ ψ i = 0)
    (hne : ∀ j, E j *ᵥ ψ j ≠ 0) : k ≤ N := by
  have hli : LinearIndependent ℂ ψ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hsum : ∑ i, E j *ᵥ (c i • ψ i) = E j *ᵥ (c j • ψ j) :=
      Finset.sum_eq_single j
        (fun i _ hij => by rw [Matrix.mulVec_smul, hzero i j hij, smul_zero])
        (fun hj => absurd (Finset.mem_univ j) hj)
    have h1 : E j *ᵥ (∑ i, c i • ψ i) = c j • (E j *ᵥ ψ j) := by
      rw [Matrix.mulVec_sum, hsum, Matrix.mulVec_smul]
    rw [hc, Matrix.mulVec_zero] at h1
    rcases smul_eq_zero.mp h1.symm with h | h
    · exact h
    · exact absurd h (hne j)
  have hcard := hli.fintype_card_le_finrank
  simpa using hcard

/-- Two positive semidefinite matrices whose product has trace zero multiply to zero. Write
`ρ = Rᴴ R` and `E = Sᴴ S`. Then `tr(ρ E)` is the sum of the squared sizes of the entries of
`R Sᴴ`, so `R Sᴴ = 0`, and `E ρ = Sᴴ (R Sᴴ)ᴴ R = 0`. -/
theorem mul_eq_zero_of_trace_mul_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    (ρ E : Matrix n n ℂ)
    (hρ : ρ.PosSemidef) (hE : E.PosSemidef) (h : (ρ * E).trace = 0) : E * ρ = 0 := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hE.nonneg
  simp only [Matrix.star_eq_conjTranspose] at h ⊢
  have h1 : (Rᴴ * R * (Sᴴ * S)).trace = ((R * Sᴴ)ᴴ * (R * Sᴴ)).trace := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [show Rᴴ * R * (Sᴴ * S) = (Rᴴ * R * Sᴴ) * S by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at h
  have h2 : S * Rᴴ = 0 := by
    rw [← Matrix.conjTranspose_conjTranspose (S * Rᴴ), Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, h, Matrix.conjTranspose_zero]
  calc Sᴴ * S * (Rᴴ * R) = Sᴴ * (S * Rᴴ) * R := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h2, Matrix.mul_zero, Matrix.zero_mul]

/-- **The capacity of `N` levels, for mixed states.** Take a system with `N` levels, `k` states
`ρ i` (positive semidefinite matrices), and `k` outcomes `E j` of one measurement (positive
semidefinite matrices). Suppose the measurement tells the states apart perfectly: in the state
`ρ i` the outcome `E i` has chance `tr(ρ i E i) = 1`, and every other outcome has chance 0.
Then `k ≤ N`. This extends `capacity_le` from pure states to all states. The trace of `ρ i`
and the sum of the outcomes are not needed for the bound. -/
theorem capacity_le_mixed {N k : ℕ} (ρ E : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hρ : ∀ i, (ρ i).PosSemidef) (hE : ∀ j, (E j).PosSemidef)
    (hyes : ∀ i, (ρ i * E i).trace = 1) (hno : ∀ i j, i ≠ j → (ρ i * E j).trace = 0) :
    k ≤ N := by
  -- an impossible outcome kills the state
  have hzero : ∀ i j, i ≠ j → E j * ρ i = 0 := fun i j hij =>
    mul_eq_zero_of_trace_mul_eq_zero _ _ (hρ i) (hE j) (hno i j hij)
  -- a certain outcome does not, so some column of the state survives it
  have hex : ∀ i, ∃ u, E i *ᵥ (ρ i *ᵥ u) ≠ 0 := by
    intro i
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have h0 : E i * ρ i = 0 := by
      rw [Matrix.ext_iff_mulVec]
      intro v
      rw [← Matrix.mulVec_mulVec, hcon v, Matrix.zero_mulVec]
    have h1 := hyes i
    rw [Matrix.trace_mul_comm, h0, Matrix.trace_zero] at h1
    exact zero_ne_one h1
  choose u hu using hex
  refine card_le_of_separating (fun i => ρ i *ᵥ u i) E (fun i j hij => ?_) hu
  rw [Matrix.mulVec_mulVec, hzero i j hij, Matrix.zero_mulVec]

/-- **The mixed-state capacity bound is reached.** The hypotheses of `capacity_le_mixed` hold
with `k = N`: take `ρ i = E i =` the projection onto the `i`-th level. So the bound `k ≤ N` is
sharp and the hypotheses are not vacuous. -/
theorem capacity_le_mixed_attained (N : ℕ) :
    ∃ ρ E : Fin N → Matrix (Fin N) (Fin N) ℂ,
      (∀ i, (ρ i).PosSemidef) ∧ (∀ j, (E j).PosSemidef) ∧
      (∀ i, (ρ i * E i).trace = 1) ∧ (∀ i j, i ≠ j → (ρ i * E j).trace = 0) := by
  have hpsd : ∀ j : Fin N, (Matrix.single j j (1 : ℂ)).PosSemidef := by
    intro j
    rw [← Matrix.diagonal_single]
    refine Matrix.PosSemidef.diagonal fun l => ?_
    by_cases h : l = j
    · subst h
      simp
    · simp [h]
  refine ⟨fun i => Matrix.single i i 1, fun j => Matrix.single j j 1, hpsd, hpsd, ?_, ?_⟩
  · intro i
    simp [Matrix.single_mul_single_same, Matrix.trace_single_eq_same]
  · intro i j hij
    simp [hij]

/-! ## The trace rule gives valid odds -/

section Born

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The trace of the product of two positive matrices is a real number that is not negative.
This is the fact behind every probability in quantum theory. -/
theorem trace_mul_posSemidef_nonneg (ρ E : Matrix n n ℂ) (hρ : ρ.PosSemidef)
    (hE : E.PosSemidef) : 0 ≤ ((ρ * E).trace).re ∧ ((ρ * E).trace).im = 0 := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hE.nonneg
  have h1 : (ρ * (star B * B)).trace = (B * ρ * Bᴴ).trace := by
    rw [Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm (ρ * Bᴴ) B,
      ← Matrix.mul_assoc]
  have h2 : 0 ≤ (B * ρ * Bᴴ).trace := (hρ.mul_mul_conjTranspose_same B).trace_nonneg
  rw [h1]
  exact ⟨(Complex.nonneg_iff.mp h2).1, (Complex.nonneg_iff.mp h2).2.symm⟩

/-- **The trace rule is a valid rule for odds.** Let `ρ` be a state and `E` an outcome of a
measurement. Then `P(E) = tr(ρ E)` is a real number between 0 and 1. -/
theorem born_probability_valid (ρ E : Matrix n n ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hE : E.PosSemidef) (hE1 : (1 - E).PosSemidef) :
    0 ≤ ((ρ * E).trace).re ∧ ((ρ * E).trace).re ≤ 1 ∧ ((ρ * E).trace).im = 0 := by
  obtain ⟨h1, h2⟩ := trace_mul_posSemidef_nonneg ρ E hρ hE
  obtain ⟨h3, _⟩ := trace_mul_posSemidef_nonneg ρ (1 - E) hρ hE1
  have h4 : (ρ * (1 - E)).trace = 1 - (ρ * E).trace := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, htr]
  rw [h4, Complex.sub_re, Complex.one_re] at h3
  exact ⟨h1, by linarith, h2⟩

/-- **The odds of one measurement add up to one.** If the outcomes `E a` of a measurement add
up to the identity, their chances in any state add up to 1. -/
theorem probabilities_sum_to_one {ι : Type*} [Fintype ι] (ρ : Matrix n n ℂ)
    (htr : ρ.trace = 1) (E : ι → Matrix n n ℂ) (hsum : ∑ a, E a = 1) :
    ∑ a, (ρ * E a).trace = 1 := by
  rw [← Matrix.trace_sum, ← Matrix.mul_sum, hsum, Matrix.mul_one, htr]

/-! ## Reversible changes keep states valid -/

/-- **A reversible change sends states to states.** Let `U` be unitary and `ρ` a state. Then
`U ρ Uᴴ` is again a state. It also has the same purity `tr(ρ²)`, so a pure state stays pure
and a mixed state stays mixed. -/
theorem unitary_keeps_states (U ρ : Matrix n n ℂ) (hU : Uᴴ * U = 1) (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) :
    (U * ρ * Uᴴ).PosSemidef ∧ (U * ρ * Uᴴ).trace = 1 ∧
      ((U * ρ * Uᴴ) * (U * ρ * Uᴴ)).trace = (ρ * ρ).trace := by
  refine ⟨hρ.mul_mul_conjTranspose_same U, ?_, ?_⟩
  · rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, htr]
  · have h : U * ρ * Uᴴ * (U * ρ * Uᴴ) = U * (ρ * ρ) * Uᴴ := by
      calc U * ρ * Uᴴ * (U * ρ * Uᴴ) = U * ρ * (Uᴴ * U) * ρ * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * (ρ * ρ) * Uᴴ := by rw [hU, Matrix.mul_one, Matrix.mul_assoc U ρ ρ]
    rw [h, Matrix.trace_mul_cycle, hU, Matrix.one_mul]

/-- **A reversible change alters no probability.** Change the state and the measurement by the
same unitary matrix. Every chance stays what it was. -/
theorem unitary_keeps_probabilities (U ρ E : Matrix n n ℂ) (hU : Uᴴ * U = 1) :
    (U * ρ * Uᴴ * (U * E * Uᴴ)).trace = (ρ * E).trace := by
  have h : U * ρ * Uᴴ * (U * E * Uᴴ) = U * (ρ * E) * Uᴴ := by
    calc U * ρ * Uᴴ * (U * E * Uᴴ) = U * ρ * (Uᴴ * U) * E * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (ρ * E) * Uᴴ := by rw [hU, Matrix.mul_one, Matrix.mul_assoc U ρ E]
  rw [h, Matrix.trace_mul_cycle, hU, Matrix.one_mul]

/-- A yes-or-no question has an average between -1 and 1. Here `A` is an observable with
readings `+1` and `-1` (it is Hermitian and squares to one) and `α` is a state. The average
`tr(α A)` is a real number of size at most one. -/
theorem expectation_bound (α A : Matrix n n ℂ) (hα : α.PosSemidef) (htr : α.trace = 1)
    (hA : A.IsHermitian) (hA2 : A * A = 1) :
    |((α * A).trace).re| ≤ 1 ∧ ((α * A).trace).im = 0 := by
  have hminus : (1 - A)ᴴ * (1 - A) = (1 - A) + (1 - A) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hA.eq]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hA2]
    abel
  have hplus : (1 + A)ᴴ * (1 + A) = (1 + A) + (1 + A) := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hA.eq]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hA2]
    abel
  obtain ⟨h1, h2⟩ := trace_mul_posSemidef_nonneg α _ hα
    (Matrix.posSemidef_conjTranspose_mul_self (1 - A))
  obtain ⟨h3, _⟩ := trace_mul_posSemidef_nonneg α _ hα
    (Matrix.posSemidef_conjTranspose_mul_self (1 + A))
  have tminus : (α * ((1 - A) + (1 - A))).trace
      = (1 - (α * A).trace) + (1 - (α * A).trace) := by
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, htr]
  have tplus : (α * ((1 + A) + (1 + A))).trace
      = (1 + (α * A).trace) + (1 + (α * A).trace) := by
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_add, Matrix.mul_one, Matrix.trace_add, htr]
  rw [hminus, tminus, Complex.add_re, Complex.sub_re, Complex.one_re] at h1
  rw [hminus, tminus, Complex.add_im, Complex.sub_im, Complex.one_im] at h2
  rw [hplus, tplus, Complex.add_re, Complex.add_re, Complex.one_re] at h3
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩

omit [DecidableEq n] in
/-- Mixing cannot raise an average. If every state `ρ k` of a list gives an average of size
at most `c` for the quantity `C`, so does any mixture of the list with weights `p k`. -/
theorem mixture_bound {κ : Type*} [Fintype κ] (p : κ → ℝ) (hp : ∀ k, 0 ≤ p k)
    (hp1 : ∑ k, p k = 1) (ρ : κ → Matrix n n ℂ) (C : Matrix n n ℂ) (c : ℝ)
    (h : ∀ k, |((ρ k * C).trace).re| ≤ c) :
    |(((∑ k, p k • ρ k) * C).trace).re| ≤ c := by
  have hsum : (((∑ k, p k • ρ k) * C).trace).re = ∑ k, p k * ((ρ k * C).trace).re := by
    rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
  rw [hsum]
  calc |∑ k, p k * ((ρ k * C).trace).re| ≤ ∑ k, |p k * ((ρ k * C).trace).re| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, p k * c := Finset.sum_le_sum fun k _ => by
        rw [abs_mul, abs_of_nonneg (hp k)]
        exact mul_le_mul_of_nonneg_left (h k) (hp k)
    _ = c := by rw [← Finset.sum_mul, hp1, one_mul]

end Born

/-! ## Step 5: without entanglement the CHSH bound holds -/

/-- The CHSH bound for four numbers. If `a`, `a'`, `b`, `b'` all have size at most one, the
CHSH combination has size at most two. -/
theorem chsh_real (a a' b b' : ℝ) (ha : |a| ≤ 1) (ha' : |a'| ≤ 1) (hb : |b| ≤ 1)
    (hb' : |b'| ≤ 1) : |a * b + a * b' + a' * b - a' * b'| ≤ 2 := by
  have h1 : |a * (b + b')| ≤ |b + b'| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ha
  have h2 : |a' * (b - b')| ≤ |b - b'| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ha'
  have h3 : |b + b'| + |b - b'| ≤ 2 := by
    rw [abs_le] at hb hb'
    rcases abs_cases (b + b') with ⟨h, _⟩ | ⟨h, _⟩ <;>
      rcases abs_cases (b - b') with ⟨h', _⟩ | ⟨h', _⟩ <;> linarith
  have e : a * b + a * b' + a' * b - a' * b' = a * (b + b') + a' * (b - b') := by ring
  rw [e]
  exact (abs_add_le _ _).trans (by linarith)

section CHSH

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [DecidableEq m] [DecidableEq n] in
/-- For a pair of systems prepared separately, the average of a product is the product of the
averages. -/
theorem trace_kronecker_mul (α A : Matrix m m ℂ) (β B : Matrix n n ℂ) :
    ((α ⊗ₖ β) * (A ⊗ₖ B)).trace = (α * A).trace * (β * B).trace := by
  exact Theory.Composite.product_correlations_factorize α A β B

/-- **No entanglement, no violation: product states.** Alice holds a state `α` and Bob holds
a state `β`, prepared separately. Each of them picks one of two sharp yes-or-no measurements
with readings `+1` and `-1` (`A * A = 1`). Then the CHSH combination of the four average
products has size at most 2. For any two-outcome measurements see `chsh_product_states_unsharp`.
-/
theorem chsh_product_states (α : Matrix m m ℂ) (β : Matrix n n ℂ)
    (hα : α.PosSemidef) (hαtr : α.trace = 1) (hβ : β.PosSemidef) (hβtr : β.trace = 1)
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ)
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian) (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hA₀sq : A₀ * A₀ = 1) (hA₁sq : A₁ * A₁ = 1) (hB₀sq : B₀ * B₀ = 1) (hB₁sq : B₁ * B₁ = 1) :
    |(((α ⊗ₖ β) * (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace).re| ≤ 2 := by
  obtain ⟨ha₀, ia₀⟩ := expectation_bound α A₀ hα hαtr hA₀ hA₀sq
  obtain ⟨ha₁, ia₁⟩ := expectation_bound α A₁ hα hαtr hA₁ hA₁sq
  obtain ⟨hb₀, ib₀⟩ := expectation_bound β B₀ hβ hβtr hB₀ hB₀sq
  obtain ⟨hb₁, ib₁⟩ := expectation_bound β B₁ hβ hβtr hB₁ hB₁sq
  have key : ((α ⊗ₖ β) * (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace
      = (α * A₀).trace * (β * B₀).trace + (α * A₀).trace * (β * B₁).trace
        + (α * A₁).trace * (β * B₀).trace - (α * A₁).trace * (β * B₁).trace := by
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_add, trace_kronecker_mul, trace_kronecker_mul, trace_kronecker_mul,
      trace_kronecker_mul]
  have hre : ((α * A₀).trace * (β * B₀).trace + (α * A₀).trace * (β * B₁).trace
        + (α * A₁).trace * (β * B₀).trace - (α * A₁).trace * (β * B₁).trace).re
      = ((α * A₀).trace).re * ((β * B₀).trace).re + ((α * A₀).trace).re * ((β * B₁).trace).re
        + ((α * A₁).trace).re * ((β * B₀).trace).re
        - ((α * A₁).trace).re * ((β * B₁).trace).re := by
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, ia₀, ia₁, ib₀, ib₁, mul_zero,
      sub_zero]
  rw [key, hre]
  exact chsh_real _ _ _ _ ha₀ ha₁ hb₀ hb₁

/-- **No entanglement, no violation: mixtures.** Let the pair be in any mixture of separately
prepared states: with chance `p k` Alice holds `α k` and Bob holds `β k`. This covers every
preparation that uses shared randomness and no entanglement. Then the CHSH combination still
has size at most 2, for sharp measurements with readings `±1`. Step 5's quantum value `2√2`
therefore needs entanglement. `chsh_separable_unsharp` drops the sharpness. -/
theorem chsh_separable {κ : Type*} [Fintype κ] (p : κ → ℝ) (hp : ∀ k, 0 ≤ p k)
    (hp1 : ∑ k, p k = 1) (α : κ → Matrix m m ℂ) (β : κ → Matrix n n ℂ)
    (hα : ∀ k, (α k).PosSemidef) (hαtr : ∀ k, (α k).trace = 1)
    (hβ : ∀ k, (β k).PosSemidef) (hβtr : ∀ k, (β k).trace = 1)
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ)
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian) (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hA₀sq : A₀ * A₀ = 1) (hA₁sq : A₁ * A₁ = 1) (hB₀sq : B₀ * B₀ = 1) (hB₁sq : B₁ * B₁ = 1) :
    |(((∑ k, p k • (α k ⊗ₖ β k)) *
        (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace).re| ≤ 2 :=
  mixture_bound p hp hp1 (fun k => α k ⊗ₖ β k) _ 2 fun k =>
    chsh_product_states (α k) (β k) (hα k) (hαtr k) (hβ k) (hβtr k) A₀ A₁ B₀ B₁
      hA₀ hA₁ hB₀ hB₁ hA₀sq hA₁sq hB₀sq hB₁sq

end CHSH

/-! ### Any two-outcome measurement, not only sharp ones -/

section Unsharp

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A yes-or-no question with readings in `[-1, 1]` has an average between -1 and 1. Here `A`
is any observable with `-1 ≤ A ≤ 1`, that is `1 - A` and `1 + A` positive semidefinite. This
covers every two-outcome measurement: with outcome matrices `E` and `1 - E`, the observable is
`A = 2E - 1`. The average `tr(α A)` is a real number of size at most one. -/
theorem expectation_bound_of_le (α A : Matrix n n ℂ) (hα : α.PosSemidef) (htr : α.trace = 1)
    (hminus : (1 - A).PosSemidef) (hplus : (1 + A).PosSemidef) :
    |((α * A).trace).re| ≤ 1 ∧ ((α * A).trace).im = 0 := by
  obtain ⟨h1, h2⟩ := trace_mul_posSemidef_nonneg α _ hα hminus
  obtain ⟨h3, _⟩ := trace_mul_posSemidef_nonneg α _ hα hplus
  have tminus : (α * (1 - A)).trace = 1 - (α * A).trace := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, htr]
  have tplus : (α * (1 + A)).trace = 1 + (α * A).trace := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.trace_add, htr]
  rw [tminus, Complex.sub_re, Complex.one_re] at h1
  rw [tminus, Complex.sub_im, Complex.one_im] at h2
  rw [tplus, Complex.add_re, Complex.one_re] at h3
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩

/-- A sharp observable with readings `+1` and `-1` (Hermitian, `A * A = 1`) lies between `-1`
and `1`. So the theorems of this section include the sharp case. -/
theorem sharp_le_one (A : Matrix n n ℂ) (hA : A.IsHermitian) (hA2 : A * A = 1) :
    (1 - A).PosSemidef ∧ (1 + A).PosSemidef := by
  have hminus : (1 - A) = (1 / 2 : ℂ) • ((1 - A)ᴴ * (1 - A)) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hA.eq]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hA2]
    rw [← sub_eq_zero]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    ring
  have hplus : (1 + A) = (1 / 2 : ℂ) • ((1 + A)ᴴ * (1 + A)) := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hA.eq]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hA2]
    rw [← sub_eq_zero]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul]
    ring
  have hhalf : (0 : ℂ) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.zero_le_real.mpr (by norm_num)
  constructor
  · rw [hminus]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).smul hhalf
  · rw [hplus]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).smul hhalf

end Unsharp

section CHSHUnsharp

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **No entanglement, no violation, for any two-outcome measurements: product states.** As
`chsh_product_states`, but each of the four observables need only lie between `-1` and `1`
(`1 - A` and `1 + A` positive semidefinite). This covers every two-outcome measurement, sharp
or not. -/
theorem chsh_product_states_unsharp (α : Matrix m m ℂ) (β : Matrix n n ℂ)
    (hα : α.PosSemidef) (hαtr : α.trace = 1) (hβ : β.PosSemidef) (hβtr : β.trace = 1)
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ)
    (hA₀m : (1 - A₀).PosSemidef) (hA₀p : (1 + A₀).PosSemidef)
    (hA₁m : (1 - A₁).PosSemidef) (hA₁p : (1 + A₁).PosSemidef)
    (hB₀m : (1 - B₀).PosSemidef) (hB₀p : (1 + B₀).PosSemidef)
    (hB₁m : (1 - B₁).PosSemidef) (hB₁p : (1 + B₁).PosSemidef) :
    |(((α ⊗ₖ β) * (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace).re| ≤ 2 := by
  obtain ⟨ha₀, ia₀⟩ := expectation_bound_of_le α A₀ hα hαtr hA₀m hA₀p
  obtain ⟨ha₁, ia₁⟩ := expectation_bound_of_le α A₁ hα hαtr hA₁m hA₁p
  obtain ⟨hb₀, ib₀⟩ := expectation_bound_of_le β B₀ hβ hβtr hB₀m hB₀p
  obtain ⟨hb₁, ib₁⟩ := expectation_bound_of_le β B₁ hβ hβtr hB₁m hB₁p
  have key : ((α ⊗ₖ β) * (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace
      = (α * A₀).trace * (β * B₀).trace + (α * A₀).trace * (β * B₁).trace
        + (α * A₁).trace * (β * B₀).trace - (α * A₁).trace * (β * B₁).trace := by
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_add, trace_kronecker_mul, trace_kronecker_mul, trace_kronecker_mul,
      trace_kronecker_mul]
  have hre : ((α * A₀).trace * (β * B₀).trace + (α * A₀).trace * (β * B₁).trace
        + (α * A₁).trace * (β * B₀).trace - (α * A₁).trace * (β * B₁).trace).re
      = ((α * A₀).trace).re * ((β * B₀).trace).re + ((α * A₀).trace).re * ((β * B₁).trace).re
        + ((α * A₁).trace).re * ((β * B₀).trace).re
        - ((α * A₁).trace).re * ((β * B₁).trace).re := by
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, ia₀, ia₁, ib₀, ib₁, mul_zero,
      sub_zero]
  rw [key, hre]
  exact chsh_real _ _ _ _ ha₀ ha₁ hb₀ hb₁

/-- **No entanglement, no violation, for any two-outcome measurements: mixtures.** As
`chsh_separable`, but each of the four observables need only lie between `-1` and `1`. Any
mixture of separately prepared states, measured with any two-outcome measurements, has a CHSH
combination of size at most 2. -/
theorem chsh_separable_unsharp {κ : Type*} [Fintype κ] (p : κ → ℝ) (hp : ∀ k, 0 ≤ p k)
    (hp1 : ∑ k, p k = 1) (α : κ → Matrix m m ℂ) (β : κ → Matrix n n ℂ)
    (hα : ∀ k, (α k).PosSemidef) (hαtr : ∀ k, (α k).trace = 1)
    (hβ : ∀ k, (β k).PosSemidef) (hβtr : ∀ k, (β k).trace = 1)
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ)
    (hA₀m : (1 - A₀).PosSemidef) (hA₀p : (1 + A₀).PosSemidef)
    (hA₁m : (1 - A₁).PosSemidef) (hA₁p : (1 + A₁).PosSemidef)
    (hB₀m : (1 - B₀).PosSemidef) (hB₀p : (1 + B₀).PosSemidef)
    (hB₁m : (1 - B₁).PosSemidef) (hB₁p : (1 + B₁).PosSemidef) :
    |(((∑ k, p k • (α k ⊗ₖ β k)) *
        (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace).re| ≤ 2 :=
  mixture_bound p hp hp1 (fun k => α k ⊗ₖ β k) _ 2 fun k =>
    chsh_product_states_unsharp (α k) (β k) (hα k) (hαtr k) (hβ k) (hβtr k) A₀ A₁ B₀ B₁
      hA₀m hA₀p hA₁m hA₁p hB₀m hB₀p hB₁m hB₁p

end CHSHUnsharp

end Theory.Capacity
