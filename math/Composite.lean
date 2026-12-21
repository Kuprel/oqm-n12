import Mathlib

/-!
# Pairs of systems: local tomography and no signalling

Alice holds a system with levels `m`. Bob holds a system with levels `n`.
The pair has levels `m × n`. An observable of Alice alone is `A ⊗ₖ 1`.
An observable of Bob alone is `1 ⊗ₖ B`. A joint local measurement is `A ⊗ₖ B`.

This file checks three claims of the page.

* Local tomography holds in quantum theory over the complex numbers.
  The numbers `trace (ρ * (A ⊗ₖ B))`, for Hermitian `A` and `B`, fix the state `ρ` of the pair.
  See `local_tomography_complex` and `states_fixed_by_local_statistics`. This is local tomography in matrix
  form. The cone form `StateCount.LocalTables` used by the count of Step 3 is built for
  quantum theory in `QuantumCone.quantumTables`, which imports this file.
* Local tomography fails in quantum theory over the real numbers.
  Two different states of a pair of real bits give the same statistics
  for every pair of local measurements. See `local_tomography_real_fails`.
* No signalling holds in quantum theory. If Bob does not learn Alice's outcome,
  whatever she does to her half leaves his reduced state the same.
  See `no_signalling`, `no_signalling_unitary` and `no_signalling_probability`.
* `ptraceA` is Bob's reduced state and `ptraceB` is Alice's. Both keep
  positivity and trace. See `ptraceA_posSemidef`, `ptraceB_posSemidef`,
  `ptraceA_trace`, `ptraceB_trace`, `reduced_state` and `reduced_state_alice`.

It also checks that operators acting on separate factors commute (`spacelike_commute`, an
identity of Kronecker products; that measurements in regions no signal can connect are such
operators is a statement about fields, not proved here),
that product states give product statistics (`product_correlations_factorize`),
that local operations keep product vectors product (`local_unitaries_keep_products`),
and that an `N` level system has `N ^ 2` real parameters (`hermitian_count`).
-/

namespace Theory.Composite

open scoped Kronecker Matrix

noncomputable section

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-! ## Local tomography holds over the complex numbers -/

omit [Fintype m] [DecidableEq m] in
/-- Every complex matrix is a Hermitian matrix plus `i` times a Hermitian matrix.
So the observables span all matrices over the complex numbers.
This is the fact that has no analogue over the real numbers. -/
theorem hermitian_decomposition (X : Matrix m m ℂ) :
    ∃ H₁ H₂ : Matrix m m ℂ, H₁.IsHermitian ∧ H₂.IsHermitian ∧ X = H₁ + Complex.I • H₂ :=
  ⟨(realPart X : Matrix m m ℂ), (imaginaryPart X : Matrix m m ℂ),
    Matrix.isHermitian_iff_isSelfAdjoint.mpr (realPart X).property,
    Matrix.isHermitian_iff_isSelfAdjoint.mpr (imaginaryPart X).property,
    (realPart_add_I_smul_imaginaryPart X).symm⟩

omit [DecidableEq m] [DecidableEq n] in
/-- If `M` pairs to zero with every product of Hermitian matrices,
then `M` pairs to zero with every product of matrices.
The proof splits each factor into its two Hermitian parts. -/
theorem trace_mul_kronecker_eq_zero (M : Matrix (m × n) (m × n) ℂ)
    (h : ∀ (A : Matrix m m ℂ) (B : Matrix n n ℂ), A.IsHermitian → B.IsHermitian →
      (M * (A ⊗ₖ B)).trace = 0)
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) : (M * (A ⊗ₖ B)).trace = 0 := by
  obtain ⟨A₁, A₂, hA₁, hA₂, rfl⟩ := hermitian_decomposition A
  obtain ⟨B₁, B₂, hB₁, hB₂, rfl⟩ := hermitian_decomposition B
  simp only [Matrix.add_kronecker, Matrix.kronecker_add, Matrix.smul_kronecker,
    Matrix.kronecker_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    h _ _ hA₁ hB₁, h _ _ hA₁ hB₂, h _ _ hA₂ hB₁, h _ _ hA₂ hB₂, smul_zero, add_zero]

/-- Local tomography holds in quantum theory, in its linear form.
A matrix on the pair that pairs to zero with every product `A ⊗ₖ B`
of Hermitian matrices is the zero matrix.
So products of local observables see every direction in the state space of the pair. -/
theorem local_tomography_complex (M : Matrix (m × n) (m × n) ℂ)
    (h : ∀ (A : Matrix m m ℂ) (B : Matrix n n ℂ), A.IsHermitian → B.IsHermitian →
      (M * (A ⊗ₖ B)).trace = 0) : M = 0 := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  have key := trace_mul_kronecker_eq_zero M h (Matrix.single i' i 1) (Matrix.single j' j 1)
  rw [Matrix.single_kronecker_single, Matrix.trace_mul_single] at key
  simpa using key

/-- Local tomography holds in quantum theory.
If two states of the pair give the same expectation for every pair of local observables,
then they are the same state.
Local measurements and their correlations fix the state of the pair. -/
theorem states_fixed_by_local_statistics (ρ ρ' : Matrix (m × n) (m × n) ℂ)
    (h : ∀ (A : Matrix m m ℂ) (B : Matrix n n ℂ), A.IsHermitian → B.IsHermitian →
      (ρ * (A ⊗ₖ B)).trace = (ρ' * (A ⊗ₖ B)).trace) : ρ = ρ' := by
  rw [← sub_eq_zero]
  apply local_tomography_complex
  intro A B hA hB
  rw [Matrix.sub_mul, Matrix.trace_sub, h A B hA hB, sub_self]

/-! ## Local tomography fails over the real numbers -/

/-- The real matrix of a quarter turn of the plane. It is antisymmetric.
No real symmetric observable of one bit can see it. -/
def Y : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- First state of a pair of real bits: one quarter of `1 + Y ⊗ₖ Y`. -/
def rhoPlus : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := (1 / 4 : ℝ) • (1 + Y ⊗ₖ Y)

/-- Second state of a pair of real bits: one quarter of `1 - Y ⊗ₖ Y`. -/
def rhoMinus : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := (1 / 4 : ℝ) • (1 - Y ⊗ₖ Y)

/-- A real symmetric observable of one bit pairs to zero with the quarter turn `Y`. -/
theorem trace_Y_mul_symm (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsSymm) :
    (Y * A).trace = 0 := by
  have h01 : A 1 0 = A 0 1 := hA.apply 0 1
  have e00 : Y 0 0 = 0 := by simp [Y]
  have e01 : Y 0 1 = -1 := by simp [Y]
  have e10 : Y 1 0 = 1 := by simp [Y]
  have e11 : Y 1 1 = 0 := by simp [Y]
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, e00, e01, e10, e11]
  linarith

/-- The correlation `Y ⊗ₖ Y` is invisible to every pair of local real observables. -/
theorem trace_kronecker_Y_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsSymm) :
    ((Y ⊗ₖ Y) * (A ⊗ₖ B)).trace = 0 := by
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, trace_Y_mul_symm A hA, zero_mul]

/-- The two states of a pair of real bits give the same statistics
for every pair of local real observables. -/
theorem real_pair_same_statistics (A B : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsSymm) :
    (rhoPlus * (A ⊗ₖ B)).trace = (rhoMinus * (A ⊗ₖ B)).trace := by
  have hY := trace_kronecker_Y_mul A B hA
  simp only [rhoPlus, rhoMinus, Matrix.smul_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul,
    Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub, hY, add_zero, sub_zero]

/-- The two states are different. They differ in a corner entry. -/
theorem rhoPlus_ne_rhoMinus : rhoPlus ≠ rhoMinus := by
  intro h
  have h1 : rhoPlus (0, 0) (1, 1) = rhoMinus (0, 0) (1, 1) := by rw [h]
  norm_num [rhoPlus, rhoMinus, Y, Matrix.one_apply] at h1

/-- The quarter turn has zero trace. -/
theorem trace_Y : Y.trace = 0 := by
  simp [Matrix.trace_fin_two, Y]

/-- The first state has unit trace. -/
theorem trace_rhoPlus : rhoPlus.trace = 1 := by
  simp only [rhoPlus, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one,
    Matrix.trace_kronecker, trace_Y]
  norm_num

/-- The second state has unit trace. -/
theorem trace_rhoMinus : rhoMinus.trace = 1 := by
  simp only [rhoMinus, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one,
    Matrix.trace_kronecker, trace_Y]
  norm_num

/-- The correlation matrix `Y ⊗ₖ Y` is symmetric. -/
theorem kronecker_Y_isHermitian : (Y ⊗ₖ Y).IsHermitian := by
  refine Matrix.IsHermitian.ext ?_
  rintro ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [Y]

/-- The first state is a symmetric matrix. -/
theorem rhoPlus_isHermitian : rhoPlus.IsHermitian := by
  unfold rhoPlus
  exact (Matrix.isHermitian_one.add kronecker_Y_isHermitian).smul (IsSelfAdjoint.all _)

/-- The second state is a symmetric matrix. -/
theorem rhoMinus_isHermitian : rhoMinus.IsHermitian := by
  unfold rhoMinus
  exact (Matrix.isHermitian_one.sub kronecker_Y_isHermitian).smul (IsSelfAdjoint.all _)

/-- The quadratic form of the first state is a sum of two squares. -/
theorem rhoPlus_quadratic_form (x : Fin 2 × Fin 2 → ℝ) :
    star x ⬝ᵥ (rhoPlus *ᵥ x) =
      (1 / 4) * ((x (0, 0) + x (1, 1)) ^ 2 + (x (0, 1) - x (1, 0)) ^ 2) := by
  simp [rhoPlus, Y, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.one_apply]
  ring

/-- The quadratic form of the second state is a sum of two squares. -/
theorem rhoMinus_quadratic_form (x : Fin 2 × Fin 2 → ℝ) :
    star x ⬝ᵥ (rhoMinus *ᵥ x) =
      (1 / 4) * ((x (0, 0) - x (1, 1)) ^ 2 + (x (0, 1) + x (1, 0)) ^ 2) := by
  simp [rhoMinus, Y, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.one_apply]
  ring

/-- The first state is positive. So it is a genuine state of the pair. -/
theorem rhoPlus_posSemidef : rhoPlus.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg rhoPlus_isHermitian fun x => by
    rw [rhoPlus_quadratic_form]
    positivity

/-- The second state is positive. So it is a genuine state of the pair. -/
theorem rhoMinus_posSemidef : rhoMinus.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg rhoMinus_isHermitian fun x => by
    rw [rhoMinus_quadratic_form]
    positivity

/-- Local tomography fails in quantum theory over the real numbers.
There are two different states of a pair of real bits that give the same statistics
for every pair of local measurements.
A real state of the pair needs 10 numbers. Local measurements supply only 9.
The missing number is the weight of `Y ⊗ₖ Y`, and the two states differ exactly there. -/
theorem local_tomography_real_fails :
    ∃ ρ ρ' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ,
      ρ ≠ ρ' ∧ ρ.PosSemidef ∧ ρ'.PosSemidef ∧ ρ.trace = 1 ∧ ρ'.trace = 1 ∧
      ∀ A B : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm → B.IsSymm →
        (ρ * (A ⊗ₖ B)).trace = (ρ' * (A ⊗ₖ B)).trace :=
  ⟨rhoPlus, rhoMinus, rhoPlus_ne_rhoMinus, rhoPlus_posSemidef, rhoMinus_posSemidef,
    trace_rhoPlus, trace_rhoMinus, fun A B hA _ => real_pair_same_statistics A B hA⟩

/-! ## No signalling -/

/-- Bob's reduced state. Sum the state of the pair over Alice's levels. -/
def ptraceA (ρ : Matrix (m × n) (m × n) ℂ) : Matrix n n ℂ :=
  fun j j' => ∑ i, ρ (i, j) (i, j')

omit [DecidableEq m] [Fintype n] [DecidableEq n] in
/-- Entry formula for Bob's reduced state. -/
theorem ptraceA_apply (ρ : Matrix (m × n) (m × n) ℂ) (j j' : n) :
    ptraceA ρ j j' = ∑ i, ρ (i, j) (i, j') := rfl

/-- Alice's reduced state. Sum the state of the pair over Bob's levels. -/
def ptraceB (ρ : Matrix (m × n) (m × n) ℂ) : Matrix m m ℂ :=
  fun i i' => ∑ j, ρ (i, j) (i', j)

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
/-- Entry formula for Alice's reduced state. -/
theorem ptraceB_apply (ρ : Matrix (m × n) (m × n) ℂ) (i i' : m) :
    ptraceB ρ i i' = ∑ j, ρ (i, j) (i', j) := rfl

omit [DecidableEq n] in
/-- Entry formula for a state of the pair times an observable of Bob alone. -/
theorem mul_one_kronecker_apply (ρ : Matrix (m × n) (m × n) ℂ) (F : Matrix n n ℂ)
    (p : m × n) (i' : m) (j' : n) :
    (ρ * ((1 : Matrix m m ℂ) ⊗ₖ F)) p (i', j') = ∑ k, ρ p (i', k) * F k j' := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Matrix.one_apply]

omit [DecidableEq n] in
/-- Everything Bob can measure alone is fixed by his reduced state.
The expectation of `1 ⊗ₖ F` in the state of the pair equals
the expectation of `F` in Bob's reduced state. -/
theorem reduced_state (ρ : Matrix (m × n) (m × n) ℂ) (F : Matrix n n ℂ) :
    (ρ * ((1 : Matrix m m ℂ) ⊗ₖ F)).trace = (ptraceA ρ * F).trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_one_kronecker_apply]
  rw [Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ptraceA_apply, Finset.sum_mul]

/-- The Kronecker product with a fixed second factor turns sums into sums. -/
theorem sum_kronecker {ι p q : Type*} (s : Finset ι) (M : ι → Matrix p p ℂ)
    (F : Matrix q q ℂ) : (∑ a ∈ s, M a) ⊗ₖ F = ∑ a ∈ s, M a ⊗ₖ F := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [Matrix.sum_apply, Finset.sum_mul]

/-- What Bob sees after Alice applies the operation `K` to her half.
His statistics for `F` are those of the joint observable `(Kᴴ * K) ⊗ₖ F` in the old state. -/
theorem trace_ptraceA_conj (K : Matrix m m ℂ) (ρ : Matrix (m × n) (m × n) ℂ)
    (F : Matrix n n ℂ) :
    (ptraceA ((K ⊗ₖ (1 : Matrix n n ℂ)) * ρ * (K ⊗ₖ (1 : Matrix n n ℂ))ᴴ) * F).trace =
      (ρ * ((Kᴴ * K) ⊗ₖ F)).trace := by
  rw [← reduced_state, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.trace_mul_cycle, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  exact Matrix.trace_mul_comm _ _

/-- No signalling holds in quantum theory.
Alice performs any measurement on her half. Its outcomes `a` have operators `K a`
with `∑ a, (K a)ᴴ * K a = 1`. Bob does not learn the outcome.
Then Bob's reduced state is the same as before.
Whatever Alice does to her half, Bob's state does not change.
Entanglement cannot carry a message. -/
theorem no_signalling {ι : Type*} [Fintype ι] (K : ι → Matrix m m ℂ)
    (hK : ∑ a, (K a)ᴴ * K a = 1) (ρ : Matrix (m × n) (m × n) ℂ) :
    ∑ a, ptraceA ((K a ⊗ₖ (1 : Matrix n n ℂ)) * ρ * (K a ⊗ₖ (1 : Matrix n n ℂ))ᴴ) =
      ptraceA ρ := by
  rw [Matrix.ext_iff_trace_mul_right]
  intro F
  rw [Matrix.sum_mul, Matrix.trace_sum]
  simp only [trace_ptraceA_conj]
  rw [← Matrix.trace_sum, ← Matrix.mul_sum, ← sum_kronecker, hK]
  exact reduced_state ρ F

/-- No signalling for a reversible operation.
If Alice applies a unitary `U` to her half, Bob's reduced state does not change. -/
theorem no_signalling_unitary (U : Matrix m m ℂ) (hU : Uᴴ * U = 1)
    (ρ : Matrix (m × n) (m × n) ℂ) :
    ptraceA ((U ⊗ₖ (1 : Matrix n n ℂ)) * ρ * (U ⊗ₖ (1 : Matrix n n ℂ))ᴴ) = ptraceA ρ := by
  rw [Matrix.ext_iff_trace_mul_right]
  intro F
  rw [trace_ptraceA_conj, hU]
  exact reduced_state ρ F

/-- No signalling, stated for probabilities.
For every observable `F` on Bob's side, the statistics after Alice's measurement,
summed over her outcomes, equal the statistics before it.
So nothing Bob can measure tells him what Alice did. -/
theorem no_signalling_probability {ι : Type*} [Fintype ι] (K : ι → Matrix m m ℂ)
    (hK : ∑ a, (K a)ᴴ * K a = 1) (ρ : Matrix (m × n) (m × n) ℂ) (F : Matrix n n ℂ) :
    ∑ a, ((K a ⊗ₖ (1 : Matrix n n ℂ)) * ρ * (K a ⊗ₖ (1 : Matrix n n ℂ))ᴴ *
        ((1 : Matrix m m ℂ) ⊗ₖ F)).trace =
      (ρ * ((1 : Matrix m m ℂ) ⊗ₖ F)).trace := by
  simp only [reduced_state]
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, no_signalling K hK ρ]

/-! ## Both reduced states are states -/

omit [DecidableEq m] in
/-- Entry formula for a state of the pair times an observable of Alice alone. -/
theorem mul_kronecker_one_apply (ρ : Matrix (m × n) (m × n) ℂ) (E : Matrix m m ℂ)
    (p : m × n) (i' : m) (j' : n) :
    (ρ * (E ⊗ₖ (1 : Matrix n n ℂ))) p (i', j') = ∑ k, ρ p (k, j') * E k i' := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  suffices ∑ l, ρ p (k, l) * (E ⊗ₖ (1 : Matrix n n ℂ)) (k, l) (i', j') =
      ρ p (k, j') * (E ⊗ₖ (1 : Matrix n n ℂ)) (k, j') (i', j') by
    simp only [Matrix.kronecker_apply, Matrix.one_apply, if_true, mul_one] at this ⊢
    exact this
  apply Finset.sum_eq_single_of_mem j' (Finset.mem_univ _)
  intro l _ hl
  simp [hl]

omit [DecidableEq m] in
/-- Everything Alice can measure alone is fixed by her reduced state.
The expectation of `E ⊗ₖ 1` in the state of the pair equals
the expectation of `E` in Alice's reduced state. -/
theorem reduced_state_alice (ρ : Matrix (m × n) (m × n) ℂ) (E : Matrix m m ℂ) :
    (ρ * (E ⊗ₖ (1 : Matrix n n ℂ))).trace = (ptraceB ρ * E).trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_kronecker_one_apply]
  rw [Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ptraceB_apply, ← Finset.sum_mul]

omit [DecidableEq m] [DecidableEq n] in
/-- Bob's reduced state has the same trace as the state of the pair. -/
theorem ptraceA_trace (ρ : Matrix (m × n) (m × n) ℂ) :
    (ptraceA ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ptraceA_apply]

omit [DecidableEq m] [DecidableEq n] in
/-- Alice's reduced state has the same trace as the state of the pair. -/
theorem ptraceB_trace (ρ : Matrix (m × n) (m × n) ℂ) :
    (ptraceB ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ptraceB_apply]

/-- Swap the order of summation over three finite index types. -/
private theorem sum_comm3 {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [AddCommMonoid M] (f : α → β → γ → M) :
    ∑ c, ∑ b, ∑ a, f a b c = ∑ a, ∑ b, ∑ c, f a b c := by
  rw [Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)]

omit [DecidableEq m] [DecidableEq n] in
private theorem ptraceA_quadratic (ρ : Matrix (m × n) (m × n) ℂ) (x : n → ℂ) :
    star x ⬝ᵥ ((ptraceA ρ) *ᵥ x) =
      ∑ i, ∑ j, ∑ j', star (x j) * ρ (i, j) (i, j') * x j' := by
  rw [Matrix.dot_mulVec_eq_sum_sum]
  simp_rw [ptraceA_apply, mul_assoc, Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
  exact sum_comm3 fun i j j' => star (x j) * ρ (i, j) (i, j') * x j'

omit [DecidableEq m] [DecidableEq n] in
/-- A sum over the pair depends only on Alice's level `i` when the other levels vanish. -/
private theorem sum_fix_left {β : Type*} [AddCommMonoid β] (i : m) (g : m × n → β)
    (h : ∀ p, p.1 ≠ i → g p = 0) : ∑ p, g p = ∑ j, g (i, j) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_single i (fun i' _ hi => ?_)
    (fun hnot => absurd (Finset.mem_univ i) hnot)
  exact Finset.sum_eq_zero fun j _ => h (i', j) hi

omit [DecidableEq m] [DecidableEq n] in
/-- A sum over the pair depends only on Bob's level `j` when the other levels vanish. -/
private theorem sum_fix_right {β : Type*} [AddCommMonoid β] (j : n) (g : m × n → β)
    (h : ∀ p, p.2 ≠ j → g p = 0) : ∑ p, g p = ∑ i, g (i, j) := by
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_eq_single j (fun j' _ hj => ?_)
    (fun hnot => absurd (Finset.mem_univ j) hnot)
  exact Finset.sum_eq_zero fun i _ => h (i, j') hj

omit [DecidableEq n] in
private theorem ptraceA_slice_quadratic (ρ : Matrix (m × n) (m × n) ℂ)
    (x : n → ℂ) (a : m) :
    star (fun p : m × n => if p.1 = a then x p.2 else 0) ⬝ᵥ
        (ρ *ᵥ fun p : m × n => if p.1 = a then x p.2 else 0) =
      ∑ j, ∑ j', star (x j) * ρ (a, j) (a, j') * x j' := by
  set v : m × n → ℂ := fun p => if p.1 = a then x p.2 else 0
  have hv0 : ∀ p, p.1 ≠ a → v p = 0 := by
    intro p hp
    simp only [v, if_neg hp]
  have hva : ∀ j, v (a, j) = x j := by
    intro j
    simp only [v, if_pos rfl]
  have hexpand :
      star v ⬝ᵥ (ρ *ᵥ v) =
        ∑ q : m × n, ∑ p : m × n, star (v p) * ρ p q * v q := by
    rw [Matrix.dot_mulVec_eq_sum_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [Pi.star_apply]
  have houter :
      ∑ q : m × n, ∑ p : m × n, star (v p) * ρ p q * v q =
        ∑ j', ∑ p, star (v p) * ρ p (a, j') * v (a, j') := by
    refine sum_fix_left a (fun q => ∑ p, star (v p) * ρ p q * v q) ?_
    intro q hq
    rw [hv0 q hq]
    exact Finset.sum_eq_zero fun _ _ => mul_zero _
  rw [hexpand, houter]
  have hinner : ∀ j', ∑ p, star (v p) * ρ p (a, j') * v (a, j') =
      ∑ j, star (x j) * ρ (a, j) (a, j') * x j' := by
    intro j'
    rw [hva]
    refine (sum_fix_left a (fun p => star (v p) * ρ p (a, j') * x j') ?_).trans ?_
    · intro p hp
      rw [hv0 p hp, star_zero, zero_mul, zero_mul]
    · refine Finset.sum_congr rfl fun _ _ => ?_
      rw [hva]
  simp_rw [hinner]
  rw [Finset.sum_comm]

omit [DecidableEq m] [DecidableEq n] in
private theorem ptraceB_quadratic (ρ : Matrix (m × n) (m × n) ℂ) (x : m → ℂ) :
    star x ⬝ᵥ ((ptraceB ρ) *ᵥ x) =
      ∑ j, ∑ i, ∑ i', star (x i) * ρ (i, j) (i', j) * x i' := by
  rw [Matrix.dot_mulVec_eq_sum_sum]
  simp_rw [ptraceB_apply, mul_assoc, Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
  exact sum_comm3 fun j i i' => star (x i) * ρ (i, j) (i', j) * x i'

omit [DecidableEq m] in
private theorem ptraceB_slice_quadratic (ρ : Matrix (m × n) (m × n) ℂ)
    (x : m → ℂ) (b : n) :
    star (fun p : m × n => if p.2 = b then x p.1 else 0) ⬝ᵥ
        (ρ *ᵥ fun p : m × n => if p.2 = b then x p.1 else 0) =
      ∑ i, ∑ i', star (x i) * ρ (i, b) (i', b) * x i' := by
  set v : m × n → ℂ := fun p => if p.2 = b then x p.1 else 0
  have hv0 : ∀ p, p.2 ≠ b → v p = 0 := by
    intro p hp
    simp only [v, if_neg hp]
  have hvb : ∀ i, v (i, b) = x i := by
    intro i
    simp only [v, if_pos rfl]
  have hexpand :
      star v ⬝ᵥ (ρ *ᵥ v) =
        ∑ q : m × n, ∑ p : m × n, star (v p) * ρ p q * v q := by
    rw [Matrix.dot_mulVec_eq_sum_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [Pi.star_apply]
  have houter :
      ∑ q : m × n, ∑ p : m × n, star (v p) * ρ p q * v q =
        ∑ i', ∑ p, star (v p) * ρ p (i', b) * v (i', b) := by
    refine sum_fix_right b (fun q => ∑ p, star (v p) * ρ p q * v q) ?_
    intro q hq
    rw [hv0 q hq]
    exact Finset.sum_eq_zero fun _ _ => mul_zero _
  rw [hexpand, houter]
  have hinner : ∀ i', ∑ p, star (v p) * ρ p (i', b) * v (i', b) =
      ∑ i, star (x i) * ρ (i, b) (i', b) * x i' := by
    intro i'
    rw [hvb]
    refine (sum_fix_right b (fun p => star (v p) * ρ p (i', b) * x i') ?_).trans ?_
    · intro p hp
      rw [hv0 p hp, star_zero, zero_mul, zero_mul]
    · refine Finset.sum_congr rfl fun _ _ => ?_
      rw [hvb]
  simp_rw [hinner]
  rw [Finset.sum_comm]

open scoped ComplexOrder

omit [DecidableEq m] [DecidableEq n] [Fintype n] in
private theorem ptraceA_isHermitian {ρ : Matrix (m × n) (m × n) ℂ}
    (hρ : ρ.PosSemidef) : (ptraceA ρ).IsHermitian := by
  ext j j'
  rw [Matrix.conjTranspose_apply, ptraceA_apply, ptraceA_apply, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact hρ.isHermitian.apply (i, j) (i, j')

omit [DecidableEq m] [DecidableEq n] [Fintype m] in
private theorem ptraceB_isHermitian {ρ : Matrix (m × n) (m × n) ℂ}
    (hρ : ρ.PosSemidef) : (ptraceB ρ).IsHermitian := by
  ext i i'
  rw [Matrix.conjTranspose_apply, ptraceB_apply, ptraceB_apply, star_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact hρ.isHermitian.apply (i, j) (i', j)

omit [DecidableEq n] in
/-- Bob's reduced state of a positive matrix is positive. -/
theorem ptraceA_posSemidef {ρ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.PosSemidef) :
    (ptraceA ρ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (ptraceA_isHermitian hρ) fun x => ?_
  rw [ptraceA_quadratic ρ x]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl
    fun i _ => ptraceA_slice_quadratic ρ x i
  rw [← hsum]
  exact Finset.sum_nonneg fun i _ => hρ.dotProduct_mulVec_nonneg _

omit [DecidableEq m] in
/-- Alice's reduced state of a positive matrix is positive. -/
theorem ptraceB_posSemidef {ρ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.PosSemidef) :
    (ptraceB ρ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (ptraceB_isHermitian hρ) fun x => ?_
  rw [ptraceB_quadratic ρ x]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl
    fun j _ => ptraceB_slice_quadratic ρ x j
  rw [← hsum]
  exact Finset.sum_nonneg fun j _ => hρ.dotProduct_mulVec_nonneg _

omit [DecidableEq m] [DecidableEq n] [Fintype n] in
/-- Tracing out Alice from a product leaves Bob's factor times Alice's trace. -/
theorem ptraceA_kronecker (α : Matrix m m ℂ) (β : Matrix n n ℂ) :
    ptraceA (α ⊗ₖ β) = α.trace • β := by
  ext j j'
  simp only [ptraceA_apply, Matrix.kronecker_apply, Matrix.smul_apply, Matrix.trace,
    Matrix.diag_apply, smul_eq_mul]
  rw [← Finset.sum_mul]

omit [DecidableEq m] [DecidableEq n] [Fintype m] in
/-- Tracing out Bob from a product leaves Alice's factor times Bob's trace. -/
theorem ptraceB_kronecker (α : Matrix m m ℂ) (β : Matrix n n ℂ) :
    ptraceB (α ⊗ₖ β) = β.trace • α := by
  ext i i'
  simp only [ptraceB_apply, Matrix.kronecker_apply, Matrix.smul_apply, Matrix.trace,
    Matrix.diag_apply, smul_eq_mul]
  rw [← Finset.mul_sum, mul_comm]

private theorem trace_mul_conj {p : Type*} [Fintype p] (M U E : Matrix p p ℂ) :
    (M * (U * E * Uᴴ)).trace = ((Uᴴ * M * U) * E).trace := by
  rw [← Matrix.mul_assoc M (U * E) Uᴴ, ← Matrix.mul_assoc M U E]
  rw [Matrix.trace_mul_cycle (M * U) E Uᴴ, ← Matrix.mul_assoc Uᴴ M U]

omit [DecidableEq m] [DecidableEq n] in
private theorem trace_basis_change (V ρ F : Matrix (m × n) (m × n) ℂ) :
    ((Vᴴ * ρ * V) * F).trace = (ρ * (V * F * Vᴴ)).trace := by
  rw [Matrix.mul_assoc (Vᴴ * ρ) V F, Matrix.trace_mul_cycle Vᴴ ρ (V * F)]
  rw [Matrix.trace_mul_comm]

omit [DecidableEq m] in
/-- A change of basis on each side conjugates Alice's reduced state.
Bob's factor must be unitary on the right, `UB * UBᴴ = 1`. -/
theorem ptraceB_conj (UA : Matrix m m ℂ) (UB : Matrix n n ℂ) (hUB : UB * UBᴴ = 1)
    (ρ : Matrix (m × n) (m × n) ℂ) :
    ptraceB ((UA ⊗ₖ UB)ᴴ * ρ * (UA ⊗ₖ UB)) = UAᴴ * ptraceB ρ * UA := by
  rw [Matrix.ext_iff_trace_mul_right]
  intro E
  rw [← reduced_state_alice]
  set V : Matrix (m × n) (m × n) ℂ := UA ⊗ₖ UB
  set F : Matrix (m × n) (m × n) ℂ := E ⊗ₖ (1 : Matrix n n ℂ)
  have hVH : Vᴴ = UAᴴ ⊗ₖ UBᴴ := by
    simp [V, Matrix.conjTranspose_kronecker]
  have hVF : V * F = (UA * E) ⊗ₖ (UB * (1 : Matrix n n ℂ)) := by
    simp [V, F, ← Matrix.mul_kronecker_mul]
  rw [trace_basis_change V ρ F]
  have hmove : V * F * Vᴴ = (UA * E * UAᴴ) ⊗ₖ (1 : Matrix n n ℂ) := by
    rw [hVF, hVH, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hUB]
  rw [hmove, reduced_state_alice, trace_mul_conj]

omit [DecidableEq n] in
/-- A change of basis on each side conjugates Bob's reduced state.
Alice's factor must be unitary on the right, `UA * UAᴴ = 1`. -/
theorem ptraceA_conj (UA : Matrix m m ℂ) (UB : Matrix n n ℂ) (hUA : UA * UAᴴ = 1)
    (ρ : Matrix (m × n) (m × n) ℂ) :
    ptraceA ((UA ⊗ₖ UB)ᴴ * ρ * (UA ⊗ₖ UB)) = UBᴴ * ptraceA ρ * UB := by
  rw [Matrix.ext_iff_trace_mul_right]
  intro G
  rw [← reduced_state]
  set V : Matrix (m × n) (m × n) ℂ := UA ⊗ₖ UB
  set F : Matrix (m × n) (m × n) ℂ := (1 : Matrix m m ℂ) ⊗ₖ G
  have hVH : Vᴴ = UAᴴ ⊗ₖ UBᴴ := by
    simp [V, Matrix.conjTranspose_kronecker]
  have hVF : V * F = (UA * (1 : Matrix m m ℂ)) ⊗ₖ (UB * G) := by
    simp [V, F, ← Matrix.mul_kronecker_mul]
  rw [trace_basis_change V ρ F]
  have hmove : V * F * Vᴴ = (1 : Matrix m m ℂ) ⊗ₖ (UB * G * UBᴴ) := by
    rw [hVF, hVH, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hUA]
  rw [hmove, reduced_state, trace_mul_conj]

/-! ## The two sides commute. Product states. -/

/-- Operators on separate factors commute: `(A ⊗ 1) (1 ⊗ B) = (1 ⊗ B) (A ⊗ 1)`.
This is an identity of Kronecker products. When Alice's operation acts on her factor only and
Bob's on his only, the order of the two does not matter. Step 8 of the page uses it for
far-apart experiments; that such experiments act on separate factors (causal locality for
fields) is taken as given there, not proved here. -/
theorem spacelike_commute (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (A ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix m m ℂ) ⊗ₖ B) =
      ((1 : Matrix m m ℂ) ⊗ₖ B) * (A ⊗ₖ (1 : Matrix n n ℂ)) := by
  simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

omit [DecidableEq m] [DecidableEq n] in
/-- Product states give product statistics.
For independent preparations `α` and `β`, the joint expectation of `A ⊗ₖ B`
is the product of the two local expectations. -/
theorem product_correlations_factorize (α A : Matrix m m ℂ) (β B : Matrix n n ℂ) :
    ((α ⊗ₖ β) * (A ⊗ₖ B)).trace = (α * A).trace * (β * B).trace := by
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

omit [DecidableEq m] [DecidableEq n] in
/-- Local operations keep product vectors product.
If Alice applies `U` and Bob applies `V` to a product vector,
the result is the product of the two new vectors. No entanglement appears. -/
theorem local_unitaries_keep_products (U : Matrix m m ℂ) (V : Matrix n n ℂ)
    (a : m → ℂ) (b : n → ℂ) :
    (U ⊗ₖ V) *ᵥ (fun p : m × n => a p.1 * b p.2) =
      fun p => (U *ᵥ a) p.1 * (V *ᵥ b) p.2 := by
  funext p
  obtain ⟨i, j⟩ := p
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-! ## Counting the real parameters of an `N` level system -/

/-- A complex space with a conjugation splits into two copies of its self-adjoint part.
The two copies are the real part and the imaginary part. -/
def realImagEquiv (A : Type*) [AddCommGroup A] [Module ℂ A] [StarAddMonoid A]
    [StarModule ℂ A] : A ≃ₗ[ℝ] selfAdjoint A × selfAdjoint A where
  toFun a := (realPart a, imaginaryPart a)
  map_add' a b := by simp
  map_smul' r a := by simp
  invFun p := (p.1 : A) + Complex.I • (p.2 : A)
  left_inv a := realPart_add_I_smul_imaginaryPart a
  right_inv p := by
    obtain ⟨x, y⟩ := p
    simp

/-- The self-adjoint part of a complex space with a conjugation has as many real
dimensions as the whole space has complex dimensions. -/
theorem finrank_selfAdjoint_eq_finrank (A : Type*) [AddCommGroup A] [Module ℂ A]
    [StarAddMonoid A] [StarModule ℂ A] [FiniteDimensional ℂ A] :
    Module.finrank ℝ (selfAdjoint A) = Module.finrank ℂ A := by
  have : Module.Finite ℝ (selfAdjoint A) :=
    Module.Finite.of_surjective (realPart : A →ₗ[ℝ] selfAdjoint A) realPart_surjective
  have h1 : Module.finrank ℝ A =
      Module.finrank ℝ (selfAdjoint A) + Module.finrank ℝ (selfAdjoint A) := by
    rw [(realImagEquiv A).finrank_eq, Module.finrank_prod]
  have h2 : Module.finrank ℝ A = 2 * Module.finrank ℂ A := finrank_real_of_complex A
  omega

/-- The Hermitian `N` by `N` matrices form a real space of dimension `N ^ 2`.
This is the count `K = N ^ 2` of real parameters of an `N` level system. -/
theorem hermitian_count (N : ℕ) :
    Module.finrank ℝ (selfAdjoint (Matrix (Fin N) (Fin N) ℂ)) = N ^ 2 := by
  have h := finrank_selfAdjoint_eq_finrank (Matrix (Fin N) (Fin N) ℂ)
  rw [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, mul_one, ← sq] at h
  exact h

end

end Theory.Composite
