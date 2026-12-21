import Mathlib
import math.CHSHMoments

/-!
# Classical signals cannot create entanglement

The page says that two parties who exchange only classical signals can never create
entanglement. The test in which gravity is asked to entangle two masses is built on that
fact. This file checks the core of it for a pair of systems with any finite numbers of levels.

Alice holds one system and Bob holds the other. Each may do anything to the system in hand,
and they may talk on the phone. They may not send quantum systems to each other. Such a
procedure is called LOCC, for local operations and classical communication.

## Main results

* `Separable`: a state of the pair is unentangled when it is a finite sum of products of
  positive matrices, one factor for Alice and one for Bob.
* `Separable.local`: an operation by Alice on her part and one by Bob on his keep a state
  unentangled.
* `Separable.locc_round`: so does a whole round. Alice measures, tells Bob the outcome, and
  Bob acts in a way that may depend on what he heard. `locc_round_trace` says that a round
  keeps the trace.
* `Separable.chsh`: an unentangled state never beats 2 in the CHSH game.
* `locc_cannot_beat_chsh`: so a round cannot turn an unentangled state into one that beats 2.
* `Reachable`: a whole procedure with any number of steps. At each step one party measures
  and announces the outcome, and what happens next may depend on everything announced so far.
  `Reachable.separable` says that the state stays unentangled. `Reachable.chsh` says that it
  never beats 2.
* `singlet_chsh_sqrt_two`: the singlet scores `2√2`, which is more than 2.
* `singlet_not_separable` and `singlet_not_reachable`: so the singlet is entangled, and no
  such procedure makes it from an unentangled state.
* `tsirelson_state`: in every state of the pair the CHSH average is a real number of size at
  most `2√2`. The second-moment estimate also covers unsharp measurements.

`Reachable` keeps the sizes of Alice's and Bob's systems fixed. So it has no added systems
(ancillas) and no discarding. The last section lifts that restriction:

* `LabState`, `LabReachable`: a procedure in which each step is a measurement by one party with
  operators that may change the size of that party's system, the addition of a local system in
  any state, or the discarding of a local part (a partial trace). The step taken may depend on
  every outcome announced so far.
* `Separable.map`, `Separable.ancillaAlice`, `Separable.traceOutAlice` and the mirror ones for
  Bob: each such step keeps a state unentangled.
* `LabReachable.separable`, `LabReachable.trace_eq`, `LabReachable.chsh`,
  `singlet_not_labReachable`: so these procedures keep the trace, never create entanglement,
  never beat 2, and never make a singlet. `labReachable_of_reachable` says they include
  `Reachable`, and `labReachable_ancilla_discard` shows a run that adds and removes a system.

## Conventions

A state of the pair is a matrix on the index type `m × n`. Alice's operators are `A i`, where
`i` is the outcome she announces. Bob's are `B i j`. A round keeps the trace when
`∑ i, (A i)ᴴ * A i = 1` and, for each `i`, `∑ j, (B i j)ᴴ * B i j = 1`. These are the usual
conditions on the operators of a measurement, or of any physical operation. One branch of a
measurement is not rescaled, so its trace is the chance of that outcome.
-/

namespace Theory.Locc

open Matrix
open scoped ComplexOrder MatrixOrder Kronecker

/-! ## Unentangled states -/

section Basic

variable {m n : Type*}

/-- A state of a pair is unentangled (separable) when it is a finite sum of products of
positive matrices. No normalization is asked here. The trace is handled separately. -/
def Separable (ρ : Matrix (m × n) (m × n) ℂ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (α : κ → Matrix m m ℂ) (β : κ → Matrix n n ℂ),
    (∀ k, (α k).PosSemidef) ∧ (∀ k, (β k).PosSemidef) ∧ ρ = ∑ k, α k ⊗ₖ β k

/-- A product of two positive matrices is unentangled. -/
theorem separable_product {α : Matrix m m ℂ} {β : Matrix n n ℂ} (hα : α.PosSemidef)
    (hβ : β.PosSemidef) : Separable (α ⊗ₖ β) :=
  ⟨Unit, inferInstance, fun _ => α, fun _ => β, fun _ => hα, fun _ => hβ, by simp⟩

/-- The zero matrix counts as unentangled. It is the empty sum. -/
theorem Separable.zero : Separable (0 : Matrix (m × n) (m × n) ℂ) :=
  ⟨Empty, inferInstance, fun _ => 0, fun _ => 0, fun k => k.elim, fun k => k.elim, by simp⟩

/-- Two unentangled states add up to an unentangled state. -/
theorem Separable.add {ρ σ : Matrix (m × n) (m × n) ℂ} (hρ : Separable ρ)
    (hσ : Separable σ) : Separable (ρ + σ) := by
  obtain ⟨κ₁, _, α₁, β₁, hα₁, hβ₁, rfl⟩ := hρ
  obtain ⟨κ₂, _, α₂, β₂, hα₂, hβ₂, rfl⟩ := hσ
  refine ⟨κ₁ ⊕ κ₂, inferInstance, Sum.elim α₁ α₂, Sum.elim β₁ β₂, ?_, ?_, ?_⟩
  · rintro (k | k)
    · exact hα₁ k
    · exact hα₂ k
  · rintro (k | k)
    · exact hβ₁ k
    · exact hβ₂ k
  · exact (Fintype.sum_sum_type fun k => Sum.elim α₁ α₂ k ⊗ₖ Sum.elim β₁ β₂ k).symm

/-- Any finite sum of unentangled states is unentangled. -/
theorem Separable.sum {ι : Type*} (s : Finset ι) (ρ : ι → Matrix (m × n) (m × n) ℂ)
    (h : ∀ i ∈ s, Separable (ρ i)) : Separable (∑ i ∈ s, ρ i) :=
  Finset.sum_induction ρ Separable (fun _ _ => Separable.add) Separable.zero h

/-- A multiple of an unentangled state by a number that is not negative is unentangled. -/
theorem Separable.smul {ρ : Matrix (m × n) (m × n) ℂ} (hρ : Separable ρ) {c : ℝ}
    (hc : 0 ≤ c) : Separable ((c : ℂ) • ρ) := by
  obtain ⟨κ, _, α, β, hα, hβ, rfl⟩ := hρ
  refine ⟨κ, inferInstance, fun k => (c : ℂ) • α k, β, fun k => ?_, hβ, ?_⟩
  · exact (hα k).smul (Complex.zero_le_real.mpr hc)
  · rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => (Matrix.smul_kronecker _ _ _).symm

/-- A product with a sum on the right is the sum of the products. -/
theorem kronecker_sum {ι : Type*} (s : Finset ι) (X : Matrix m m ℂ) (Y : ι → Matrix n n ℂ) :
    X ⊗ₖ (∑ j ∈ s, Y j) = ∑ j ∈ s, X ⊗ₖ Y j := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.sum_apply, Finset.mul_sum]

/-- A product with a sum on the left is the sum of the products. -/
theorem sum_kronecker {ι : Type*} (s : Finset ι) (X : ι → Matrix m m ℂ) (Y : Matrix n n ℂ) :
    (∑ i ∈ s, X i) ⊗ₖ Y = ∑ i ∈ s, X i ⊗ₖ Y := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.sum_apply, Finset.sum_mul]

end Basic

/-! ## Local operations and classical communication -/

section Operations

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Local operations keep a state unentangled.** Alice applies `A` to her part and Bob
applies `B` to his. Here `A` and `B` are any matrices, for example one branch of a
measurement. -/
theorem Separable.local {ρ : Matrix (m × n) (m × n) ℂ} (hρ : Separable ρ) (A : Matrix m m ℂ)
    (B : Matrix n n ℂ) : Separable ((A ⊗ₖ B) * ρ * (A ⊗ₖ B)ᴴ) := by
  obtain ⟨κ, _, α, β, hα, hβ, rfl⟩ := hρ
  refine ⟨κ, inferInstance, fun k => A * α k * Aᴴ, fun k => B * β k * Bᴴ,
    fun k => (hα k).mul_mul_conjTranspose_same A,
    fun k => (hβ k).mul_mul_conjTranspose_same B, ?_⟩
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

/-- **One round of local operations and classical communication.** Alice measures with the
operators `A i` and tells Bob the outcome `i`. Bob then applies the operators `B i j`, which
may depend on what he was told. An unentangled state stays unentangled. -/
theorem Separable.locc_round {ι J : Type*} [Fintype ι] [Fintype J]
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : Separable ρ)
    (A : ι → Matrix m m ℂ) (B : ι → J → Matrix n n ℂ) :
    Separable (∑ i, ∑ j, (A i ⊗ₖ B i j) * ρ * (A i ⊗ₖ B i j)ᴴ) :=
  Separable.sum _ _ fun i _ => Separable.sum _ _ fun j _ => hρ.local (A i) (B i j)

/-- **The mirror round.** Bob measures with the operators `B j` and tells Alice the outcome
`j`. Alice then applies the operators `A j i`. An unentangled state stays unentangled. -/
theorem Separable.locc_round' {ι J : Type*} [Fintype ι] [Fintype J]
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : Separable ρ)
    (A : J → ι → Matrix m m ℂ) (B : J → Matrix n n ℂ) :
    Separable (∑ j, ∑ i, (A j i ⊗ₖ B j) * ρ * (A j i ⊗ₖ B j)ᴴ) :=
  Separable.sum _ _ fun j _ => Separable.sum _ _ fun i _ => hρ.local (A j i) (B j)

/-- An unentangled state is a positive matrix. -/
theorem Separable.posSemidef {ρ : Matrix (m × n) (m × n) ℂ} (hρ : Separable ρ) :
    ρ.PosSemidef := by
  obtain ⟨κ, _, α, β, hα, hβ, rfl⟩ := hρ
  exact Matrix.posSemidef_sum _ fun k _ => (hα k).kronecker (hβ k)

end Operations

/-! ## Facts about one system -/

section OneSystem

variable {l : Type*} [Fintype l] [DecidableEq l]

/-- A family of operators that resolves the identity keeps the trace. -/
theorem trace_round {ι J : Type*} [Fintype ι] [Fintype J] (K : ι → J → Matrix l l ℂ)
    (ρ : Matrix l l ℂ) (h : ∑ i, ∑ j, (K i j)ᴴ * K i j = 1) :
    (∑ i, ∑ j, K i j * ρ * (K i j)ᴴ).trace = ρ.trace := by
  calc (∑ i, ∑ j, K i j * ρ * (K i j)ᴴ).trace
      = ∑ i, ∑ j, ((K i j)ᴴ * K i j * ρ).trace := by
        rw [Matrix.trace_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.trace_sum]
        exact Finset.sum_congr rfl fun j _ => Matrix.trace_mul_cycle _ _ _
    _ = ((∑ i, ∑ j, (K i j)ᴴ * K i j) * ρ).trace := by
        rw [Matrix.sum_mul, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.sum_mul, Matrix.trace_sum]
    _ = ρ.trace := by rw [h, Matrix.one_mul]

/-- The same with one index, branch by branch. The traces of the branches add up to the
trace of the state. -/
theorem trace_kraus {ι : Type*} [Fintype ι] (K : ι → Matrix l l ℂ) (ρ : Matrix l l ℂ)
    (h : ∑ i, (K i)ᴴ * K i = 1) : ∑ i, (K i * ρ * (K i)ᴴ).trace = ρ.trace := by
  calc ∑ i, (K i * ρ * (K i)ᴴ).trace
      = ∑ i, ((K i)ᴴ * K i * ρ).trace :=
        Finset.sum_congr rfl fun i _ => Matrix.trace_mul_cycle _ _ _
    _ = ((∑ i, (K i)ᴴ * K i) * ρ).trace := by rw [Matrix.sum_mul, Matrix.trace_sum]
    _ = ρ.trace := by rw [h, Matrix.one_mul]

/-- A yes-or-no question has an average between minus and plus the total weight. Here `A` is
an observable with readings `+1` and `-1` (it is Hermitian and squares to one) and `α` is a
positive matrix that need not have trace 1. -/
theorem expectation_le_trace (α A : Matrix l l ℂ) (hα : α.PosSemidef) (hA : A.IsHermitian)
    (hA2 : A * A = 1) : |((α * A).trace).re| ≤ (α.trace).re ∧ ((α * A).trace).im = 0 := by
  have hminus : (1 - A)ᴴ * (1 - A) = (1 - A) + (1 - A) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hA.eq]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hA2]
    abel
  have hplus : (1 + A)ᴴ * (1 + A) = (1 + A) + (1 + A) := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hA.eq]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hA2]
    abel
  obtain ⟨h1, h2⟩ := Capacity.trace_mul_posSemidef_nonneg α _ hα
    (Matrix.posSemidef_conjTranspose_mul_self (1 - A))
  obtain ⟨h3, _⟩ := Capacity.trace_mul_posSemidef_nonneg α _ hα
    (Matrix.posSemidef_conjTranspose_mul_self (1 + A))
  have tminus : (α * ((1 - A) + (1 - A))).trace
      = (α.trace - (α * A).trace) + (α.trace - (α * A).trace) := by
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
  have tplus : (α * ((1 + A) + (1 + A))).trace
      = (α.trace + (α * A).trace) + (α.trace + (α * A).trace) := by
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_add, Matrix.mul_one, Matrix.trace_add]
  have him : (α.trace).im = 0 := (Complex.nonneg_iff.mp hα.trace_nonneg).2.symm
  rw [hminus, tminus, Complex.add_re, Complex.sub_re] at h1
  rw [hminus, tminus, Complex.add_im, Complex.sub_im, him] at h2
  rw [hplus, tplus, Complex.add_re, Complex.add_re] at h3
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩

end OneSystem

/-- The CHSH bound for four numbers, with a scale. If `a` and `a'` have size at most `s`, and
`b` and `b'` have size at most `t`, the CHSH combination has size at most `2 s t`. -/
theorem chsh_real_scaled (a a' b b' s t : ℝ) (ha : |a| ≤ s) (ha' : |a'| ≤ s) (hb : |b| ≤ t)
    (hb' : |b'| ≤ t) : |a * b + a * b' + a' * b - a' * b'| ≤ 2 * s * t := by
  have hs : 0 ≤ s := (abs_nonneg a).trans ha
  have h1 : |a * (b + b')| ≤ s * |b + b'| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  have h2 : |a' * (b - b')| ≤ s * |b - b'| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ha' (abs_nonneg _)
  have h3 : |b + b'| + |b - b'| ≤ 2 * t := by
    rw [abs_le] at hb hb'
    rcases abs_cases (b + b') with ⟨h, _⟩ | ⟨h, _⟩ <;>
      rcases abs_cases (b - b') with ⟨h', _⟩ | ⟨h', _⟩ <;> linarith
  have e : a * b + a * b' + a' * b - a' * b' = a * (b + b') + a' * (b - b') := by ring
  rw [e]
  calc |a * (b + b') + a' * (b - b')| ≤ |a * (b + b')| + |a' * (b - b')| := abs_add_le _ _
    _ ≤ s * |b + b'| + s * |b - b'| := add_le_add h1 h2
    _ = s * (|b + b'| + |b - b'|) := by ring
    _ ≤ s * (2 * t) := mul_le_mul_of_nonneg_left h3 hs
    _ = 2 * s * t := by ring

/-! ## Rounds keep the trace, and unentangled states obey the CHSH bound -/

section Rounds

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The operators of a round in which Alice speaks first resolve the identity. -/
theorem kraus_sum_eq_one {ι J : Type*} [Fintype ι] [Fintype J]
    (A : ι → Matrix m m ℂ) (B : ι → J → Matrix n n ℂ)
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∀ i, ∑ j, (B i j)ᴴ * B i j = 1) :
    ∑ i, ∑ j, (A i ⊗ₖ B i j)ᴴ * (A i ⊗ₖ B i j) = 1 := by
  calc ∑ i, ∑ j, (A i ⊗ₖ B i j)ᴴ * (A i ⊗ₖ B i j)
      = ∑ i, ∑ j, ((A i)ᴴ * A i) ⊗ₖ ((B i j)ᴴ * B i j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    _ = ∑ i, ((A i)ᴴ * A i) ⊗ₖ (1 : Matrix n n ℂ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← kronecker_sum, hB i]
    _ = 1 := by
        rw [← sum_kronecker, hA, Matrix.one_kronecker_one]

/-- The operators of a round in which Bob speaks first resolve the identity. -/
theorem kraus_sum_eq_one' {ι J : Type*} [Fintype ι] [Fintype J]
    (A : J → ι → Matrix m m ℂ) (B : J → Matrix n n ℂ)
    (hB : ∑ j, (B j)ᴴ * B j = 1) (hA : ∀ j, ∑ i, (A j i)ᴴ * A j i = 1) :
    ∑ j, ∑ i, (A j i ⊗ₖ B j)ᴴ * (A j i ⊗ₖ B j) = 1 := by
  calc ∑ j, ∑ i, (A j i ⊗ₖ B j)ᴴ * (A j i ⊗ₖ B j)
      = ∑ j, ∑ i, ((A j i)ᴴ * A j i) ⊗ₖ ((B j)ᴴ * B j) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    _ = ∑ j, (1 : Matrix m m ℂ) ⊗ₖ ((B j)ᴴ * B j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← sum_kronecker, hA j]
    _ = 1 := by
        rw [← kronecker_sum, hB, Matrix.one_kronecker_one]

/-- Alice's operators alone resolve the identity of the pair. -/
theorem kraus_alice_sum {ι : Type*} [Fintype ι] (A : ι → Matrix m m ℂ)
    (hA : ∑ i, (A i)ᴴ * A i = 1) :
    ∑ i, (A i ⊗ₖ (1 : Matrix n n ℂ))ᴴ * (A i ⊗ₖ (1 : Matrix n n ℂ)) = 1 := by
  calc ∑ i, (A i ⊗ₖ (1 : Matrix n n ℂ))ᴴ * (A i ⊗ₖ (1 : Matrix n n ℂ))
      = ∑ i, ((A i)ᴴ * A i) ⊗ₖ (1 : Matrix n n ℂ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
          Matrix.conjTranspose_one, Matrix.one_mul]
    _ = 1 := by
        rw [← sum_kronecker, hA, Matrix.one_kronecker_one]

/-- Bob's operators alone resolve the identity of the pair. -/
theorem kraus_bob_sum {J : Type*} [Fintype J] (B : J → Matrix n n ℂ)
    (hB : ∑ j, (B j)ᴴ * B j = 1) :
    ∑ j, ((1 : Matrix m m ℂ) ⊗ₖ B j)ᴴ * ((1 : Matrix m m ℂ) ⊗ₖ B j) = 1 := by
  calc ∑ j, ((1 : Matrix m m ℂ) ⊗ₖ B j)ᴴ * ((1 : Matrix m m ℂ) ⊗ₖ B j)
      = ∑ j, (1 : Matrix m m ℂ) ⊗ₖ ((B j)ᴴ * B j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
          Matrix.conjTranspose_one, Matrix.one_mul]
    _ = 1 := by
        rw [← kronecker_sum, hB, Matrix.one_kronecker_one]

/-- **A round keeps the trace.** If Alice's operators and each of Bob's sets of operators
resolve the identity, the state after the round has the trace it had before. -/
theorem locc_round_trace {ι J : Type*} [Fintype ι] [Fintype J]
    (ρ : Matrix (m × n) (m × n) ℂ) (A : ι → Matrix m m ℂ) (B : ι → J → Matrix n n ℂ)
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∀ i, ∑ j, (B i j)ᴴ * B i j = 1) :
    (∑ i, ∑ j, (A i ⊗ₖ B i j) * ρ * (A i ⊗ₖ B i j)ᴴ).trace = ρ.trace :=
  trace_round (fun i j => A i ⊗ₖ B i j) ρ (kraus_sum_eq_one A B hA hB)

/-- The mirror round keeps the trace too. -/
theorem locc_round_trace' {ι J : Type*} [Fintype ι] [Fintype J]
    (ρ : Matrix (m × n) (m × n) ℂ) (A : J → ι → Matrix m m ℂ) (B : J → Matrix n n ℂ)
    (hB : ∑ j, (B j)ᴴ * B j = 1) (hA : ∀ j, ∑ i, (A j i)ᴴ * A j i = 1) :
    (∑ j, ∑ i, (A j i ⊗ₖ B j) * ρ * (A j i ⊗ₖ B j)ᴴ).trace = ρ.trace :=
  trace_round (fun j i => A j i ⊗ₖ B j) ρ (kraus_sum_eq_one' A B hB hA)

/-- The CHSH combination for one product of positive matrices, with the scale kept. -/
theorem chsh_product_le (α : Matrix m m ℂ) (β : Matrix n n ℂ) (hα : α.PosSemidef)
    (hβ : β.PosSemidef) (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ)
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian) (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hA₀sq : A₀ * A₀ = 1) (hA₁sq : A₁ * A₁ = 1) (hB₀sq : B₀ * B₀ = 1) (hB₁sq : B₁ * B₁ = 1) :
    |(((α ⊗ₖ β) * (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace).re|
      ≤ 2 * (α.trace).re * (β.trace).re := by
  obtain ⟨ha₀, ia₀⟩ := expectation_le_trace α A₀ hα hA₀ hA₀sq
  obtain ⟨ha₁, ia₁⟩ := expectation_le_trace α A₁ hα hA₁ hA₁sq
  obtain ⟨hb₀, ib₀⟩ := expectation_le_trace β B₀ hβ hB₀ hB₀sq
  obtain ⟨hb₁, ib₁⟩ := expectation_le_trace β B₁ hβ hB₁ hB₁sq
  have key : ((α ⊗ₖ β) * (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace
      = (α * A₀).trace * (β * B₀).trace + (α * A₀).trace * (β * B₁).trace
        + (α * A₁).trace * (β * B₀).trace - (α * A₁).trace * (β * B₁).trace := by
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_add, Capacity.trace_kronecker_mul, Capacity.trace_kronecker_mul,
      Capacity.trace_kronecker_mul, Capacity.trace_kronecker_mul]
  have hre : ((α * A₀).trace * (β * B₀).trace + (α * A₀).trace * (β * B₁).trace
        + (α * A₁).trace * (β * B₀).trace - (α * A₁).trace * (β * B₁).trace).re
      = ((α * A₀).trace).re * ((β * B₀).trace).re + ((α * A₀).trace).re * ((β * B₁).trace).re
        + ((α * A₁).trace).re * ((β * B₀).trace).re
        - ((α * A₁).trace).re * ((β * B₁).trace).re := by
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, ia₀, ia₁, ib₀, ib₁, mul_zero,
      sub_zero]
  rw [key, hre]
  exact chsh_real_scaled _ _ _ _ _ _ ha₀ ha₁ hb₀ hb₁

/-- In an unentangled state the CHSH combination has size at most twice the trace. Alice and
Bob each pick one of two yes-or-no measurements with readings `+1` and `-1`. -/
theorem Separable.chsh_le {ρ : Matrix (m × n) (m × n) ℂ} (hρ : Separable ρ)
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ)
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian) (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hA₀sq : A₀ * A₀ = 1) (hA₁sq : A₁ * A₁ = 1) (hB₀sq : B₀ * B₀ = 1) (hB₁sq : B₁ * B₁ = 1) :
    |((ρ * (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace).re| ≤ 2 * (ρ.trace).re := by
  obtain ⟨κ, _, α, β, hα, hβ, rfl⟩ := hρ
  have hsum : (((∑ k, α k ⊗ₖ β k) * (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace).re
      = ∑ k, (((α k ⊗ₖ β k) * (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace).re := by
    rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  have htr : ((∑ k, α k ⊗ₖ β k).trace).re = ∑ k, ((α k).trace).re * ((β k).trace).re := by
    rw [Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have him : ((α k).trace).im = 0 := (Complex.nonneg_iff.mp (hα k).trace_nonneg).2.symm
    rw [Matrix.trace_kronecker, Complex.mul_re, him, zero_mul, sub_zero]
  rw [hsum, htr]
  calc |∑ k, (((α k ⊗ₖ β k) * (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace).re|
      ≤ ∑ k, |(((α k ⊗ₖ β k) * (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace).re| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, 2 * ((α k).trace).re * ((β k).trace).re :=
        Finset.sum_le_sum fun k _ => chsh_product_le (α k) (β k) (hα k) (hβ k) A₀ A₁ B₀ B₁
          hA₀ hA₁ hB₀ hB₁ hA₀sq hA₁sq hB₀sq hB₁sq
    _ = 2 * ∑ k, ((α k).trace).re * ((β k).trace).re := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _

/-- **An unentangled state never beats 2 in the CHSH game.** The state has trace 1. Alice and
Bob each pick one of two yes-or-no measurements with readings `+1` and `-1`. The CHSH
combination of the four average products has size at most 2. -/
theorem Separable.chsh {ρ : Matrix (m × n) (m × n) ℂ} (hρ : Separable ρ) (htr : ρ.trace = 1)
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ)
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian) (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hA₀sq : A₀ * A₀ = 1) (hA₁sq : A₁ * A₁ = 1) (hB₀sq : B₀ * B₀ = 1) (hB₁sq : B₁ * B₁ = 1) :
    |((ρ * (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace).re| ≤ 2 := by
  have h := hρ.chsh_le A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁ hA₀sq hA₁sq hB₀sq hB₁sq
  rw [htr, Complex.one_re, mul_one] at h
  exact h

/-- **One round of local operations and classical communication cannot beat 2.** Start from
an unentangled state of trace 1. Let Alice measure, tell Bob the outcome, and let Bob act on
what he heard. The state that results still obeys the CHSH bound. -/
theorem locc_cannot_beat_chsh {ι J : Type*} [Fintype ι] [Fintype J]
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : Separable ρ) (htr : ρ.trace = 1)
    (A : ι → Matrix m m ℂ) (B : ι → J → Matrix n n ℂ)
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∀ i, ∑ j, (B i j)ᴴ * B i j = 1)
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ)
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian) (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hA₀sq : A₀ * A₀ = 1) (hA₁sq : A₁ * A₁ = 1) (hB₀sq : B₀ * B₀ = 1) (hB₁sq : B₁ * B₁ = 1) :
    |(((∑ i, ∑ j, (A i ⊗ₖ B i j) * ρ * (A i ⊗ₖ B i j)ᴴ) *
        (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace).re| ≤ 2 :=
  (hρ.locc_round A B).chsh ((locc_round_trace ρ A B hA hB).trans htr) A₀ A₁ B₀ B₁
    hA₀ hA₁ hB₀ hB₁ hA₀sq hA₁sq hB₀sq hB₁sq

/-! ## Whole procedures -/

/-- `Reachable ρ σ` says that the state `σ` can be made from the state `ρ` by local operations
and classical communication. A procedure is a tree. At each step one party measures the
system in hand and announces the outcome. What happens next may depend on everything
announced so far. A branch is not rescaled, so its trace is its chance. The state at the end
is the sum over all branches. -/
inductive Reachable : Matrix (m × n) (m × n) ℂ → Matrix (m × n) (m × n) ℂ → Prop
  /-- Doing nothing. -/
  | refl (ρ : Matrix (m × n) (m × n) ℂ) : Reachable ρ ρ
  /-- Alice measures with the operators `A i` and announces the outcome `i`. The rest of the
  procedure may depend on `i`. -/
  | alice {ρ : Matrix (m × n) (m × n) ℂ} {ι : Type} [Fintype ι] (A : ι → Matrix m m ℂ)
      (hA : ∑ i, (A i)ᴴ * A i = 1) (σ : ι → Matrix (m × n) (m × n) ℂ)
      (h : ∀ i, Reachable
        ((A i ⊗ₖ (1 : Matrix n n ℂ)) * ρ * (A i ⊗ₖ (1 : Matrix n n ℂ))ᴴ) (σ i)) :
      Reachable ρ (∑ i, σ i)
  /-- Bob measures with the operators `B j` and announces the outcome `j`. The rest of the
  procedure may depend on `j`. -/
  | bob {ρ : Matrix (m × n) (m × n) ℂ} {J : Type} [Fintype J] (B : J → Matrix n n ℂ)
      (hB : ∑ j, (B j)ᴴ * B j = 1) (σ : J → Matrix (m × n) (m × n) ℂ)
      (h : ∀ j, Reachable
        (((1 : Matrix m m ℂ) ⊗ₖ B j) * ρ * ((1 : Matrix m m ℂ) ⊗ₖ B j)ᴴ) (σ j)) :
      Reachable ρ (∑ j, σ j)

/-- One round, in which Alice measures and Bob then acts on what he heard, is such a
procedure. -/
theorem Reachable.round {ι J : Type} [Fintype ι] [Fintype J] (ρ : Matrix (m × n) (m × n) ℂ)
    (A : ι → Matrix m m ℂ) (B : ι → J → Matrix n n ℂ)
    (hA : ∑ i, (A i)ᴴ * A i = 1) (hB : ∀ i, ∑ j, (B i j)ᴴ * B i j = 1) :
    Reachable ρ (∑ i, ∑ j, (A i ⊗ₖ B i j) * ρ * (A i ⊗ₖ B i j)ᴴ) := by
  refine Reachable.alice A hA _ fun i => Reachable.bob (B i) (hB i) _ fun j => ?_
  have k : A i ⊗ₖ B i j = ((1 : Matrix m m ℂ) ⊗ₖ B i j) * (A i ⊗ₖ (1 : Matrix n n ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [k, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  exact Reachable.refl _

/-- A procedure keeps the trace, however many steps it has. -/
theorem Reachable.trace_eq {ρ σ : Matrix (m × n) (m × n) ℂ} (h : Reachable ρ σ) :
    σ.trace = ρ.trace := by
  induction h with
  | refl _ => rfl
  | alice A hA _ _ ih =>
      rw [Matrix.trace_sum]
      simp only [ih]
      exact trace_kraus (fun i => A i ⊗ₖ (1 : Matrix n n ℂ)) _ (kraus_alice_sum A hA)
  | bob B hB _ _ ih =>
      rw [Matrix.trace_sum]
      simp only [ih]
      exact trace_kraus (fun j => (1 : Matrix m m ℂ) ⊗ₖ B j) _ (kraus_bob_sum B hB)

/-- **Classical signals cannot create entanglement.** Start from an unentangled state. After
any procedure of local operations and classical communication, the state is still
unentangled. -/
theorem Reachable.separable {ρ σ : Matrix (m × n) (m × n) ℂ} (h : Reachable ρ σ) :
    Separable ρ → Separable σ := by
  induction h with
  | refl _ => exact id
  | alice A _ _ _ ih =>
      exact fun hρ => Separable.sum _ _ fun i _ => ih i (hρ.local (A i) 1)
  | bob B _ _ _ ih =>
      exact fun hρ => Separable.sum _ _ fun j _ => ih j (hρ.local 1 (B j))

/-- **No such procedure beats 2.** Start from an unentangled state of trace 1. After any
procedure of local operations and classical communication, the state still obeys the CHSH
bound. So a pair that is seen to beat 2 was linked by something that is not classical. -/
theorem Reachable.chsh {ρ σ : Matrix (m × n) (m × n) ℂ} (h : Reachable ρ σ)
    (hρ : Separable ρ) (htr : ρ.trace = 1)
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ)
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian) (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hA₀sq : A₀ * A₀ = 1) (hA₁sq : A₁ * A₁ = 1) (hB₀sq : B₀ * B₀ = 1) (hB₁sq : B₁ * B₁ = 1) :
    |((σ * (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace).re| ≤ 2 :=
  (h.separable hρ).chsh (h.trace_eq.trans htr) A₀ A₁ B₀ B₁
    hA₀ hA₁ hB₀ hB₁ hA₀sq hA₁sq hB₀sq hB₁sq

end Rounds

/-! ## The singlet is entangled -/

section Singlet

/-- Spin of one qubit along a direction in the z-x plane. The direction has component `c`
along z and component `s` along x. So `tilt 1 0` is spin along z, and `tilt 0 1` is spin
along x. -/
def tilt (c s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![(c : ℂ), (s : ℂ); (s : ℂ), -(c : ℂ)]

theorem tilt_apply_00 (c s : ℝ) : tilt c s 0 0 = c := rfl

theorem tilt_apply_01 (c s : ℝ) : tilt c s 0 1 = s := rfl

theorem tilt_apply_10 (c s : ℝ) : tilt c s 1 0 = s := rfl

theorem tilt_apply_11 (c s : ℝ) : tilt c s 1 1 = -c := rfl

/-- A tilted spin is Hermitian. -/
theorem tilt_conjTranspose (c s : ℝ) : (tilt c s)ᴴ = tilt c s := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tilt]

/-- A tilted spin squares to one when its direction has length 1. Its readings are then `+1`
and `-1`. -/
theorem tilt_sq {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : tilt c s * tilt c s = 1 := by
  have hC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast h
  have h1 : (c : ℂ) * c + s * s = 1 := by linear_combination hC
  have h2 : (s : ℂ) * s + -c * -c = 1 := by linear_combination hC
  have h3 : (c : ℂ) * s + s * -c = 0 := by ring
  have h4 : (s : ℂ) * c + -c * s = 0 := by ring
  rw [tilt, Matrix.mul_fin_two, Matrix.one_fin_two, h1, h2, h3, h4]

/-- The singlet vector `01 - 10` of two qubits, not normalized. -/
def singletVec : Fin 2 × Fin 2 → ℂ := fun p =>
  if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0

/-- The singlet state of two qubits as a density matrix: half the projector on `01 - 10`. -/
noncomputable def singlet : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • Matrix.vecMulVec singletVec (star singletVec)

theorem singletVec_00 : singletVec (0, 0) = 0 := by simp [singletVec]

theorem singletVec_01 : singletVec (0, 1) = 1 := by simp [singletVec]

theorem singletVec_10 : singletVec (1, 0) = -1 := by simp [singletVec]

theorem singletVec_11 : singletVec (1, 1) = 0 := by simp [singletVec]

/-- The entries of the singlet state. -/
theorem singlet_apply (p q : Fin 2 × Fin 2) :
    singlet p q = singletVec p * star (singletVec q) / 2 := by
  simp [singlet, Matrix.vecMulVec_apply]
  ring

/-- The singlet is a positive matrix. -/
theorem singlet_posSemidef : singlet.PosSemidef := by
  unfold singlet
  exact (Matrix.posSemidef_vecMulVec_self_star singletVec).smul
    (Complex.zero_le_real.mpr (by norm_num))

/-- The singlet has trace 1. With `singlet_posSemidef` this says it is a state. -/
theorem singlet_trace : singlet.trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    singlet_apply, singletVec_00, singletVec_01, singletVec_10, singletVec_11]
  norm_num

/-- The average of a product of two measurements in the singlet state, written out in the
entries of the two matrices. -/
theorem singlet_corr (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (singlet * (A ⊗ₖ B)).trace
      = (A 0 0 * B 1 1 - A 0 1 * B 1 0 - A 1 0 * B 0 1 + A 1 1 * B 0 0) / 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, singlet_apply, singletVec_00, singletVec_01, singletVec_10,
    singletVec_11, Matrix.kronecker_apply]
  simp only [star_zero, star_one, star_neg]
  ring

/-- In the singlet the average product of two spins is minus the dot product of their
directions. -/
theorem singlet_corr_tilt (c s c' s' : ℝ) :
    (singlet * (tilt c s ⊗ₖ tilt c' s')).trace = ((-(c * c' + s * s') : ℝ) : ℂ) := by
  simp only [singlet_corr, tilt_apply_00, tilt_apply_01, tilt_apply_10, tilt_apply_11]
  push_cast
  ring

/-- The CHSH combination for the singlet. Alice measures spin along z or along x. Bob
measures along the direction `(c, s)` or along its mirror image `(c, -s)`. -/
theorem singlet_chsh (c s : ℝ) :
    (singlet * (tilt 1 0 ⊗ₖ tilt c s + tilt 1 0 ⊗ₖ tilt c (-s) + tilt 0 1 ⊗ₖ tilt c s
      - tilt 0 1 ⊗ₖ tilt c (-s))).trace = ((-(2 * (c + s)) : ℝ) : ℂ) := by
  rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_add, singlet_corr_tilt, singlet_corr_tilt, singlet_corr_tilt,
    singlet_corr_tilt]
  push_cast
  ring

/-- **The singlet scores `2√2`.** Bob's two directions are the diagonals between z and x. The
CHSH combination comes to `-2√2`, and its size is more than 2. -/
theorem singlet_chsh_sqrt_two :
    (singlet * (tilt 1 0 ⊗ₖ tilt (√2 / 2) (√2 / 2) + tilt 1 0 ⊗ₖ tilt (√2 / 2) (-(√2 / 2))
      + tilt 0 1 ⊗ₖ tilt (√2 / 2) (√2 / 2)
      - tilt 0 1 ⊗ₖ tilt (√2 / 2) (-(√2 / 2)))).trace = ((-(2 * √2) : ℝ) : ℂ) := by
  rw [singlet_chsh]
  push_cast
  ring

/-- **The singlet is entangled.** It is not a sum of products of positive matrices, because
it beats the bound that every such sum obeys. -/
theorem singlet_not_separable : ¬ Separable singlet := by
  intro h
  have hcs : (√2 / 2 : ℝ) ^ 2 + (√2 / 2) ^ 2 = 1 := by
    linear_combination (1 / 2 : ℝ) * Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hcs' : (√2 / 2 : ℝ) ^ 2 + (-(√2 / 2)) ^ 2 = 1 := by
    rw [neg_sq]
    exact hcs
  have hb := h.chsh singlet_trace (tilt 1 0) (tilt 0 1) (tilt (√2 / 2) (√2 / 2))
    (tilt (√2 / 2) (-(√2 / 2))) (tilt_conjTranspose _ _) (tilt_conjTranspose _ _)
    (tilt_conjTranspose _ _) (tilt_conjTranspose _ _) (tilt_sq (by norm_num))
    (tilt_sq (by norm_num)) (tilt_sq hcs) (tilt_sq hcs')
  rw [singlet_chsh_sqrt_two, Complex.ofReal_re] at hb
  have h1 : (1 : ℝ) < √2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h2 := (abs_le.mp hb).1
  linarith

/-- **Classical signals cannot make a singlet.** No procedure of local operations and
classical communication turns an unentangled state of two qubits into the singlet. -/
theorem singlet_not_reachable {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hρ : Separable ρ) : ¬ Reachable ρ singlet :=
  fun h => singlet_not_separable (h.separable hρ)

end Singlet

/-! ## Tsirelson's bound for every state -/

section Tsirelson

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Alice's two yes-or-no measurements and Bob's two, lifted to the pair, form a CHSH tuple in
the sense of Mathlib: each squares to one and is self-adjoint, and Alice's commute with Bob's. -/
theorem isCHSHTuple_kronecker (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ)
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian) (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hA₀sq : A₀ * A₀ = 1) (hA₁sq : A₁ * A₁ = 1) (hB₀sq : B₀ * B₀ = 1) (hB₁sq : B₁ * B₁ = 1) :
    IsCHSHTuple (A₀ ⊗ₖ (1 : Matrix n n ℂ)) (A₁ ⊗ₖ (1 : Matrix n n ℂ))
      ((1 : Matrix m m ℂ) ⊗ₖ B₀) ((1 : Matrix m m ℂ) ⊗ₖ B₁) := by
  have sq : ∀ (X : Matrix m m ℂ) (Y : Matrix n n ℂ), X * X = 1 → Y * Y = 1 →
      (X ⊗ₖ Y) ^ 2 = 1 := by
    intro X Y hX hY
    rw [pow_two, ← Matrix.mul_kronecker_mul, hX, hY, Matrix.one_kronecker_one]
  have sa : ∀ (X : Matrix m m ℂ) (Y : Matrix n n ℂ), X.IsHermitian → Y.IsHermitian →
      star (X ⊗ₖ Y) = X ⊗ₖ Y := by
    intro X Y hX hY
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, hX.eq, hY.eq]
  have cm : ∀ (X : Matrix m m ℂ) (Y : Matrix n n ℂ),
      (X ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix m m ℂ) ⊗ₖ Y)
        = ((1 : Matrix m m ℂ) ⊗ₖ Y) * (X ⊗ₖ (1 : Matrix n n ℂ)) := by
    intro X Y
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_one, Matrix.one_mul]
  exact
    { A₀_inv := sq _ _ hA₀sq (Matrix.mul_one 1)
      A₁_inv := sq _ _ hA₁sq (Matrix.mul_one 1)
      B₀_inv := sq _ _ (Matrix.mul_one 1) hB₀sq
      B₁_inv := sq _ _ (Matrix.mul_one 1) hB₁sq
      A₀_sa := sa _ _ hA₀ Matrix.isHermitian_one
      A₁_sa := sa _ _ hA₁ Matrix.isHermitian_one
      B₀_sa := sa _ _ Matrix.isHermitian_one hB₀
      B₁_sa := sa _ _ Matrix.isHermitian_one hB₁
      A₀B₀_commutes := cm _ _
      A₀B₁_commutes := cm _ _
      A₁B₀_commutes := cm _ _
      A₁B₁_commutes := cm _ _ }

/-- A measurement of Alice's times one of Bob's, each lifted to the pair, is their product. -/
theorem lift_mul_lift (X : Matrix m m ℂ) (Y : Matrix n n ℂ) :
    (X ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix m m ℂ) ⊗ₖ Y) = X ⊗ₖ Y := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- **Tsirelson's bound for every state.** Let `ρ` be a state of the pair: a positive matrix of
trace 1. Alice and Bob each pick one of two yes-or-no measurements with readings `+1` and `-1`.
Then the average of the CHSH combination in `ρ` is a real number of size at most `2√2`. The
proof specializes the second-moment inequality for general contractions. -/
theorem tsirelson_state {ρ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ)
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian) (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hA₀sq : A₀ * A₀ = 1) (hA₁sq : A₁ * A₁ = 1) (hB₀sq : B₀ * B₀ = 1) (hB₁sq : B₁ * B₁ = 1) :
    |((ρ * (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace).re| ≤ 2 * √2 ∧
      ((ρ * (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace).im = 0 := by
  exact CHSHMoments.tensor_bound hρ htr A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁
    (by rw [hA₀sq,sub_self]; exact PosSemidef.zero)
    (by rw [hA₁sq,sub_self]; exact PosSemidef.zero)
    (by rw [hB₀sq,sub_self]; exact PosSemidef.zero)
    (by rw [hB₁sq,sub_self]; exact PosSemidef.zero)

end Tsirelson

/-! ## Procedures that add and discard local systems -/

section Ancilla

/-- **Local maps that change the size of a system keep a state unentangled.** Alice applies
`A`, which may take her system to a system of another size, and Bob applies `B`. -/
theorem Separable.map {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : Separable ρ) (A : Matrix m' m ℂ) (B : Matrix n' n ℂ) :
    Separable ((A ⊗ₖ B) * ρ * (A ⊗ₖ B)ᴴ) := by
  obtain ⟨κ, _, α, β, hα, hβ, rfl⟩ := hρ
  refine ⟨κ, inferInstance, fun k => A * α k * Aᴴ, fun k => B * β k * Bᴴ,
    fun k => (hα k).mul_mul_conjTranspose_same A,
    fun k => (hβ k).mul_mul_conjTranspose_same B, ?_⟩
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

variable {m n e : Type*}

/-- Alice adds a system of her own, with levels `e`, in the state `τ`. Her levels become the
pairs `(a, c)`. The new state is `ρ` on the old systems and `τ` on the new one. -/
def ancillaAlice (ρ : Matrix (m × n) (m × n) ℂ) (τ : Matrix e e ℂ) :
    Matrix ((m × e) × n) ((m × e) × n) ℂ :=
  Matrix.of fun x y => ρ (x.1.1, x.2) (y.1.1, y.2) * τ x.1.2 y.1.2

/-- Bob adds a system of his own, with levels `e`, in the state `τ`. -/
def ancillaBob (ρ : Matrix (m × n) (m × n) ℂ) (τ : Matrix e e ℂ) :
    Matrix (m × (n × e)) (m × (n × e)) ℂ :=
  Matrix.of fun x y => ρ (x.1, x.2.1) (y.1, y.2.1) * τ x.2.2 y.2.2

/-- Alice throws away the part `e` of her system. This is the partial trace over `e`. -/
def traceOutAlice [Fintype e] (ρ : Matrix ((m × e) × n) ((m × e) × n) ℂ) :
    Matrix (m × n) (m × n) ℂ :=
  ∑ c : e, ρ.submatrix (fun x => ((x.1, c), x.2)) (fun x => ((x.1, c), x.2))

/-- Bob throws away the part `e` of his system. This is the partial trace over `e`. -/
def traceOutBob [Fintype e] (ρ : Matrix (m × (n × e)) (m × (n × e)) ℂ) :
    Matrix (m × n) (m × n) ℂ :=
  ∑ c : e, ρ.submatrix (fun x => (x.1, (x.2, c))) (fun x => (x.1, (x.2, c)))

/-- Adding a local system in a positive state keeps a state unentangled. -/
theorem Separable.ancillaAlice [Fintype m] [Fintype e] {ρ : Matrix (m × n) (m × n) ℂ}
    (hρ : Separable ρ)
    {τ : Matrix e e ℂ} (hτ : τ.PosSemidef) : Separable (Theory.Locc.ancillaAlice ρ τ) := by
  obtain ⟨κ, _, α, β, hα, hβ, rfl⟩ := hρ
  refine ⟨κ, inferInstance, fun k => α k ⊗ₖ τ, β, fun k => (hα k).kronecker hτ, hβ, ?_⟩
  ext ⟨⟨a, c⟩, b⟩ ⟨⟨a', c'⟩, b'⟩
  simp only [Theory.Locc.ancillaAlice, Matrix.of_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Adding a local system on Bob's side keeps a state unentangled. -/
theorem Separable.ancillaBob [Fintype n] [Fintype e] {ρ : Matrix (m × n) (m × n) ℂ}
    (hρ : Separable ρ)
    {τ : Matrix e e ℂ} (hτ : τ.PosSemidef) : Separable (Theory.Locc.ancillaBob ρ τ) := by
  obtain ⟨κ, _, α, β, hα, hβ, rfl⟩ := hρ
  refine ⟨κ, inferInstance, α, fun k => β k ⊗ₖ τ, hα, fun k => (hβ k).kronecker hτ, ?_⟩
  ext ⟨a, ⟨b, c⟩⟩ ⟨a', ⟨b', c'⟩⟩
  simp only [Theory.Locc.ancillaBob, Matrix.of_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Throwing away a part of Alice's system keeps a state unentangled. -/
theorem Separable.traceOutAlice [Fintype e] {ρ : Matrix ((m × e) × n) ((m × e) × n) ℂ}
    (hρ : Separable ρ) : Separable (Theory.Locc.traceOutAlice ρ) := by
  obtain ⟨κ, _, α, β, hα, hβ, rfl⟩ := hρ
  refine Separable.sum _ _ fun c _ => ?_
  have h : (∑ k, α k ⊗ₖ β k).submatrix (fun x : m × n => ((x.1, c), x.2))
        (fun x : m × n => ((x.1, c), x.2))
      = ∑ k, (α k).submatrix (fun a => (a, c)) (fun a => (a, c)) ⊗ₖ β k := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]
  rw [h]
  exact Separable.sum _ _ fun k _ => separable_product ((hα k).submatrix _) (hβ k)

/-- Throwing away a part of Bob's system keeps a state unentangled. -/
theorem Separable.traceOutBob [Fintype e] {ρ : Matrix (m × (n × e)) (m × (n × e)) ℂ}
    (hρ : Separable ρ) : Separable (Theory.Locc.traceOutBob ρ) := by
  obtain ⟨κ, _, α, β, hα, hβ, rfl⟩ := hρ
  refine Separable.sum _ _ fun c _ => ?_
  have h : (∑ k, α k ⊗ₖ β k).submatrix (fun x : m × n => (x.1, (x.2, c)))
        (fun x : m × n => (x.1, (x.2, c)))
      = ∑ k, α k ⊗ₖ (β k).submatrix (fun b => (b, c)) (fun b => (b, c)) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]
  rw [h]
  exact Separable.sum _ _ fun k _ => separable_product (hα k) ((hβ k).submatrix _)

variable [Fintype m] [Fintype n] [Fintype e]

/-- The trace after adding a system is the product of the two traces. -/
theorem ancillaAlice_trace (ρ : Matrix (m × n) (m × n) ℂ) (τ : Matrix e e ℂ) :
    (ancillaAlice ρ τ).trace = ρ.trace * τ.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Theory.Locc.ancillaAlice, Matrix.of_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]

/-- The trace after Bob adds a system is the product of the two traces. -/
theorem ancillaBob_trace (ρ : Matrix (m × n) (m × n) ℂ) (τ : Matrix e e ℂ) :
    (ancillaBob ρ τ).trace = ρ.trace * τ.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Theory.Locc.ancillaBob, Matrix.of_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]

/-- Throwing away a part keeps the trace. -/
theorem traceOutAlice_trace (ρ : Matrix ((m × e) × n) ((m × e) × n) ℂ) :
    (traceOutAlice ρ).trace = ρ.trace := by
  rw [Theory.Locc.traceOutAlice, Matrix.trace_sum]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- Throwing away a part of Bob's system keeps the trace. -/
theorem traceOutBob_trace (ρ : Matrix (m × (n × e)) (m × (n × e)) ℂ) :
    (traceOutBob ρ).trace = ρ.trace := by
  rw [Theory.Locc.traceOutBob, Matrix.trace_sum]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

omit [Fintype m] [Fintype n] in
/-- Adding a system and then throwing it away gives back the state, times the trace of the
added state. So the two steps are what their names say. -/
theorem traceOutAlice_ancillaAlice (ρ : Matrix (m × n) (m × n) ℂ) (τ : Matrix e e ℂ) :
    traceOutAlice (ancillaAlice ρ τ) = τ.trace • ρ := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [Theory.Locc.traceOutAlice, Theory.Locc.ancillaAlice, Matrix.sum_apply,
    Matrix.submatrix_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.trace, Matrix.diag_apply,
    smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

/-- A family of rectangular operators that resolves the identity keeps the trace. -/
theorem trace_kraus_rect {l l' ι : Type*} [Fintype l] [Fintype l'] [Fintype ι]
    (K : ι → Matrix l' l ℂ) (ρ : Matrix l l ℂ) [DecidableEq l]
    (h : ∑ i, (K i)ᴴ * K i = 1) : ∑ i, (K i * ρ * (K i)ᴴ).trace = ρ.trace := by
  calc ∑ i, (K i * ρ * (K i)ᴴ).trace
      = ∑ i, ((K i)ᴴ * K i * ρ).trace :=
        Finset.sum_congr rfl fun i _ => Matrix.trace_mul_cycle _ _ _
    _ = ((∑ i, (K i)ᴴ * K i) * ρ).trace := by rw [Matrix.sum_mul, Matrix.trace_sum]
    _ = ρ.trace := by rw [h, Matrix.one_mul]

end Ancilla

/-- The systems of a lab at one moment: Alice's levels `A`, Bob's levels `B` and the state of
the pair. The sizes of `A` and `B` may change during a procedure. -/
structure LabState where
  /-- Alice's levels. -/
  A : Type
  /-- Bob's levels. -/
  B : Type
  [fintypeA : Fintype A]
  [decEqA : DecidableEq A]
  [fintypeB : Fintype B]
  [decEqB : DecidableEq B]
  /-- The state of the pair. -/
  ρ : Matrix (A × B) (A × B) ℂ

attribute [instance] LabState.fintypeA LabState.decEqA LabState.fintypeB LabState.decEqB

/-- `LabReachable S T` says that the lab `T` can be made from the lab `S` by local operations and
classical communication, with local systems added and thrown away. A procedure is a tree. At a
measurement step one party applies operators `K i` that resolve the identity and may change the
size of that party's system, and announces `i`. What happens next may depend on everything
announced so far. A branch is not rescaled, so its trace is its chance, and the state at the end
is the sum over all branches, which must end with systems of the same sizes. Between
measurements a party may add a system of its own in any state, or throw away a part of its own
system. -/
inductive LabReachable : LabState → LabState → Prop
  /-- Doing nothing. -/
  | refl (S : LabState) : LabReachable S S
  /-- Alice measures with the operators `K i` and announces `i`. -/
  | alice (S : LabState) {A' : Type} [Fintype A'] [DecidableEq A'] {ι : Type} [Fintype ι]
      (K : ι → Matrix A' S.A ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1)
      {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
      (σ : ι → Matrix (C × D) (C × D) ℂ)
      (h : ∀ i, LabReachable
        (LabState.mk A' S.B
          ((K i ⊗ₖ (1 : Matrix S.B S.B ℂ)) * S.ρ * (K i ⊗ₖ (1 : Matrix S.B S.B ℂ))ᴴ))
        (LabState.mk C D (σ i))) :
      LabReachable S (LabState.mk C D (∑ i, σ i))
  /-- Bob measures with the operators `K j` and announces `j`. -/
  | bob (S : LabState) {B' : Type} [Fintype B'] [DecidableEq B'] {J : Type} [Fintype J]
      (K : J → Matrix B' S.B ℂ) (hK : ∑ j, (K j)ᴴ * K j = 1)
      {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
      (σ : J → Matrix (C × D) (C × D) ℂ)
      (h : ∀ j, LabReachable
        (LabState.mk S.A B'
          (((1 : Matrix S.A S.A ℂ) ⊗ₖ K j) * S.ρ * ((1 : Matrix S.A S.A ℂ) ⊗ₖ K j)ᴴ))
        (LabState.mk C D (σ j))) :
      LabReachable S (LabState.mk C D (∑ j, σ j))
  /-- Alice adds a system of her own in the state `τ`. -/
  | addAlice (S : LabState) {E : Type} [Fintype E] [DecidableEq E] (τ : Matrix E E ℂ)
      (hτ : τ.PosSemidef) (hτ1 : τ.trace = 1) (T : LabState)
      (h : LabReachable (LabState.mk (S.A × E) S.B (ancillaAlice S.ρ τ)) T) :
      LabReachable S T
  /-- Bob adds a system of his own in the state `τ`. -/
  | addBob (S : LabState) {E : Type} [Fintype E] [DecidableEq E] (τ : Matrix E E ℂ)
      (hτ : τ.PosSemidef) (hτ1 : τ.trace = 1) (T : LabState)
      (h : LabReachable (LabState.mk S.A (S.B × E) (ancillaBob S.ρ τ)) T) :
      LabReachable S T
  /-- Alice throws away the part `E` of her system. -/
  | discardAlice {A' E B : Type} [Fintype A'] [DecidableEq A'] [Fintype E] [DecidableEq E]
      [Fintype B] [DecidableEq B] (ρ : Matrix ((A' × E) × B) ((A' × E) × B) ℂ) (T : LabState)
      (h : LabReachable (LabState.mk A' B (traceOutAlice ρ)) T) :
      LabReachable (LabState.mk (A' × E) B ρ) T
  /-- Bob throws away the part `E` of his system. -/
  | discardBob {A B' E : Type} [Fintype A] [DecidableEq A] [Fintype B'] [DecidableEq B']
      [Fintype E] [DecidableEq E] (ρ : Matrix (A × (B' × E)) (A × (B' × E)) ℂ) (T : LabState)
      (h : LabReachable (LabState.mk A B' (traceOutBob ρ)) T) :
      LabReachable (LabState.mk A (B' × E) ρ) T

/-- Operators on Alice's side that resolve the identity, lifted to the pair, resolve the
identity of the pair. The operators may change the size of her system. -/
theorem kraus_alice_rect {m m' n ι : Type*} [Fintype m] [DecidableEq m] [Fintype m']
    [Fintype n] [DecidableEq n] [Fintype ι] (K : ι → Matrix m' m ℂ)
    (hK : ∑ i, (K i)ᴴ * K i = 1) :
    ∑ i, (K i ⊗ₖ (1 : Matrix n n ℂ))ᴴ * (K i ⊗ₖ (1 : Matrix n n ℂ)) = 1 := by
  calc ∑ i, (K i ⊗ₖ (1 : Matrix n n ℂ))ᴴ * (K i ⊗ₖ (1 : Matrix n n ℂ))
      = ∑ i, ((K i)ᴴ * K i) ⊗ₖ (1 : Matrix n n ℂ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
          Matrix.conjTranspose_one, Matrix.one_mul]
    _ = 1 := by
        rw [← sum_kronecker, hK, Matrix.one_kronecker_one]

/-- The same on Bob's side. -/
theorem kraus_bob_rect {m n n' ι : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [Fintype n'] [Fintype ι] (K : ι → Matrix n' n ℂ)
    (hK : ∑ i, (K i)ᴴ * K i = 1) :
    ∑ i, ((1 : Matrix m m ℂ) ⊗ₖ K i)ᴴ * ((1 : Matrix m m ℂ) ⊗ₖ K i) = 1 := by
  calc ∑ i, ((1 : Matrix m m ℂ) ⊗ₖ K i)ᴴ * ((1 : Matrix m m ℂ) ⊗ₖ K i)
      = ∑ i, (1 : Matrix m m ℂ) ⊗ₖ ((K i)ᴴ * K i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
          Matrix.conjTranspose_one, Matrix.one_mul]
    _ = 1 := by
        rw [← kronecker_sum, hK, Matrix.one_kronecker_one]

/-- **With added and discarded systems, classical signals still cannot create
entanglement.** -/
theorem LabReachable.separable {S T : LabState} (h : LabReachable S T) :
    Separable S.ρ → Separable T.ρ := by
  induction h with
  | refl _ => exact id
  | alice S K _ σ _ ih =>
      intro hρ
      show Separable (∑ i, σ i)
      exact Separable.sum _ _ fun i _ => ih i (hρ.map (K i) 1)
  | bob S K _ σ _ ih =>
      intro hρ
      show Separable (∑ j, σ j)
      exact Separable.sum _ _ fun j _ => ih j (hρ.map 1 (K j))
  | addAlice S τ hτ _ T _ ih => exact fun hρ => ih (hρ.ancillaAlice hτ)
  | addBob S τ hτ _ T _ ih => exact fun hρ => ih (hρ.ancillaBob hτ)
  | discardAlice ρ T _ ih => exact fun hρ => ih hρ.traceOutAlice
  | discardBob ρ T _ ih => exact fun hρ => ih hρ.traceOutBob

/-- Such a procedure keeps the trace. -/
theorem LabReachable.trace_eq {S T : LabState} (h : LabReachable S T) :
    T.ρ.trace = S.ρ.trace := by
  induction h with
  | refl _ => rfl
  | alice S K hK σ _ ih =>
      show (∑ i, σ i).trace = S.ρ.trace
      rw [Matrix.trace_sum]
      calc ∑ i, (σ i).trace
          = ∑ i, ((K i ⊗ₖ (1 : Matrix S.B S.B ℂ)) * S.ρ
              * (K i ⊗ₖ (1 : Matrix S.B S.B ℂ))ᴴ).trace :=
            Finset.sum_congr rfl fun i _ => ih i
        _ = S.ρ.trace :=
            trace_kraus_rect (fun i => K i ⊗ₖ (1 : Matrix S.B S.B ℂ)) _ (kraus_alice_rect K hK)
  | bob S K hK σ _ ih =>
      show (∑ j, σ j).trace = S.ρ.trace
      rw [Matrix.trace_sum]
      calc ∑ j, (σ j).trace
          = ∑ j, (((1 : Matrix S.A S.A ℂ) ⊗ₖ K j) * S.ρ
              * ((1 : Matrix S.A S.A ℂ) ⊗ₖ K j)ᴴ).trace :=
            Finset.sum_congr rfl fun j _ => ih j
        _ = S.ρ.trace :=
            trace_kraus_rect (fun j => (1 : Matrix S.A S.A ℂ) ⊗ₖ K j) _ (kraus_bob_rect K hK)
  | addAlice S τ _ hτ1 T _ ih =>
      rw [ih]
      show (ancillaAlice S.ρ τ).trace = S.ρ.trace
      rw [ancillaAlice_trace, hτ1, mul_one]
  | addBob S τ _ hτ1 T _ ih =>
      rw [ih]
      show (ancillaBob S.ρ τ).trace = S.ρ.trace
      rw [ancillaBob_trace, hτ1, mul_one]
  | discardAlice ρ T _ ih =>
      rw [ih]
      exact traceOutAlice_trace ρ
  | discardBob ρ T _ ih =>
      rw [ih]
      exact traceOutBob_trace ρ

/-- Every procedure of `Reachable`, which keeps the sizes fixed, is one of these. -/
theorem labReachable_of_reachable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {ρ σ : Matrix (m × n) (m × n) ℂ} (h : Reachable ρ σ) :
    LabReachable (LabState.mk m n ρ) (LabState.mk m n σ) := by
  induction h with
  | refl ρ => exact LabReachable.refl _
  | alice A hA σ _ ih => exact LabReachable.alice (LabState.mk m n _) A hA σ ih
  | bob B hB σ _ ih => exact LabReachable.bob (LabState.mk m n _) B hB σ ih

/-- A run that adds a system to Alice's side in the state `τ` and then throws it away. It ends
where it started. So the steps that change the sizes are not empty. -/
theorem labReachable_ancilla_discard (S : LabState) {E : Type} [Fintype E] [DecidableEq E]
    (τ : Matrix E E ℂ) (hτ : τ.PosSemidef) (hτ1 : τ.trace = 1) :
    LabReachable S (LabState.mk (S.A × E) S.B (ancillaAlice S.ρ τ)) ∧
      LabReachable S (LabState.mk S.A S.B (traceOutAlice (ancillaAlice S.ρ τ))) ∧
      traceOutAlice (ancillaAlice S.ρ τ) = S.ρ := by
  refine ⟨LabReachable.addAlice S τ hτ hτ1 _ (LabReachable.refl _),
    LabReachable.addAlice S τ hτ hτ1 _ (LabReachable.discardAlice _ _ (LabReachable.refl _)),
    ?_⟩
  rw [traceOutAlice_ancillaAlice, hτ1, one_smul]

/-- **No such procedure beats 2.** Start from an unentangled state of trace 1. After any
procedure with added and discarded local systems, the state still obeys the CHSH bound. -/
theorem LabReachable.chsh {S T : LabState} (h : LabReachable S T) (hρ : Separable S.ρ)
    (htr : S.ρ.trace = 1) (A₀ A₁ : Matrix T.A T.A ℂ) (B₀ B₁ : Matrix T.B T.B ℂ)
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian) (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hA₀sq : A₀ * A₀ = 1) (hA₁sq : A₁ * A₁ = 1) (hB₀sq : B₀ * B₀ = 1) (hB₁sq : B₁ * B₁ = 1) :
    |((T.ρ * (A₀ ⊗ₖ B₀ + A₀ ⊗ₖ B₁ + A₁ ⊗ₖ B₀ - A₁ ⊗ₖ B₁)).trace).re| ≤ 2 :=
  (h.separable hρ).chsh (h.trace_eq.trans htr) A₀ A₁ B₀ B₁
    hA₀ hA₁ hB₀ hB₁ hA₀sq hA₁sq hB₀sq hB₁sq

/-- **Classical signals cannot make a singlet, even with added and discarded systems.** No such
procedure turns an unentangled state, of any sizes, into the singlet of two qubits. -/
theorem singlet_not_labReachable {S : LabState} (hS : Separable S.ρ) :
    ¬ LabReachable S (LabState.mk (Fin 2) (Fin 2) singlet) :=
  fun h => singlet_not_separable (h.separable hS)

end Theory.Locc
