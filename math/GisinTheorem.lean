import math.ManyCopyTarget

/-!
# Gisin's theorem: every entangled pure state violates the CHSH inequality

Gisin (Phys. Lett. A 154 (1991) 201) showed that every entangled pure state of two systems
violates the CHSH inequality. Gisin and Peres (Phys. Lett. A 162 (1992) 15) gave explicit
observables in any dimension, and Popescu and Rohrlich (Phys. Lett. A 166 (1992) 293) proved the
two-party statement again and extended it to many parties. This file proves the two-party
statement in the exact format of the open problem `UnsolvedTargets.manyCopyNonlocality` (U9) for
pure states: one copy is enough, with two settings and two outcomes on each side, and every
measurement is projective.

## Main results

* `chsh`, `abs_chsh_le_of_localTable`: a local table with two settings and two outcomes on each
  side has CHSH value at most 2 in size (Bell's inequality for `UnsolvedTargets.localTable`).
* `separable_of_product`: a pure state whose amplitudes factor is unentangled.
* `two_weights`: an entangled pure state has two positive Schmidt weights.
* `gisin`: for a unit vector `ψ` whose density matrix is not `Locc.Separable`, two projective
  two-outcome measurements on each side give a table of `copies (ψ ψ*) 1` that is not local.
* `manyCopyNonlocality_pure`: the conclusion of `UnsolvedTargets.manyCopyNonlocality`, with
  `k = 1` and `X = Y = A = B = 2`, for every rank-one density matrix that is not separable.
* `manyCopyNonlocality_of_mixed`: so the open problem U9 reduces to entangled states that are not
  pure.

## The construction

Write the amplitudes as an `m × n` matrix `M` and diagonalize `M Mᴴ = U D Uᴴ`. The rows of
`B = Uᴴ M` are orthogonal with squared lengths the eigenvalues `λ k`, and `M = U B`. This is the
Schmidt decomposition with unnormalized Bob vectors, obtained from one Hermitian diagonalization.
`Theory.Purifier.schmidt` gives the normalized decomposition; the unnormalized form keeps Bob's
settings free of square roots. If at most one `λ k` is positive, `M` has rank one and the state is a product, so it is
separable. Otherwise pick `λ₁, λ₂ > 0`. Alice measures `σ_z` and `σ_x` on the span of the two
eigenvectors, and Bob measures two reflections on the span of the two rows; the complements go to
outcome `0`. With `α = λ₂` and `β = λ₁ + λ₂` the CHSH value is `2 + 4 λ₁ λ₂² (λ₁ + λ₂) / N`, where
`N = α² λ₁ + β² λ₂`. No square roots or angles are needed.
-/

namespace Theory.GisinTheorem

open Matrix UnsolvedTargets
open scoped Kronecker ComplexOrder

noncomputable section

/-! ## The CHSH bound for local tables -/

/-- The correlation of a table with two outcomes on each side, at settings `x` and `y`.
Outcome `0` reads `+1` and outcome `1` reads `-1`. -/
def corr (p : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ) (x y : Fin 2) : ℝ :=
  p x y 0 0 + p x y 1 1 - p x y 0 1 - p x y 1 0

/-- The CHSH combination of the four correlations. -/
def chsh (p : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ) : ℝ :=
  corr p 0 0 + corr p 0 1 + corr p 1 0 - corr p 1 1

/-- A deterministic table has CHSH value `2` or `-2`. -/
theorem abs_chsh_deterministic (f g : Fin 2 → Fin 2) :
    |chsh (fun x y a b => if f x = a ∧ g y = b then (1 : ℝ) else 0)| ≤ 2 := by
  obtain ⟨a, ha⟩ : ∃ a, f 0 = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, f 1 = b := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, g 0 = c := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, g 1 = d := ⟨_, rfl⟩
  simp only [chsh, corr, ha, hb, hc, hd]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> norm_num

/-- The CHSH value of a mixture of deterministic tables is the mixture of their values. -/
theorem chsh_mixture {N : ℕ} (w : Fin N → ℝ) (f g : Fin N → Fin 2 → Fin 2) :
    chsh (fun x y a b => ∑ i, if f i x = a ∧ g i y = b then w i else 0) =
      ∑ i, w i * chsh (fun x y a b => if f i x = a ∧ g i y = b then (1 : ℝ) else 0) := by
  simp only [chsh, corr, mul_add, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- **Bell's inequality for local tables.** A local table with two settings and two outcomes on
each side has CHSH value at most 2 in size. -/
theorem abs_chsh_le_of_localTable {p : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ} (h : localTable p) :
    |chsh p| ≤ 2 := by
  obtain ⟨N, w, f, g, hw, hw1, hp⟩ := h
  have e : p = fun x y a b => ∑ i, if f i x = a ∧ g i y = b then w i else 0 :=
    funext fun x => funext fun y => funext fun a => funext fun b => hp x y a b
  rw [e, chsh_mixture]
  calc |∑ i, w i * chsh (fun x y a b => if f i x = a ∧ g i y = b then (1 : ℝ) else 0)|
      ≤ ∑ i, |w i * chsh (fun x y a b => if f i x = a ∧ g i y = b then (1 : ℝ) else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, w i * 2 := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, abs_of_nonneg (hw i)]
        exact mul_le_mul_of_nonneg_left (abs_chsh_deterministic _ _) (hw i)
    _ = 2 := by rw [← Finset.sum_mul, hw1, one_mul]

/-! ## Product states are unentangled -/

/-- A pure state whose amplitudes factor is unentangled. -/
theorem separable_of_product {m n : Type*} [Fintype m] [Fintype n] (ψ : m × n → ℂ)
    (a : m → ℂ) (b : n → ℂ) (h : ∀ i j, ψ (i, j) = a i * b j) :
    Locc.Separable (vecMulVec ψ (star ψ)) := by
  have e : vecMulVec ψ (star ψ) = vecMulVec a (star a) ⊗ₖ vecMulVec b (star b) := by
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [vecMulVec_apply, kroneckerMap_apply, Pi.star_apply, h, star_mul']
    ring
  rw [e]
  exact Locc.separable_product (posSemidef_vecMulVec_self_star a)
    (posSemidef_vecMulVec_self_star b)

/-! ## Weights of a pure state in product form -/

section Trace

variable {m n : ℕ}

/-- The weight of an operator in a pure state is a quadratic form. -/
theorem trace_ketbra_mul {ι : Type*} [Fintype ι] (ψ : ι → ℂ) (Z : Matrix ι ι ℂ) :
    (vecMulVec ψ (star ψ) * Z).trace = star ψ ⬝ᵥ (Z *ᵥ ψ) := by
  rw [vecMulVec_mul, trace_vecMulVec, dotProduct_mulVec, dotProduct_comm]

/-- A product operator acts on amplitudes written as a matrix by `A ↦ X A Yᵀ`. -/
theorem kron_mulVec (X : Matrix (Fin m) (Fin m) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ)
    (A : Matrix (Fin m) (Fin n) ℂ) :
    (X ⊗ₖ Y) *ᵥ (fun p => A p.1 p.2) = fun p => (X * A * Yᵀ) p.1 p.2 := by
  funext ⟨i, j⟩
  simp only [Matrix.mul_apply, Finset.sum_mul, mulVec, dotProduct, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- The inner product of amplitudes written as matrices is a trace. -/
theorem dot_vec (A N : Matrix (Fin m) (Fin n) ℂ) :
    star (fun p : Fin m × Fin n => A p.1 p.2) ⬝ᵥ (fun p => N p.1 p.2) = (Aᴴ * N).trace := by
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, trace, diag, mul_apply,
    conjTranspose_apply]
  exact Finset.sum_comm

/-- The weight of a product operator in a pure state: `tr(ψψ* (X ⊗ Y)) = tr(Aᴴ X A Yᵀ)`. -/
theorem trace_pure (A : Matrix (Fin m) (Fin n) ℂ) (X : Matrix (Fin m) (Fin m) ℂ)
    (Y : Matrix (Fin n) (Fin n) ℂ) :
    (vecMulVec (fun p : Fin m × Fin n => A p.1 p.2) (star fun p : Fin m × Fin n => A p.1 p.2) *
      (X ⊗ₖ Y)).trace =
      (Aᴴ * (X * A * Yᵀ)).trace := by
  rw [trace_ketbra_mul, kron_mulVec, dot_vec]

end Trace

/-! ## Schmidt coordinates from one diagonalization -/

section Schmidt

variable {m n : ℕ} (ψ : Fin m × Fin n → ℂ)

/-- The amplitudes as an `m × n` matrix. -/
def ampMatrix : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun i j => ψ (i, j)

theorem amp_herm : (ampMatrix ψ * (ampMatrix ψ)ᴴ).IsHermitian :=
  (posSemidef_self_mul_conjTranspose _).isHermitian

/-- A unitary matrix whose columns are eigenvectors of `M Mᴴ`: Alice's Schmidt vectors. -/
def frame : Matrix (Fin m) (Fin m) ℂ :=
  ((amp_herm ψ).eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)

/-- The eigenvalues of `M Mᴴ`: the squared Schmidt coefficients. -/
def schmidtWeight (k : Fin m) : ℝ := (amp_herm ψ).eigenvalues k

/-- Bob's unnormalized Schmidt vectors, the rows of `Uᴴ M`. -/
def bobRows : Matrix (Fin m) (Fin n) ℂ := (frame ψ)ᴴ * ampMatrix ψ

theorem frame_star_mul : (frame ψ)ᴴ * frame ψ = 1 :=
  Unitary.coe_star_mul_self (amp_herm ψ).eigenvectorUnitary

theorem frame_mul_star : frame ψ * (frame ψ)ᴴ = 1 :=
  Unitary.coe_mul_star_self (amp_herm ψ).eigenvectorUnitary

theorem frame_cancel {κ : Type*} (Z : Matrix (Fin m) κ ℂ) :
    (frame ψ)ᴴ * (frame ψ * Z) = Z := by
  rw [← Matrix.mul_assoc, frame_star_mul, Matrix.one_mul]

theorem schmidtWeight_nonneg (k : Fin m) : 0 ≤ schmidtWeight ψ k :=
  (posSemidef_self_mul_conjTranspose (ampMatrix ψ)).eigenvalues_nonneg k

theorem amp_eq : ampMatrix ψ = frame ψ * bobRows ψ := by
  rw [bobRows, ← Matrix.mul_assoc, frame_mul_star, Matrix.one_mul]

/-- Bob's vectors are orthogonal, with squared lengths the weights. -/
theorem bobRows_gram :
    bobRows ψ * (bobRows ψ)ᴴ = diagonal fun k => (schmidtWeight ψ k : ℂ) := by
  have e := (amp_herm ψ).conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] at e
  calc bobRows ψ * (bobRows ψ)ᴴ
      = star (frame ψ) * (ampMatrix ψ * (ampMatrix ψ)ᴴ) * frame ψ := by
        simp only [bobRows, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
          star_eq_conjTranspose]
    _ = _ := e

/-- The amplitudes are a sum of products of Alice's and Bob's Schmidt vectors. -/
theorem psi_eq_sum (i : Fin m) (j : Fin n) : ψ (i, j) = ∑ k, frame ψ i k * bobRows ψ k j := by
  have h := congrFun (congrFun (amp_eq ψ) i) j
  simpa [ampMatrix, mul_apply] using h

/-- A Bob vector with weight zero vanishes. -/
theorem bobRows_eq_zero {k : Fin m} (hk : schmidtWeight ψ k = 0) (j : Fin n) :
    bobRows ψ k j = 0 := by
  have e := congrFun (congrFun (bobRows_gram ψ) k) k
  simp only [diagonal_apply_eq, hk, Complex.ofReal_zero, mul_apply, conjTranspose_apply] at e
  have h2 : ∑ j, ((Complex.normSq (bobRows ψ k j) : ℝ) : ℂ) = 0 := by
    rw [← e]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj]
  have h3 : ∑ j, Complex.normSq (bobRows ψ k j) = 0 := by exact_mod_cast h2
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).mp h3 j
    (Finset.mem_univ _)
  exact Complex.normSq_eq_zero.mp h4

/-- **An entangled pure state has two positive Schmidt weights.** -/
theorem two_weights (hent : ¬ Locc.Separable (vecMulVec ψ (star ψ))) :
    ∃ k l, k ≠ l ∧ 0 < schmidtWeight ψ k ∧ 0 < schmidtWeight ψ l := by
  by_contra hcon
  push Not at hcon
  apply hent
  by_cases hpos : ∃ k, 0 < schmidtWeight ψ k
  · obtain ⟨k, hk⟩ := hpos
    refine separable_of_product ψ (fun i => frame ψ i k) (bobRows ψ k) fun i j => ?_
    rw [psi_eq_sum ψ i j, Finset.sum_eq_single k]
    · intro l _ hl
      rw [bobRows_eq_zero ψ (le_antisymm (hcon k l (Ne.symm hl) hk) (schmidtWeight_nonneg ψ l)),
        mul_zero]
    · simp
  · push Not at hpos
    have hz : ∀ k j, bobRows ψ k j = 0 := fun k j =>
      bobRows_eq_zero ψ (le_antisymm (hpos k) (schmidtWeight_nonneg ψ k)) j
    refine separable_of_product ψ 0 0 fun i j => ?_
    rw [psi_eq_sum ψ i j]
    simp [hz]

/-- Alice's operator `U X Uᴴ` and Bob's operator `Y` have joint weight `tr(X B Yᵀ Bᴴ)`. -/
theorem trace_frame (X : Matrix (Fin m) (Fin m) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ) :
    (vecMulVec ψ (star ψ) * ((frame ψ * X * (frame ψ)ᴴ) ⊗ₖ Y)).trace =
      (X * (bobRows ψ * Yᵀ * (bobRows ψ)ᴴ)).trace := by
  have h := trace_pure (ampMatrix ψ) (frame ψ * X * (frame ψ)ᴴ) Y
  have hψ : (fun p : Fin m × Fin n => ampMatrix ψ p.1 p.2) = ψ := rfl
  rw [hψ] at h
  rw [h, amp_eq ψ]
  calc ((frame ψ * bobRows ψ)ᴴ * (frame ψ * X * (frame ψ)ᴴ * (frame ψ * bobRows ψ) * Yᵀ)).trace
      = ((bobRows ψ)ᴴ * (X * (bobRows ψ * Yᵀ))).trace := by
        simp only [conjTranspose_mul, Matrix.mul_assoc, frame_cancel]
    _ = ((X * (bobRows ψ * Yᵀ)) * (bobRows ψ)ᴴ).trace := trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The same with Alice doing nothing. -/
theorem trace_one_kron (Y : Matrix (Fin n) (Fin n) ℂ) :
    (vecMulVec ψ (star ψ) * ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ Y)).trace =
      (bobRows ψ * Yᵀ * (bobRows ψ)ᴴ).trace := by
  have h := trace_frame ψ 1 Y
  rwa [Matrix.mul_one, frame_mul_star, Matrix.one_mul] at h

/-- Bob doing nothing is the diagonal of weights. -/
theorem bob_one :
    bobRows ψ * (1 : Matrix (Fin n) (Fin n) ℂ)ᵀ * (bobRows ψ)ᴴ =
      diagonal fun k => (schmidtWeight ψ k : ℂ) := by
  rw [transpose_one, Matrix.mul_one, bobRows_gram]

/-- A rank-one operator of Bob seen from Alice's Schmidt coordinates. -/
theorem bob_rank_one (v : Fin n → ℂ) :
    bobRows ψ * (vecMulVec v (star v))ᵀ * (bobRows ψ)ᴴ =
      vecMulVec (bobRows ψ *ᵥ star v) (star (bobRows ψ *ᵥ star v)) := by
  rw [transpose_vecMulVec, mul_vecMulVec, vecMulVec_mul, star_mulVec, star_star]

/-- Bob's vector with coefficients `c` on his Schmidt vectors. -/
def bobVec (c : Fin m → ℂ) : Fin n → ℂ := star ((bobRows ψ)ᴴ *ᵥ c)

theorem bobRows_mulVec (c : Fin m → ℂ) :
    bobRows ψ *ᵥ star (bobVec ψ c) = (diagonal fun k => (schmidtWeight ψ k : ℂ)) *ᵥ c := by
  rw [bobVec, star_star, mulVec_mulVec, bobRows_gram]

theorem bobVec_norm (c : Fin m → ℂ) :
    star (bobVec ψ c) ⬝ᵥ bobVec ψ c =
      star c ⬝ᵥ ((diagonal fun k => (schmidtWeight ψ k : ℂ)) *ᵥ c) := by
  have h1 : star c ᵥ* bobRows ψ = bobVec ψ c := by
    rw [bobVec, star_mulVec, conjTranspose_conjTranspose]
  have h2 : (bobRows ψ)ᴴ *ᵥ c = star (bobVec ψ c) := by rw [bobVec, star_star]
  rw [← bobRows_gram, ← mulVec_mulVec, dotProduct_mulVec, h1, h2, dotProduct_comm]

end Schmidt

/-! ## Projections -/

section Projections

/-- A multiple of `v v*` by the inverse squared length is a projection. -/
theorem rank_one_proj {ι : Type*} [Fintype ι] (v : ι → ℂ) (r : ℝ)
    (h : (r : ℂ) * (star v ⬝ᵥ v) = 1) : IsStarProjection ((r : ℂ) • vecMulVec v (star v)) := by
  rw [isStarProjection_iff']
  constructor
  · rw [smul_mul_smul_comm, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul, mul_assoc, h,
      mul_one]
  · rw [star_smul, star_eq_conjTranspose, conjTranspose_vecMulVec, star_star, Complex.star_def,
      Complex.conj_ofReal]

theorem proj_conj {ι : Type*} [Fintype ι] [DecidableEq ι] {U X : Matrix ι ι ℂ}
    (hU : Uᴴ * U = 1) (h : IsStarProjection X) : IsStarProjection (U * X * Uᴴ) := by
  rw [isStarProjection_iff'] at h ⊢
  obtain ⟨h1, h2⟩ := h
  constructor
  · calc U * X * Uᴴ * (U * X * Uᴴ) = U * (X * ((Uᴴ * U) * (X * Uᴴ))) := by
          simp only [Matrix.mul_assoc]
      _ = U * X * Uᴴ := by rw [hU, Matrix.one_mul, ← Matrix.mul_assoc X X, h1, Matrix.mul_assoc]
  · rw [star_eq_conjTranspose] at h2 ⊢
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, h2, Matrix.mul_assoc]

theorem proj_submatrix {ι κ : Type*} [Fintype ι] [Fintype κ] {R : Matrix κ κ ℂ}
    (h : IsStarProjection R) (e : ι ≃ κ) : IsStarProjection (R.submatrix e e) := by
  rw [isStarProjection_iff'] at h ⊢
  refine ⟨by rw [submatrix_mul_equiv, h.1], ?_⟩
  rw [star_eq_conjTranspose, conjTranspose_submatrix, ← star_eq_conjTranspose, h.2]

theorem posSemidef_of_proj {ι : Type*} [Fintype ι] {R : Matrix ι ι ℂ}
    (h : IsStarProjection R) : R.PosSemidef := by
  rw [isStarProjection_iff'] at h
  have e : R = Rᴴ * R := by rw [← star_eq_conjTranspose, h.2, h.1]
  rw [e]
  exact posSemidef_conjTranspose_mul_self R

/-- A two-outcome measurement from a projection `R`: outcome `0` is `1 - R` and outcome `1`
is `R`. -/
def meas {ι : Type} [Fintype ι] [DecidableEq ι] (R : Mat ι) : Fin 2 → Mat ι := ![1 - R, R]

theorem proj_meas {ι : Type} [Fintype ι] [DecidableEq ι] {R : Mat ι} (h : IsStarProjection R)
    (a : Fin 2) : IsStarProjection (meas R a) := by
  fin_cases a
  · simpa [meas] using h.one_sub
  · simpa [meas] using h

/-- The measurement moved to one copy is a measurement. -/
theorem povm_meas_submatrix {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {R : Mat κ} (h : IsStarProjection R) (e : ι ≃ κ) :
    povm (fun a => (meas R a).submatrix e e) := by
  refine ⟨fun a => posSemidef_of_proj (proj_submatrix (proj_meas h a) e), ?_⟩
  rw [Fin.sum_univ_two]
  simp only [meas, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hadd : (1 - R).submatrix e e + R.submatrix e e = ((1 - R) + R).submatrix e e := rfl
  rw [hadd, sub_add_cancel, submatrix_one_equiv]

end Projections

/-! ## Tables -/

section Tables

variable {m n : ℕ}

/-- The table of a state of the pair when Alice and Bob measure projections `P x` and `Q y`
with two outcomes each. -/
def table (ρ : Mat (Fin m × Fin n)) (P : Fin 2 → Mat (Fin m)) (Q : Fin 2 → Mat (Fin n)) :
    Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ :=
  fun x y a b => ((ρ * (meas (P x) a ⊗ₖ meas (Q y) b)).trace).re

theorem sub_kron {ι κ : Type*} (A B : Matrix ι ι ℂ) (C : Matrix κ κ ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [sub_mul]

theorem kron_sub {ι κ : Type*} (A : Matrix ι ι ℂ) (B C : Matrix κ κ ℂ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [mul_sub]

/-- The CHSH value of a table of two-outcome projective measurements. -/
theorem chsh_table (ρ : Mat (Fin m × Fin n)) (P : Fin 2 → Mat (Fin m))
    (Q : Fin 2 → Mat (Fin n)) :
    chsh (table ρ P Q) = 2 * (ρ.trace).re
      - 4 * ((ρ * (P 0 ⊗ₖ 1)).trace).re - 4 * ((ρ * (1 ⊗ₖ Q 0)).trace).re
      + 4 * (((ρ * (P 0 ⊗ₖ Q 0)).trace).re + ((ρ * (P 0 ⊗ₖ Q 1)).trace).re
        + ((ρ * (P 1 ⊗ₖ Q 0)).trace).re - ((ρ * (P 1 ⊗ₖ Q 1)).trace).re) := by
  simp only [chsh, corr, table, meas, Matrix.cons_val_zero, Matrix.cons_val_one, sub_kron,
    kron_sub, Matrix.mul_sub, trace_sub, Complex.sub_re, one_kronecker_one, Matrix.mul_one]
  ring

/-- One copy is a relabeling. -/
def oneCopy (m : ℕ) : (Fin 1 → Fin m) ≃ Fin m := Equiv.funUnique (Fin 1) (Fin m)

theorem copies_one (ρ : Mat (Fin m × Fin n)) :
    copies ρ 1 = ρ.submatrix ((oneCopy m).prodCongr (oneCopy n))
      ((oneCopy m).prodCongr (oneCopy n)) := by
  ext i j
  simp [copies, oneCopy]
  rfl

theorem trace_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix κ κ ℂ)
    (e : ι ≃ κ) : (A.submatrix e e).trace = A.trace := by
  simp only [trace, diag, submatrix_apply]
  exact e.sum_comp (fun k => A k k)

/-- The table of one copy is the table of the state. -/
theorem table_copies (ρ : Mat (Fin m × Fin n)) (P : Fin 2 → Mat (Fin m))
    (Q : Fin 2 → Mat (Fin n)) :
    (fun x y a b => ((copies ρ 1 * ((meas (P x) a).submatrix (oneCopy m) (oneCopy m) ⊗ₖ
      (meas (Q y) b).submatrix (oneCopy n) (oneCopy n))).trace).re) = table ρ P Q := by
  funext x y a b
  have hk : (meas (P x) a).submatrix (oneCopy m) (oneCopy m) ⊗ₖ
      (meas (Q y) b).submatrix (oneCopy n) (oneCopy n) =
      (meas (P x) a ⊗ₖ meas (Q y) b).submatrix ((oneCopy m).prodCongr (oneCopy n))
        ((oneCopy m).prodCongr (oneCopy n)) := rfl
  rw [copies_one, hk, submatrix_mul_equiv, trace_submatrix_equiv]
  rfl

end Tables

/-! ## Gisin's measurements -/

section Gisin

variable {m n : ℕ} (ψ : Fin m × Fin n → ℂ) (k₁ k₂ : Fin m)

/-- The sign of Bob's first coefficient: `-1` for setting `0` and `+1` for setting `1`. -/
def sgn (y : Fin 2) : ℝ := if y = 0 then -1 else 1

theorem sgn_zero : sgn 0 = -1 := if_pos rfl

theorem sgn_one : sgn 1 = 1 := if_neg (by decide)

theorem sgn_sq (y : Fin 2) : sgn y ^ 2 = 1 := by
  fin_cases y
  · rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl, sgn_zero]; norm_num
  · rw [show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl, sgn_one]; norm_num

/-- Alice's projections in her Schmidt coordinates: onto `e₂`, and onto `(e₁ - e₂)/√2`. -/
def aliceRaw : Fin 2 → Mat (Fin m) :=
  ![((1 : ℝ) : ℂ) • vecMulVec (Pi.single k₂ 1) (star (Pi.single k₂ 1)),
    ((1 / 2 : ℝ) : ℂ) • vecMulVec (Pi.single k₁ 1 - Pi.single k₂ 1)
      (star (Pi.single k₁ 1 - Pi.single k₂ 1))]

/-- Alice's projections. -/
def alice (x : Fin 2) : Mat (Fin m) := frame ψ * aliceRaw k₁ k₂ x * (frame ψ)ᴴ

/-- Bob's coefficients on his two Schmidt vectors: `(∓α, β)` with `α = λ₂` and
`β = λ₁ + λ₂`. -/
def coeff (y : Fin 2) : Fin m → ℂ :=
  Pi.single k₁ ((sgn y * schmidtWeight ψ k₂ : ℝ) : ℂ) +
    Pi.single k₂ ((schmidtWeight ψ k₁ + schmidtWeight ψ k₂ : ℝ) : ℂ)

/-- The coefficients multiplied by the weights. -/
def wvec (y : Fin 2) : Fin m → ℂ :=
  (diagonal fun k => (schmidtWeight ψ k : ℂ)) *ᵥ coeff ψ k₁ k₂ y

/-- The squared length of Bob's vectors, `α² λ₁ + β² λ₂`. -/
def bobNorm : ℝ :=
  schmidtWeight ψ k₂ ^ 2 * schmidtWeight ψ k₁ +
    (schmidtWeight ψ k₁ + schmidtWeight ψ k₂) ^ 2 * schmidtWeight ψ k₂

/-- Bob's projections. -/
def bob (y : Fin 2) : Mat (Fin n) :=
  (((bobNorm ψ k₁ k₂)⁻¹ : ℝ) : ℂ) •
    vecMulVec (bobVec ψ (coeff ψ k₁ k₂ y)) (star (bobVec ψ (coeff ψ k₁ k₂ y)))

variable {k₁ k₂}

theorem coeff_k₁ (hk : k₁ ≠ k₂) (y : Fin 2) :
    coeff ψ k₁ k₂ y k₁ = ((sgn y * schmidtWeight ψ k₂ : ℝ) : ℂ) := by
  simp [coeff, hk]

theorem coeff_k₂ (hk : k₁ ≠ k₂) (y : Fin 2) :
    coeff ψ k₁ k₂ y k₂ = ((schmidtWeight ψ k₁ + schmidtWeight ψ k₂ : ℝ) : ℂ) := by
  simp [coeff, Ne.symm hk]

theorem coeff_other {k : Fin m} (h₁ : k ≠ k₁) (h₂ : k ≠ k₂) (y : Fin 2) :
    coeff ψ k₁ k₂ y k = 0 := by
  simp [coeff, h₁, h₂]

theorem wvec_k₁ (hk : k₁ ≠ k₂) (y : Fin 2) :
    wvec ψ k₁ k₂ y k₁ = ((schmidtWeight ψ k₁ * (sgn y * schmidtWeight ψ k₂) : ℝ) : ℂ) := by
  rw [wvec, mulVec_diagonal, coeff_k₁ ψ hk]
  exact (Complex.ofReal_mul _ _).symm

theorem wvec_k₂ (hk : k₁ ≠ k₂) (y : Fin 2) :
    wvec ψ k₁ k₂ y k₂ =
      ((schmidtWeight ψ k₂ * (schmidtWeight ψ k₁ + schmidtWeight ψ k₂) : ℝ) : ℂ) := by
  rw [wvec, mulVec_diagonal, coeff_k₂ ψ hk]
  exact (Complex.ofReal_mul _ _).symm

theorem wvec_other {k : Fin m} (h₁ : k ≠ k₁) (h₂ : k ≠ k₂) (y : Fin 2) :
    wvec ψ k₁ k₂ y k = 0 := by
  rw [wvec, mulVec_diagonal, coeff_other ψ h₁ h₂, mul_zero]

theorem star_real (x : ℝ) : star (x : ℂ) = x := Complex.conj_ofReal x

/-- Bob's vectors have squared length `bobNorm`. -/
theorem quad_coeff (hk : k₁ ≠ k₂) (y : Fin 2) :
    star (coeff ψ k₁ k₂ y) ⬝ᵥ wvec ψ k₁ k₂ y = (bobNorm ψ k₁ k₂ : ℂ) := by
  rw [dotProduct, Fintype.sum_eq_add k₁ k₂ hk]
  · simp only [Pi.star_apply, coeff_k₁ ψ hk, coeff_k₂ ψ hk, wvec_k₁ ψ hk, wvec_k₂ ψ hk,
      star_real]
    have hs : ((sgn y : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast sgn_sq y
    rw [bobNorm]
    push_cast
    linear_combination ((schmidtWeight ψ k₂ : ℂ) ^ 2 * (schmidtWeight ψ k₁ : ℂ)) * hs
  · rintro k ⟨h₁, h₂⟩
    rw [wvec_other ψ h₁ h₂, mul_zero]

theorem bobNorm_pos (h₁ : 0 < schmidtWeight ψ k₁) (h₂ : 0 < schmidtWeight ψ k₂) :
    0 < bobNorm ψ k₁ k₂ := by
  rw [bobNorm]
  positivity

theorem star_single_dot (i : Fin m) (w : Fin m → ℂ) : star (Pi.single i (1 : ℂ)) ⬝ᵥ w = w i := by
  rw [← Pi.single_star, star_one, single_dotProduct, one_mul]

theorem single_dot_star (i : Fin m) (w : Fin m → ℂ) :
    Pi.single i (1 : ℂ) ⬝ᵥ star w = star (w i) := by
  rw [single_dotProduct, one_mul, Pi.star_apply]

theorem aliceRaw_proj (hk : k₁ ≠ k₂) (x : Fin 2) : IsStarProjection (aliceRaw k₁ k₂ x) := by
  fin_cases x
  · refine rank_one_proj (Pi.single k₂ 1) (1 : ℝ) ?_
    rw [star_single_dot, Pi.single_eq_same, Complex.ofReal_one, one_mul]
  · refine rank_one_proj (Pi.single k₁ 1 - Pi.single k₂ 1) (1 / 2 : ℝ) ?_
    rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, star_single_dot,
      star_single_dot, star_single_dot, star_single_dot]
    norm_num [Pi.single_apply, hk, Ne.symm hk]

theorem alice_proj (hk : k₁ ≠ k₂) (x : Fin 2) : IsStarProjection (alice ψ k₁ k₂ x) :=
  proj_conj (frame_star_mul ψ) (aliceRaw_proj hk x)

theorem bob_proj (hk : k₁ ≠ k₂) (hN : bobNorm ψ k₁ k₂ ≠ 0) (y : Fin 2) :
    IsStarProjection (bob ψ k₁ k₂ y) := by
  apply rank_one_proj
  rw [bobVec_norm, ← wvec, quad_coeff ψ hk, ← Complex.ofReal_mul, inv_mul_cancel₀ hN,
    Complex.ofReal_one]

/-- Bob's projections seen from Alice's Schmidt coordinates. -/
theorem bob_side (y : Fin 2) :
    bobRows ψ * (bob ψ k₁ k₂ y)ᵀ * (bobRows ψ)ᴴ =
      (((bobNorm ψ k₁ k₂)⁻¹ : ℝ) : ℂ) • vecMulVec (wvec ψ k₁ k₂ y) (star (wvec ψ k₁ k₂ y)) := by
  rw [bob, transpose_smul, Matrix.mul_smul, Matrix.smul_mul, bob_rank_one, bobRows_mulVec]
  rfl

theorem trace_rank_one_mul {ι : Type*} [Fintype ι] (s r : ℂ) (d w : ι → ℂ) :
    ((s • vecMulVec d (star d)) * (r • vecMulVec w (star w))).trace =
      s * r * ((star d ⬝ᵥ w) * (d ⬝ᵥ star w)) := by
  rw [smul_mul_smul_comm, vecMulVec_mul_vecMulVec, vecMulVec_smul, trace_smul, trace_smul,
    trace_vecMulVec, smul_eq_mul, smul_eq_mul]

/-- Alice's first measurement alone: weight `λ₂`. -/
theorem val_alice :
    (vecMulVec ψ (star ψ) * (alice ψ k₁ k₂ 0 ⊗ₖ 1)).trace = (schmidtWeight ψ k₂ : ℂ) := by
  rw [alice, trace_frame, bob_one]
  simp only [aliceRaw, Matrix.cons_val_zero, Complex.ofReal_one, one_smul, vecMulVec_mul,
    trace_vecMulVec, single_dotProduct, one_mul, vecMul_diagonal, Pi.star_apply,
    Pi.single_eq_same, star_one]

/-- Bob's first measurement alone. -/
theorem val_bob (hk : k₁ ≠ k₂) :
    (vecMulVec ψ (star ψ) * (1 ⊗ₖ bob ψ k₁ k₂ 0)).trace =
      (((bobNorm ψ k₁ k₂)⁻¹ * ((schmidtWeight ψ k₁ * (sgn 0 * schmidtWeight ψ k₂)) ^ 2 +
        (schmidtWeight ψ k₂ * (schmidtWeight ψ k₁ + schmidtWeight ψ k₂)) ^ 2) : ℝ) : ℂ) := by
  rw [trace_one_kron, bob_side, trace_smul, trace_vecMulVec, dotProduct,
    Fintype.sum_eq_add k₁ k₂ hk]
  · simp only [Pi.star_apply, wvec_k₁ ψ hk, wvec_k₂ ψ hk, star_real, smul_eq_mul]
    push_cast
    ring
  · rintro k ⟨h₁, h₂⟩
    rw [wvec_other ψ h₁ h₂, zero_mul]

/-- Alice's first measurement with either of Bob's. -/
theorem val_alice0_bob (hk : k₁ ≠ k₂) (y : Fin 2) :
    (vecMulVec ψ (star ψ) * (alice ψ k₁ k₂ 0 ⊗ₖ bob ψ k₁ k₂ y)).trace =
      (((bobNorm ψ k₁ k₂)⁻¹ *
        (schmidtWeight ψ k₂ * (schmidtWeight ψ k₁ + schmidtWeight ψ k₂)) ^ 2 : ℝ) : ℂ) := by
  rw [alice, trace_frame, bob_side]
  simp only [aliceRaw, Matrix.cons_val_zero]
  rw [trace_rank_one_mul, star_single_dot, single_dot_star, wvec_k₂ ψ hk, star_real]
  push_cast
  ring

/-- Alice's second measurement with Bob's setting `y`. -/
theorem val_alice1_bob (hk : k₁ ≠ k₂) (y : Fin 2) :
    (vecMulVec ψ (star ψ) * (alice ψ k₁ k₂ 1 ⊗ₖ bob ψ k₁ k₂ y)).trace =
      ((1 / 2 * (bobNorm ψ k₁ k₂)⁻¹ * (schmidtWeight ψ k₁ * (sgn y * schmidtWeight ψ k₂) -
        schmidtWeight ψ k₂ * (schmidtWeight ψ k₁ + schmidtWeight ψ k₂)) ^ 2 : ℝ) : ℂ) := by
  rw [alice, trace_frame, bob_side]
  simp only [aliceRaw, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [trace_rank_one_mul, star_sub, sub_dotProduct, sub_dotProduct, star_single_dot,
    star_single_dot, single_dot_star, single_dot_star, wvec_k₁ ψ hk, wvec_k₂ ψ hk,
    star_real, star_real]
  push_cast
  ring

/-- **The CHSH value of Gisin's measurements** is `2 + 4 λ₁ λ₂² (λ₁ + λ₂) / N`. -/
theorem chsh_gisin (hψ : (vecMulVec ψ (star ψ)).trace = 1) (hk : k₁ ≠ k₂)
    (hN : bobNorm ψ k₁ k₂ ≠ 0) :
    chsh (table (vecMulVec ψ (star ψ)) (alice ψ k₁ k₂) (bob ψ k₁ k₂)) =
      2 + 4 * schmidtWeight ψ k₁ * schmidtWeight ψ k₂ ^ 2 *
        (schmidtWeight ψ k₁ + schmidtWeight ψ k₂) / bobNorm ψ k₁ k₂ := by
  rw [chsh_table, hψ, val_alice ψ, val_bob ψ hk, val_alice0_bob ψ hk,
    val_alice0_bob ψ hk, val_alice1_bob ψ hk, val_alice1_bob ψ hk]
  simp only [Complex.one_re, Complex.ofReal_re, sgn_zero, sgn_one]
  have hrN : (bobNorm ψ k₁ k₂)⁻¹ * bobNorm ψ k₁ k₂ = 1 := inv_mul_cancel₀ hN
  rw [div_eq_mul_inv]
  simp only [bobNorm] at hrN ⊢
  linear_combination (4 * schmidtWeight ψ k₂) * hrN

end Gisin

/-! ## Gisin's theorem in the format of the open problem -/

/-- **Gisin's theorem** (Gisin 1991; Gisin and Peres 1992; Popescu and Rohrlich 1992). Let `ψ`
be a unit vector of a pair whose density matrix `ψ ψ*` is entangled (not `Locc.Separable`). Then
one copy suffices: Alice and Bob each have two settings with two-outcome projective measurements,
and the table of `copies (ψ ψ*) 1` is not local. -/
theorem gisin {m n : ℕ} (ψ : Fin m × Fin n → ℂ) (hψ : (vecMulVec ψ (star ψ)).trace = 1)
    (hent : ¬ Locc.Separable (vecMulVec ψ (star ψ))) :
    ∃ E : Fin 2 → Fin 2 → Mat (Fin 1 → Fin m), ∃ F : Fin 2 → Fin 2 → Mat (Fin 1 → Fin n),
      (∀ x, povm (E x)) ∧ (∀ y, povm (F y)) ∧
      (∀ x a, IsStarProjection (E x a)) ∧ (∀ y b, IsStarProjection (F y b)) ∧
      ¬localTable (fun x y a b =>
        ((copies (vecMulVec ψ (star ψ)) 1 * (E x a ⊗ₖ F y b)).trace).re) := by
  obtain ⟨k₁, k₂, hk, h₁, h₂⟩ := two_weights ψ hent
  have hN := bobNorm_pos ψ h₁ h₂
  have key : ¬localTable (table (vecMulVec ψ (star ψ)) (alice ψ k₁ k₂) (bob ψ k₁ k₂)) := by
    intro hloc
    have h := abs_chsh_le_of_localTable hloc
    rw [chsh_gisin ψ hψ hk hN.ne'] at h
    have hpos : 0 < 4 * schmidtWeight ψ k₁ * schmidtWeight ψ k₂ ^ 2 *
        (schmidtWeight ψ k₁ + schmidtWeight ψ k₂) / bobNorm ψ k₁ k₂ := by positivity
    have := le_abs_self (2 + 4 * schmidtWeight ψ k₁ * schmidtWeight ψ k₂ ^ 2 *
        (schmidtWeight ψ k₁ + schmidtWeight ψ k₂) / bobNorm ψ k₁ k₂)
    linarith
  refine ⟨fun x a => (meas (alice ψ k₁ k₂ x) a).submatrix (oneCopy m) (oneCopy m),
    fun y b => (meas (bob ψ k₁ k₂ y) b).submatrix (oneCopy n) (oneCopy n),
    fun x => povm_meas_submatrix (alice_proj ψ hk x) _,
    fun y => povm_meas_submatrix (bob_proj ψ hk hN.ne' y) _,
    fun x a => proj_submatrix (proj_meas (alice_proj ψ hk x) a) _,
    fun y b => proj_submatrix (proj_meas (bob_proj ψ hk hN.ne' y) b) _, ?_⟩
  convert key using 2
  exact table_copies _ _ _

/-- The trace of `ψ ψ*` is the squared length of `ψ`. -/
theorem trace_ketbra {ι : Type*} [Fintype ι] (ψ : ι → ℂ) :
    (vecMulVec ψ (star ψ)).trace = ((∑ i, ‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
  rw [trace_vecMulVec, dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Gisin's theorem for a unit vector. -/
theorem gisin_unit {m n : ℕ} (ψ : Fin m × Fin n → ℂ) (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1)
    (hent : ¬ Locc.Separable (vecMulVec ψ (star ψ))) :
    ∃ E : Fin 2 → Fin 2 → Mat (Fin 1 → Fin m), ∃ F : Fin 2 → Fin 2 → Mat (Fin 1 → Fin n),
      (∀ x, povm (E x)) ∧ (∀ y, povm (F y)) ∧
      (∀ x a, IsStarProjection (E x a)) ∧ (∀ y b, IsStarProjection (F y b)) ∧
      ¬localTable (fun x y a b =>
        ((copies (vecMulVec ψ (star ψ)) 1 * (E x a ⊗ₖ F y b)).trace).re) :=
  gisin ψ (by rw [trace_ketbra, hψ, Complex.ofReal_one]) hent

/-- **U9 for pure states.** The conclusion of `UnsolvedTargets.manyCopyNonlocality` holds, with
one copy and two settings and two outcomes on each side, for every density matrix of rank one
that is not separable. -/
theorem manyCopyNonlocality_pure : ∀ m n : ℕ, ∀ ρ : Mat (Fin m × Fin n), density ρ →
    ¬Locc.Separable ρ → (∃ ψ : Fin m × Fin n → ℂ, ρ = vecMulVec ψ (star ψ)) →
    ∃ k X Y A B : ℕ, 0 < k ∧ 0 < X ∧ 0 < Y ∧
      ∃ E : Fin X → Fin A → Mat (Fin k → Fin m),
      ∃ F : Fin Y → Fin B → Mat (Fin k → Fin n),
        (∀ x, povm (E x)) ∧ (∀ y, povm (F y)) ∧
        ¬localTable (fun x y a b => ((copies ρ k * (E x a ⊗ₖ F y b)).trace).re) := by
  rintro m n ρ hρ hent ⟨ψ, rfl⟩
  obtain ⟨E, F, hE, hF, -, -, hloc⟩ := gisin ψ hρ.2 hent
  exact ⟨1, 2, 2, 2, 2, one_pos, two_pos, two_pos, E, F, hE, hF, hloc⟩

/-- **U9 reduces to mixed states.** If the conclusion of `UnsolvedTargets.manyCopyNonlocality`
holds for every entangled density matrix that is not of rank one, it holds for all. -/
theorem manyCopyNonlocality_of_mixed
    (h : ∀ m n : ℕ, ∀ ρ : Mat (Fin m × Fin n), density ρ → ¬Locc.Separable ρ →
      (¬∃ ψ : Fin m × Fin n → ℂ, ρ = vecMulVec ψ (star ψ)) →
      ∃ k X Y A B : ℕ, 0 < k ∧ 0 < X ∧ 0 < Y ∧
        ∃ E : Fin X → Fin A → Mat (Fin k → Fin m),
        ∃ F : Fin Y → Fin B → Mat (Fin k → Fin n),
          (∀ x, povm (E x)) ∧ (∀ y, povm (F y)) ∧
          ¬localTable (fun x y a b => ((copies ρ k * (E x a ⊗ₖ F y b)).trace).re)) :
    manyCopyNonlocality := by
  intro m n ρ hρ hent
  by_cases hp : ∃ ψ : Fin m × Fin n → ℂ, ρ = vecMulVec ψ (star ψ)
  · exact manyCopyNonlocality_pure m n ρ hρ hent hp
  · exact h m n ρ hρ hent hp

end

end Theory.GisinTheorem
