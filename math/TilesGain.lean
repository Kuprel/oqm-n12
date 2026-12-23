import math.TilesSystem
import math.GramContraction
import math.BellCompression

/-!
# Gain below the threshold

The filter `H = HR + i HI` is Hermitian with `H² = PR + i PI`, so for real vectors
`|⟨H a, H a'⟩|² = B(ν a, ν a')` and `‖H a‖² = ℓ(ν a)`. With the Gram identities, the lemma
`exists_contractive_of_gram` gives a contraction `T` whose pairing with the realigned filtered
state equals its trace at the threshold `e* = x 0`; at `e = 1` (white noise) the pairing is
below the trace because `‖P‖_F < tr P`. Both are affine in `e`, so the pairing exceeds the trace
for every `e < e*`.
-/

namespace Theory.Tiles
open Theory.BellSigns

/-- The filter `H = HR + i HI`. -/
noncomputable def Hm (x : Fin 29 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(x 1 : ℂ), x 2 + x 3 * Complex.I, x 4 + x 5 * Complex.I;
     x 2 - x 3 * Complex.I, 1, x 2 + x 3 * Complex.I;
     x 4 - x 5 * Complex.I, x 2 - x 3 * Complex.I, (x 1 : ℂ)]

section Abstract
open Finset Matrix
open scoped Kronecker
set_option linter.unusedSectionVars false

variable {ι K L I J : Type} [Fintype ι] [Fintype K] [Fintype L]

theorem mul_star_eq_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem star_ofReal_C (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r

theorem mass_eq_sum (v : K → ℂ) : (mass v : ℂ) = ∑ i, star (v i) * v i := by
  rw [mass]
  push_cast
  simp only [Complex.star_def, Complex.conj_mul']

/-- A filter on one copy, read through `Fin 1 → K`. -/
def lift1 (A : Matrix I K ℂ) : Matrix I (Fin 1 → K) ℂ := Matrix.of fun i f => A i (f 0)

theorem compress_pile_one [Fintype I] [Fintype J] (R : Matrix (K × L) (K × L) ℂ)
    (A : Matrix I K ℂ) (B : Matrix J L ℂ) :
    compress (pile 1 R) (lift1 A) (lift1 B) = compress R A B := by
  ext x y
  simp only [compress, Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply]
  let f : (Fin 1 → K) × (Fin 1 → L) ≃ K × L :=
    (Equiv.funUnique _ _).prodCongr (Equiv.funUnique _ _)
  refine Fintype.sum_equiv f _ _ fun u => ?_
  congr 1
  refine Fintype.sum_equiv f _ _ fun v => ?_
  simp only [f, lift1, pile_apply, Matrix.of_apply, Fin.prod_univ_one]
  rfl

/-- `∑_k (x_k ⊗ y_k)(x_k ⊗ y_k)ᴴ`. -/
noncomputable def prodSum (x : ι → K → ℂ) (y : ι → L → ℂ) : Matrix (K × L) (K × L) ℂ :=
  ∑ k, vecMulVec (fun p : K × L => x k p.1 * y k p.2) (star fun p : K × L => x k p.1 * y k p.2)

theorem prodSum_apply (x : ι → K → ℂ) (y : ι → L → ℂ) (p q : K × L) :
    prodSum x y p q = ∑ k, x k p.1 * y k p.2 * star (x k q.1 * y k q.2) := by
  simp only [prodSum, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply]

theorem kron_mulVec [Fintype I] [Fintype J] (A : Matrix I K ℂ) (B : Matrix J L ℂ)
    (a : K → ℂ) (b : L → ℂ) :
    (A ⊗ₖ B) *ᵥ (fun p : K × L => a p.1 * b p.2) = fun p => (A *ᵥ a) p.1 * (B *ᵥ b) p.2 := by
  funext p
  simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem compress_prodSum [Fintype I] [Fintype J] (x : ι → K → ℂ) (y : ι → L → ℂ)
    (A : Matrix I K ℂ) (B : Matrix J L ℂ) :
    compress (prodSum x y) A B = prodSum (fun k => A *ᵥ x k) (fun k => B *ᵥ y k) := by
  unfold compress prodSum
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec, kron_mulVec]

theorem trace_prodSum (x : ι → K → ℂ) (y : ι → L → ℂ) :
    (prodSum x y).trace = ((∑ k, mass (x k) * mass (y k) : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, prodSum_apply]
  rw [Finset.sum_comm, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type, Complex.ofReal_mul, mass_eq_sum, mass_eq_sum, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [star_mul']; ring

/-- The rank-one matrix `w w*` as a vector indexed by pairs. -/
def dyad (w : K → ℂ) (p : K × K) : ℂ := w p.1 * star (w p.2)

theorem sum_dyad (w w' : K → ℂ) :
    ∑ p, star (dyad w p) * dyad w' p = ((‖∑ i, star (w i) * w' i‖ ^ 2 : ℝ) : ℂ) := by
  rw [← mul_star_eq_sq, star_sum, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [dyad, star_mul', star_star]
  ring

/-- Two families of product vectors whose Gram matrices agree after rescaling: some
contraction pairs with the realigned sum of their projectors to give its trace. -/
theorem gram_pairing [DecidableEq K] (x y : ι → K → ℂ) (hx : ∀ k, mass (x k) ≠ 0)
    (hg : ∀ j k, mass (y j) * mass (y k) * ‖∑ i, star (x j i) * x k i‖ ^ 2 =
      mass (x j) * mass (x k) * ‖∑ i, star (y j i) * y k i‖ ^ 2) :
    ∃ T : K × K → K × K → ℂ, Contractive T ∧
      pairing T (align (prodSum x y)) = ((∑ k, mass (x k) * mass (y k) : ℝ) : ℂ) := by
  have hu : ∀ j k, ∑ p, star (((mass (y j) / mass (x j) : ℝ) : ℂ) * star (dyad (x j) p)) *
      (((mass (y k) / mass (x k) : ℝ) : ℂ) * star (dyad (x k) p)) =
      ∑ p, star (dyad (y j) p) * dyad (y k) p := by
    intro j k
    have e1 : ∑ p, star (((mass (y j) / mass (x j) : ℝ) : ℂ) * star (dyad (x j) p)) *
        (((mass (y k) / mass (x k) : ℝ) : ℂ) * star (dyad (x k) p)) =
        (((mass (y j) / mass (x j)) * (mass (y k) / mass (x k)) : ℝ) : ℂ) *
          star (∑ p, star (dyad (x j) p) * dyad (x k) p) := by
      rw [star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [star_mul', star_star, star_ofReal_C]
      push_cast
      ring
    rw [e1, sum_dyad, sum_dyad, star_ofReal_C, ← Complex.ofReal_mul]
    congr 1
    have hj := hx j
    have hk := hx k
    field_simp
    linear_combination hg j k
  obtain ⟨T, hT, hTu⟩ := exists_contractive_of_gram
    (fun k p => ((mass (y k) / mass (x k) : ℝ) : ℂ) * star (dyad (x k) p))
    (fun k => dyad (y k)) hu
  have hTu' : ∀ k i, ∑ l, T i l * dyad (y k) l =
      ((mass (y k) / mass (x k) : ℝ) : ℂ) * star (dyad (x k) i) := hTu
  have hal : ∀ i j, align (prodSum x y) i j = ∑ k, dyad (x k) i * dyad (y k) j := by
    intro i j
    simp only [align, prodSum_apply, dyad, star_mul']
    exact Finset.sum_congr rfl fun k _ => by ring
  have e1 : pairing T (align (prodSum x y)) =
      ∑ k, ∑ i, dyad (x k) i * ∑ l, T i l * dyad (y k) l := by
    simp only [pairing, hal, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hk : ∀ k, ∑ i, dyad (x k) i * (((mass (y k) / mass (x k) : ℝ) : ℂ) * star (dyad (x k) i)) =
      ((mass (x k) * mass (y k) : ℝ) : ℂ) := by
    intro k
    have h1 : ∑ i, dyad (x k) i * (((mass (y k) / mass (x k) : ℝ) : ℂ) * star (dyad (x k) i)) =
        ((mass (y k) / mass (x k) : ℝ) : ℂ) * star (∑ i, star (dyad (x k) i) * dyad (x k) i) := by
      rw [star_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [star_mul', star_star]; ring
    rw [h1, sum_dyad, ← mass_eq_sum, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mass_nonneg _), star_ofReal_C, ← Complex.ofReal_mul]
    congr 1
    have := hx k
    field_simp
  refine ⟨T, hT, ?_⟩
  rw [e1]
  simp only [hTu']
  rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun k _ => hk k

theorem pairing_align_lin [Fintype I] [Fintype J] (T : I × I → J × J → ℂ)
    (R S : Matrix (I × J) (I × J) ℂ) (a b : ℂ) :
    pairing T (align (a • R + b • S)) = a * pairing T (align R) + b * pairing T (align S) := by
  simp only [pairing, align, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem compress_lin (R S : Matrix (K × L) (K × L) ℂ) (A : Matrix I K ℂ) (B : Matrix J L ℂ)
    (a b : ℂ) : compress (a • R + b • S) A B = a • compress R A B + b • compress S A B := by
  simp only [compress, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem compress_one [DecidableEq K] [DecidableEq L] (A : Matrix I K ℂ) (B : Matrix J L ℂ) :
    compress 1 A B = (A * Aᴴ) ⊗ₖ (B * Bᴴ) := by
  rw [compress, Matrix.mul_one, conjTranspose_kronecker, ← mul_kronecker_mul]

theorem pairing_kron_le [Fintype I] {T : I × I → I × I → ℂ} (hT : Contractive T)
    (P : Matrix I I ℂ) : ‖pairing T (align (P ⊗ₖ P))‖ ≤ mass (fun i : I × I => P i.1 i.2) := by
  have h := hT.bilinear (fun i : I × I => P i.1 i.2) (fun i : I × I => P i.1 i.2)
  rw [← sq, size_sq] at h
  exact h

end Abstract

section Concrete
open Finset Matrix
open scoped Kronecker

/-- A real vector in `ℂ³`. -/
noncomputable def ofR (a : Fin 3 → ℝ) : Fin 3 → ℂ := fun i => (a i : ℂ)

/-- `aᵀ PR b` and `aᵀ PI b` for `(p0, p1, p2, p3, q1, q2) = c`. -/
def qR (c : Fin 6 → ℝ) (a b : Fin 3 → ℝ) : ℝ :=
  a 0 * (c 0 * b 0 + c 1 * b 1 + c 2 * b 2) + a 1 * (c 1 * b 0 + c 3 * b 1 + c 1 * b 2) +
    a 2 * (c 2 * b 0 + c 1 * b 1 + c 0 * b 2)
def qI (c : Fin 6 → ℝ) (a b : Fin 3 → ℝ) : ℝ :=
  a 0 * (c 4 * b 1 + c 5 * b 2) + a 1 * (-(c 4 * b 0) + c 4 * b 2) +
    a 2 * (-(c 5 * b 0) - c 4 * b 1)

/-- `P = PR + i PI`. -/
noncomputable def Pmat (c : Fin 6 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![⟨c 0, 0⟩, ⟨c 1, c 4⟩, ⟨c 2, c 5⟩; ⟨c 1, -c 4⟩, ⟨c 3, 0⟩, ⟨c 1, c 4⟩;
     ⟨c 2, -c 5⟩, ⟨c 1, -c 4⟩, ⟨c 0, 0⟩]

theorem Hm_inner (x : Fin 29 → ℝ) (a b : Fin 3 → ℝ) :
    ∑ i, star ((Hm x *ᵥ ofR a) i) * (Hm x *ᵥ ofR b) i = ⟨qR (pq x) a b, qI (pq x) a b⟩ := by
  apply Complex.ext <;>
    simp [Hm, ofR, qR, qI, pq, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem Bf_nu (x : Fin 29 → ℝ) (a b : Fin 3 → ℝ) :
    Bf x (nu a) (nu b) = qR (pq x) a b ^ 2 + qI (pq x) a b ^ 2 := by
  have hG : (frame x).G = grows (pq x) := rfl
  simp only [Bf, hG]
  generalize pq x = c
  simp [dot6, gmul, grows, nu, qR, qI]
  ring

theorem lf_nu (x : Fin 29 → ℝ) (a : Fin 3 → ℝ) : lf x (nu a) = qR (pq x) a a := by
  have hl : (frame x).l = ell (pq x) := rfl
  simp only [lf, hl]
  generalize pq x = c
  simp [dot6, ell, nu, qR]
  ring

theorem mass_Hm (x : Fin 29 → ℝ) (a : Fin 3 → ℝ) : mass (Hm x *ᵥ ofR a) = lf x (nu a) := by
  have h := congrArg Complex.re ((mass_eq_sum _).trans (Hm_inner x a a))
  rw [Complex.ofReal_re] at h
  rw [lf_nu]
  exact h

theorem inner_Hm_sq (x : Fin 29 → ℝ) (a b : Fin 3 → ℝ) :
    ‖∑ i, star ((Hm x *ᵥ ofR a) i) * (Hm x *ᵥ ofR b) i‖ ^ 2 = Bf x (nu a) (nu b) := by
  rw [Hm_inner, Complex.sq_norm, Complex.normSq_mk, Bf_nu]
  ring

theorem Hm_conj (x : Fin 29 → ℝ) : (Hm x)ᴴ = Hm x := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [Hm]

theorem Hm_sq (x : Fin 29 → ℝ) : Hm x * Hm x = Pmat (pq x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Hm, Pmat, pq, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem trace_Pmat (c : Fin 6 → ℝ) : (Pmat c).trace = ((2 * c 0 + c 3 : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [Matrix.trace, Fin.sum_univ_three, Pmat]
  ring

theorem mass_Pmat (c : Fin 6 → ℝ) : mass (fun i : Fin 3 × Fin 3 => Pmat c i.1 i.2) =
    2 * c 0 ^ 2 + c 3 ^ 2 + 2 * c 2 ^ 2 + 4 * c 1 ^ 2 + 4 * c 4 ^ 2 + 2 * c 5 ^ 2 := by
  simp only [mass, Fintype.sum_prod_type, Fin.sum_univ_three, Complex.sq_norm]
  simp [Pmat, Complex.normSq_mk]
  ring

theorem fidx_inj {p q : Fin 3 × Fin 3} (h : fidx p = fidx q) : p = q := by
  have h1 := p.1.isLt
  have h2 := p.2.isLt
  have h3 := q.1.isLt
  have h4 := q.2.isLt
  simp only [fidx, Fin.mk.injEq] at h
  ext <;> omega

theorem sum_fin12 {M : Type} [AddCommMonoid M] (f : Fin 12 → M) :
    ∑ k, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]
  rfl

theorem dsum_fidx (x : Fin 29 → ℝ) (p q : Fin 3 × Fin 3) :
    dsum x (fidx p) (fidx q) =
      ∑ k : Fin 12, (fac x k).1 p.1 * (fac x k).2 p.2 * ((fac x k).1 q.1 * (fac x k).2 q.2) := by
  have h1 : ∀ (r : Fin 3 × Fin 3) (h : (fidx r).val / 3 < 3), (⟨(fidx r).val / 3, h⟩ : Fin 3) = r.1 :=
    fun r h => Fin.ext (by simp only [fidx]; omega)
  have h2 : ∀ (r : Fin 3 × Fin 3) (h : (fidx r).val % 3 < 3), (⟨(fidx r).val % 3, h⟩ : Fin 3) = r.2 :=
    fun r h => Fin.ext (by simp only [fidx]; omega)
  rw [sum_fin12]
  simp only [dsum, h1, h2, ar_add_real, ar_mul_real]

theorem rhoMat_thr (x : Fin 29 → ℝ) (hdec : ∀ i j : Fin 9, rhoE (x 0) i j = dsum x i j) :
    rhoMat (x 0) = prodSum (fun k => ofR (fac x k).1) (fun k => ofR (fac x k).2) := by
  ext p q
  rw [prodSum_apply]
  simp only [rhoMat, Matrix.of_apply, hdec, dsum_fidx, ofR]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal]

theorem rhoE_lin (e e0 : ℝ) (h0 : e0 < 1) (i j : Fin 9) :
    rhoE e i j = (1 - e) / (1 - e0) * rhoE e0 i j +
      (e - e0) / (9 * (1 - e0)) * (if i = j then 1 else 0) := by
  have h : (1 - e0) ≠ 0 := (sub_pos.2 h0).ne'
  simp only [rhoE, ar_add_real, ar_sub_real, ar_mul_real, k1_real, k0_real, ar_ofQ_real]
  push_cast
  split_ifs <;> field_simp <;> ring

theorem rhoMat_lin (e e0 α β : ℝ) (h0 : e0 < 1) (hα : α = (1 - e) / (1 - e0))
    (hβ : β = (e - e0) / (9 * (1 - e0))) :
    rhoMat e = (α : ℂ) • rhoMat e0 + (β : ℂ) • (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) := by
  ext p q
  simp only [rhoMat, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply,
    smul_eq_mul]
  rw [rhoE_lin e e0 h0, ← hα, ← hβ]
  by_cases h : p = q
  · subst h
    simp
  · have h' : fidx p ≠ fidx q := fun h'' => h (fidx_inj h'')
    simp [h, h']

end Concrete

open scoped Matrix Kronecker in
theorem tiles_gain (x : Fin 29 → ℝ)
    (hdec : ∀ i j : Fin 9, rhoE (x 0) i j = dsum x i j)
    (hgram : ∀ j k : Fin 12,
      Bf x (nu (fac x j).1) (nu (fac x k).1) * (lf x (nu (fac x j).2) * lf x (nu (fac x k).2)) =
        Bf x (nu (fac x j).2) (nu (fac x k).2) * (lf x (nu (fac x j).1) * lf x (nu (fac x k).1)))
    (hla : ∀ k : Fin 12, lf x (nu (fac x k).1) ≠ 0)
    (hfrob : frobP x < trPf x ^ 2)
    (htT : trPf x ^ 2 * x 0 / 9 < ∑ k : Fin 12, lf x (nu (fac x k).1) * lf x (nu (fac x k).2))
    (he1 : x 0 < 1) {e : ℝ} (he : 0 ≤ e) (hlt : e < x 0) :
    Gain (rhoMat e) := by
  -- the contraction from the Gram identities
  have hx0 : ∀ k, mass (Hm x *ᵥ ofR (fac x k).1) ≠ 0 := fun k => by rw [mass_Hm]; exact hla k
  have hg : ∀ j k, mass (Hm x *ᵥ ofR (fac x j).2) * mass (Hm x *ᵥ ofR (fac x k).2) *
        ‖∑ i, star ((Hm x *ᵥ ofR (fac x j).1) i) * (Hm x *ᵥ ofR (fac x k).1) i‖ ^ 2 =
      mass (Hm x *ᵥ ofR (fac x j).1) * mass (Hm x *ᵥ ofR (fac x k).1) *
        ‖∑ i, star ((Hm x *ᵥ ofR (fac x j).2) i) * (Hm x *ᵥ ofR (fac x k).2) i‖ ^ 2 := by
    intro j k
    simp only [mass_Hm, inner_Hm_sq]
    linear_combination hgram j k
  obtain ⟨T, hT, hpair⟩ := gram_pairing (fun k => Hm x *ᵥ ofR (fac x k).1)
    (fun k => Hm x *ᵥ ofR (fac x k).2) hx0 hg
  simp only [mass_Hm] at hpair
  obtain ⟨tS, htS⟩ : ∃ t : ℝ, t = ∑ k : Fin 12, lf x (nu (fac x k).1) * lf x (nu (fac x k).2) :=
    ⟨_, rfl⟩
  rw [← htS] at hpair htT
  -- white noise
  have hz : ‖pairing T (align (Pmat (pq x) ⊗ₖ Pmat (pq x)))‖ ≤ frobP x :=
    (pairing_kron_le hT (Pmat (pq x))).trans_eq (mass_Pmat (pq x))
  -- the noisy state as an affine combination
  obtain ⟨α, hα⟩ : ∃ a : ℝ, a = (1 - e) / (1 - x 0) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ b : ℝ, b = (e - x 0) / (9 * (1 - x 0)) := ⟨_, rfl⟩
  have hne : (1 - x 0) ≠ 0 := (sub_pos.2 he1).ne'
  have hαp : 0 < α := by rw [hα]; exact div_pos (by linarith) (by linarith)
  have hβn : β < 0 := by rw [hβ]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hσ : compress (pile 1 (rhoMat e)) (lift1 (Hm x)) (lift1 (Hm x)) =
      (α : ℂ) • prodSum (fun k => Hm x *ᵥ ofR (fac x k).1) (fun k => Hm x *ᵥ ofR (fac x k).2) +
        (β : ℂ) • (Pmat (pq x) ⊗ₖ Pmat (pq x)) := by
    rw [compress_pile_one, rhoMat_lin e (x 0) α β he1 hα hβ, compress_lin, rhoMat_thr x hdec,
      compress_prodSum, compress_one, Hm_conj, Hm_sq]
  have htr : (compress (pile 1 (rhoMat e)) (lift1 (Hm x)) (lift1 (Hm x))).trace =
      ((α * tS + β * trPf x ^ 2 : ℝ) : ℂ) := by
    rw [hσ, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_prodSum,
      Matrix.trace_kronecker, trace_Pmat]
    simp only [mass_Hm, smul_eq_mul]
    rw [← htS, trPf]
    push_cast
    ring
  have hv : 0 < α * tS + β * trPf x ^ 2 := by
    have e1 : α * tS + β * trPf x ^ 2 = α * (tS - trPf x ^ 2 * x 0 / 9) + e * trPf x ^ 2 / 9 := by
      rw [hα, hβ]
      field_simp
      ring
    rw [e1]
    exact add_pos_of_pos_of_nonneg (mul_pos hαp (by linarith))
      (div_nonneg (mul_nonneg he (sq_nonneg _)) (by norm_num))
  have hgt : α * tS + β * trPf x ^ 2 <
      ‖pairing T (align (compress (pile 1 (rhoMat e)) (lift1 (Hm x)) (lift1 (Hm x))))‖ := by
    rw [hσ, pairing_align_lin, hpair]
    refine lt_of_lt_of_le ?_ (Complex.re_le_norm _)
    simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    have h1 := (Complex.re_le_norm (pairing T (align (Pmat (pq x) ⊗ₖ Pmat (pq x))))).trans hz
    have h2 := mul_le_mul_of_nonpos_left h1 hβn.le
    have h3 := mul_lt_mul_of_neg_left hfrob hβn
    linarith
  exact ⟨1, one_pos, Fin 3, Fin 3, inferInstance, inferInstance, lift1 (Hm x), lift1 (Hm x), T, _,
    hT, hv, htr, hgt⟩

end Theory.Tiles
