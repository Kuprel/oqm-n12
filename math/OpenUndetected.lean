import math.Composition

/-!
# An open set of undetected states

`open_undetected`: near `link X Y + c 1`, with `X`, `Y` PPT and `c > 0`, every Hermitian matrix is
positive definite, has a positive definite partial transpose, and fails the hypothesis `Gain` of
Theorem A.

The reason is that `D = link (solve D) (full L)` for every matrix `D`, where `full L` is PPT, and
`solve D` is PPT when `D` is close to a positive multiple of the identity.
-/

namespace Theory.BellSigns.Composition
open Finset Matrix UnsolvedTargets
open scoped BigOperators ComplexConjugate Kronecker ComplexOrder MatrixOrder Topology
noncomputable section
set_option linter.unusedSectionVars false
variable {K L E : Type} [Fintype K] [Fintype L] [Fintype E] [DecidableEq K] [DecidableEq L]

open scoped Matrix.Norms.L2Operator in
/-- Hermitian matrices close to a positive multiple of the identity are positive definite. -/
theorem near_one {c : ℝ} (hc : 0 < c) :
    ∀ᶠ D : Matrix K K ℂ in 𝓝 ((c:ℂ) • 1), D.IsHermitian → D.PosDef := by
  have h : ∀ᶠ D : Matrix K K ℂ in 𝓝 ((c:ℂ) • 1), ‖D - (c:ℂ) • 1‖ < c/2 := by
    have : Continuous fun D : Matrix K K ℂ => ‖D - (c:ℂ) • 1‖ := by fun_prop
    exact this.continuousAt.eventually_lt continuousAt_const (by simpa using by positivity)
  filter_upwards [h] with D hD hH
  have s : IsSelfAdjoint (D - (c:ℂ) • (1 : Matrix K K ℂ)) := by
    refine IsSelfAdjoint.sub hH ?_
    rw [isSelfAdjoint_iff,star_smul,star_one]; simp
  have b := s.neg_algebraMap_norm_le_self
  rw [Algebra.algebraMap_eq_smul_one] at b
  have p : (D - ((c - ‖D - (c:ℂ) • (1 : Matrix K K ℂ)‖ : ℝ) • (1 : Matrix K K ℂ))).PosSemidef := by
    refine Matrix.nonneg_iff_posSemidef.mp ?_
    have := sub_nonneg.mpr b
    convert this using 1
    rw [sub_smul]
    ext i j
    simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.neg_apply,Complex.real_smul,smul_eq_mul]
    ring
  have q := (PosDef.one (n := K) (R := ℂ)).smul (show 0 < c - ‖D - (c:ℂ) • (1 : Matrix K K ℂ)‖ by
    linarith)
  have := q.add_posSemidef p
  rwa [add_sub_cancel] at this

/-- Marginal on the first system. -/
def head (X : Matrix (K × L) (K × L) ℂ) : Matrix K K ℂ := fun k k' => ∑ l, X (k,l) (k',l)

/-- The identity plus the unnormalized maximally entangled operator. -/
def full (L : Type) [DecidableEq L] : Matrix (L × L) (L × L) ℂ :=
  fun x y => (if x = y then 1 else 0) + if x.1 = x.2 ∧ y.1 = y.2 then 1 else 0

theorem link_full (X : Matrix (K × L) (K × L) ℂ) :
    link X (full L) = X + head X ⊗ₖ (1 : Matrix L L ℂ) := by
  ext ⟨k,l⟩ ⟨k',l'⟩
  simp only [link,full,mul_add,sum_add_distrib,Matrix.add_apply,kroneckerMap_apply,head,
    Matrix.one_apply,Prod.mk.injEq]
  rw [add_comm]
  congr 1
  · rw [sum_eq_single l,sum_eq_single l'] <;> simp +contextual [eq_comm]
  · by_cases h : l = l' <;> simp [h]

theorem full_ppt : PPT (full L) := by
  have e : full L = 1 + vecMulVec (fun x : L × L => if x.1 = x.2 then (1:ℂ) else 0)
      (star fun x : L × L => if x.1 = x.2 then (1:ℂ) else 0) := by
    ext x y
    by_cases h : x.1 = x.2 <;> by_cases h' : y.1 = y.2 <;>
      simp [full,Matrix.one_apply,vecMulVec_apply,h,h']
  let F : Matrix (L × L) (L × L) ℂ := (1 : Matrix (L × L) (L × L) ℂ).submatrix Prod.swap id
  have e' : turn (full L) = (2:ℝ)⁻¹ • ((1 + F)ᴴ * (1 + F)) := by
    have f1 : Fᴴ = F := by
      ext ⟨a,b⟩ ⟨c,d⟩
      simp [F,Matrix.one_apply,eq_comm,and_comm]
    have f2 : F * F = 1 := by
      ext ⟨a,b⟩ ⟨c,d⟩
      rw [Matrix.mul_apply,sum_eq_single (b,a)]
      · simp [F,Matrix.one_apply]
      · intro p _ hp
        rw [show F (a,b) p = 0 from Matrix.one_apply_ne hp.symm,zero_mul]
      · simp
    have f3 : turn (full L) = 1 + F := by
      ext ⟨a,b⟩ ⟨c,d⟩
      simp only [turn,full,F,Matrix.add_apply,Matrix.one_apply,Matrix.submatrix_apply,Prod.mk.injEq,
        Prod.swap,id]
      congr 1 <;> refine if_congr ?_ rfl rfl <;> constructor <;> rintro ⟨rfl,rfl⟩ <;> simp
    rw [conjTranspose_add,conjTranspose_one,f1,f3]
    have : (1 + F) * (1 + F) = (2:ℝ) • (1 + F) := by
      rw [mul_add,mul_one,add_mul,one_mul,f2,two_smul]; abel
    rw [this,smul_smul]; norm_num
  exact ⟨e ▸ PosSemidef.one.add (posSemidef_vecMulVec_self_star _),
    e' ▸ (posSemidef_conjTranspose_mul_self _).smul (by norm_num : (0:ℝ) ≤ 2⁻¹)⟩

/-- The solution `X` of `link X (full L) = D`. -/
def solve (D : Matrix (K × L) (K × L) ℂ) : Matrix (K × L) (K × L) ℂ :=
  D - ((Fintype.card L : ℂ) + 1)⁻¹ • (head D ⊗ₖ (1 : Matrix L L ℂ))

theorem link_solve (D : Matrix (K × L) (K × L) ℂ) : link (solve D) (full L) = D := by
  have n0 : (Fintype.card L : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (Fintype.card L)
  have h : head (solve D) = ((Fintype.card L : ℂ) + 1)⁻¹ • head D := by
    ext k k'
    simp only [head,solve,Matrix.sub_apply,Matrix.smul_apply,kroneckerMap_apply,sum_sub_distrib,
      Matrix.one_apply_eq,mul_one,smul_eq_mul,sum_const,card_univ,nsmul_eq_mul]
    field_simp; ring
  rw [link_full,h,solve,Matrix.smul_kronecker,sub_add_cancel]

theorem head_star (D : Matrix (K × L) (K × L) ℂ) : head Dᴴ = (head D)ᴴ := by
  ext; simp [head]

theorem solve_hermitian {D : Matrix (K × L) (K × L) ℂ} (h : D.IsHermitian) :
    (solve D).IsHermitian := by
  have : (solve D)ᴴ = solve Dᴴ := by
    rw [solve,solve,conjTranspose_sub,conjTranspose_smul,conjTranspose_kronecker,head_star]
    simp
  rw [Matrix.IsHermitian,this,h.eq]

theorem turn_hermitian {D : Matrix (K × L) (K × L) ℂ} (h : D.IsHermitian) :
    (turn D).IsHermitian := by
  ext x y; simp only [conjTranspose_apply,turn]; exact h.apply _ _

theorem partialB_hermitian {D : Matrix (K × L) (K × L) ℂ} (h : D.IsHermitian) :
    (partialB D).IsHermitian := by
  ext x y; simp only [conjTranspose_apply,partialB]; exact h.apply _ _

theorem solve_one (c : ℝ) : solve ((c:ℂ) • (1 : Matrix (K × L) (K × L) ℂ)) =
    ((c * ((Fintype.card L : ℝ) + 1)⁻¹ : ℝ) : ℂ) • 1 := by
  have n0 : (Fintype.card L : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (Fintype.card L)
  have h : head ((c:ℂ) • (1 : Matrix (K × L) (K × L) ℂ)) = ((Fintype.card L : ℂ) * c) • 1 := by
    ext k k'
    by_cases h : k = k' <;> simp [head,h]
  rw [solve,h,Matrix.smul_kronecker,one_kronecker_one,smul_smul,← sub_smul]
  congr 1
  push_cast
  field_simp; ring

theorem solve_continuous : Continuous (solve : Matrix (K × L) (K × L) ℂ → _) := by
  refine continuous_matrix fun x y => ?_
  simp only [solve,head,Matrix.sub_apply,Matrix.smul_apply,kroneckerMap_apply]
  fun_prop

/-- A continuous map that sends `c 1` to a positive multiple of the identity. -/
theorem near_shift (Z : Matrix K K ℂ) {φ : Matrix K K ℂ → Matrix K K ℂ} (hφ : Continuous φ)
    {c d : ℝ} (hd : 0 < d) (h1 : φ ((c:ℂ) • 1) = (d:ℂ) • 1) :
    ∀ᶠ σ in 𝓝 (Z + (c:ℂ) • (1 : Matrix K K ℂ)), (φ (σ - Z)).IsHermitian → (φ (σ - Z)).PosDef := by
  have : Continuous fun σ : Matrix K K ℂ => φ (σ - Z) :=
    hφ.comp (continuous_id.sub continuous_const)
  have t := this.tendsto (Z + (c:ℂ) • (1 : Matrix K K ℂ))
  rw [add_sub_cancel_left,h1] at t
  exact t.eventually (near_one hd)

theorem turn_one (d : ℂ) : turn (d • (1 : Matrix (K × L) (K × L) ℂ)) = d • 1 := by
  ext ⟨k,l⟩ ⟨k',l'⟩
  simp [turn,Matrix.one_apply,eq_comm]

theorem partialB_one (d : ℂ) : partialB (d • (1 : Matrix (K × L) (K × L) ℂ)) = d • 1 := by
  ext ⟨k,l⟩ ⟨k',l'⟩
  simp [partialB,Matrix.one_apply,eq_comm]

theorem turn_continuous : Continuous (turn : Matrix (K × L) (K × L) ℂ → _) :=
  continuous_matrix fun _ _ => continuous_id.matrix_elem _ _

theorem partialB_continuous : Continuous (partialB : Matrix (K × L) (K × L) ℂ → _) :=
  continuous_matrix fun _ _ => continuous_id.matrix_elem _ _

theorem not_gain_add {X : Matrix (K × E) (K × E) ℂ} {Y : Matrix (L × E) (L × E) ℂ} (hX : PPT X)
    (hY : PPT Y) {D : Matrix (K × L) (K × L) ℂ} (h : PPT (solve D)) : ¬ Gain (link X Y + D) := by
  have e : link X Y + D = link (join X (solve D)) (join Y (full L)) := by
    rw [link_join,link_solve]
  rw [e]
  exact not_gain (join_ppt hX h) (join_ppt hY full_ppt)

/-- **Room for any small change.** Near `X * Y + c 1`, with `X`, `Y` PPT and `c > 0`, every
Hermitian matrix is positive definite, has a positive definite partial transpose, and is not
detected by filtered realignment. -/
theorem open_undetected {X : Matrix (K × E) (K × E) ℂ} {Y : Matrix (L × E) (L × E) ℂ} (hX : PPT X)
    (hY : PPT Y) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ σ in 𝓝 (link X Y + (c:ℂ) • (1 : Matrix (K × L) (K × L) ℂ)), σ.IsHermitian →
      σ.PosDef ∧ (partialB σ).PosDef ∧ ¬ Gain σ := by
  have hG (D : Matrix (K × L) (K × L) ℂ) (h : PPT (solve D)) := not_gain_add hX hY h
  have hZp : (link X Y).PosSemidef := link_psd hX.1 hY.1
  have hZq : (partialB (link X Y)).PosSemidef := by
    rw [partialB_link]; exact link_psd hX.1 hY.2
  generalize link X Y = Z at hG hZp hZq ⊢
  have c0 : (0:ℝ) < c * ((Fintype.card L : ℝ) + 1)⁻¹ := by positivity
  have a1 := near_shift Z continuous_id (c := c) hc rfl
  have a2 := near_shift Z partialB_continuous (c := c) hc (partialB_one _)
  have a3 := near_shift Z solve_continuous (c := c) c0 (solve_one c)
  have a4 := near_shift Z (turn_continuous.comp solve_continuous) (c := c) c0
    (by rw [Function.comp_apply,solve_one,turn_one])
  filter_upwards [a1,a2,a3,a4] with σ h1 h2 h3 h4 hσ
  have hD : (σ - Z).IsHermitian := hσ.sub hZp.1
  refine ⟨?_,?_,?_⟩
  · have := (h1 hD).add_posSemidef hZp
    simpa using this
  · have := (h2 (partialB_hermitian hD)).add_posSemidef hZq
    have e : partialB (σ - Z) + partialB Z = partialB σ := by
      ext x y; simp [partialB]
    rwa [e] at this
  · have := hG (σ - Z) ⟨(h3 (solve_hermitian hD)).posSemidef,
      (h4 (turn_hermitian (solve_hermitian hD))).posSemidef⟩
    rwa [add_sub_cancel] at this

end
end Theory.BellSigns.Composition
