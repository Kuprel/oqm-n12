import math.Capacity

/-!
# A second-moment form of the CHSH inequality

The real part of the weighted trace gives a positive semidefinite pairing.
Taking a discriminant in a free scalar gives a bound in terms of the
actual second moments. The four operators can act on a common space.
Commutativity and a tensor factorization are unnecessary at this stage.
-/
namespace Theory.CHSHMoments
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
variable {ι : Type*} [Fintype ι]
local notation "M" => Matrix ι ι ℂ

def corr (ρ X Y : M) : ℝ := (ρ * (Xᴴ * Y)).trace.re

def score (ρ X Y U V : M) : ℝ :=
  corr ρ X U + corr ρ X V + corr ρ Y U - corr ρ Y V

variable {ρ : Matrix ι ι ℂ}

theorem corr_nonneg (hp : ρ.PosSemidef) (X : M) : 0 ≤ corr ρ X X := by
  classical
  exact (Capacity.trace_mul_posSemidef_nonneg _ _ hp (posSemidef_conjTranspose_mul_self X)).1

theorem corr_symm (hp : ρ.PosSemidef) (X Y : M) : corr ρ X Y = corr ρ Y X := by
  have e : conj ((ρ * (Xᴴ * Y)).trace : ℂ) = (ρ * (Yᴴ * X)).trace := by
    rw [← Complex.star_def,← trace_conjTranspose,conjTranspose_mul,hp.isHermitian.eq,
      conjTranspose_mul,conjTranspose_conjTranspose,trace_mul_comm]
  exact (Complex.conj_re _).symm.trans (congrArg Complex.re e)

theorem add_right (ρ X Y Z : M) : corr ρ X (Y+Z) = corr ρ X Y + corr ρ X Z := by
  simp [corr,Matrix.mul_add]

theorem sub_right (ρ X Y Z : M) : corr ρ X (Y-Z) = corr ρ X Y - corr ρ X Z := by
  simp [corr,Matrix.mul_sub]

theorem scale_right (ρ X Y : M) (t : ℝ) : corr ρ X (t • Y) = t * corr ρ X Y := by
  simp [corr,Complex.real_smul]

theorem residual (hp : ρ.PosSemidef) (X Y : M) (t : ℝ) :
    corr ρ (X-t • Y) (X-t • Y) =
      corr ρ X X - 2*t*corr ρ X Y + t^2 * corr ρ Y Y := by
  rw [sub_right,scale_right,corr_symm hp _ X,corr_symm hp _ Y,sub_right,sub_right,
    scale_right,scale_right,corr_symm hp Y X]
  ring

theorem parallelogram (hp : ρ.PosSemidef) (U V : M) :
    corr ρ (U+V) (U+V) + corr ρ (U-V) (U-V) = 2 * (corr ρ U U + corr ρ V V) := by
  rw [add_right,sub_right,corr_symm hp _ U,corr_symm hp _ V,corr_symm hp (U-V) U,
    corr_symm hp (U-V) V,add_right,add_right,sub_right,sub_right]
  ring

/-- The deficit at any scale is exactly the sum of two squared residuals. -/
theorem squares (hp : ρ.PosSemidef) (X Y U V : M) (t : ℝ) :
    corr ρ (X-t • (U+V)) (X-t • (U+V)) + corr ρ (Y-t • (U-V)) (Y-t • (U-V)) =
      (2*(corr ρ U U + corr ρ V V)) * (t*t) + (-2*score ρ X Y U V)*t +
        (corr ρ X X + corr ρ Y Y) := by
  rw [residual hp,residual hp,add_right,sub_right,score]
  linear_combination t^2 * parallelogram hp U V

/-- This includes the degenerate case of vanishing second moments. -/
theorem moment_bound (hp : ρ.PosSemidef) (X Y U V : M) :
    score ρ X Y U V ^ 2 ≤ 2 * (corr ρ X X + corr ρ Y Y) * (corr ρ U U + corr ρ V V) := by
  have h := discrim_le_zero (fun t => (add_nonneg (corr_nonneg hp _) (corr_nonneg hp _)).trans_eq
    (squares hp X Y U V t))
  unfold discrim at h
  linarith only [h]

theorem unit_bound (hp : ρ.PosSemidef) {X Y U V : M}
    (hx : corr ρ X X ≤ 1) (hy : corr ρ Y Y ≤ 1)
    (hu : corr ρ U U ≤ 1) (hv : corr ρ V V ≤ 1) :
    |score ρ X Y U V| ≤ 2 * √2 := by
  have h := moment_bound hp X Y U V
  have h₁ := add_le_add hx hy
  have h₂ := add_le_add hu hv
  have upper : 2*(corr ρ X X + corr ρ Y Y)*(corr ρ U U + corr ρ V V) ≤ 2*(1+1)*(1+1) :=
    mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num)) h₂
      (add_nonneg (corr_nonneg hp _) (corr_nonneg hp _)) (by norm_num)
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith only [h,upper]

/-- A near-maximal score forces both the four second moments and the
alignment of the two pairs. The equality is a decomposition into six
nonnegative terms when each second moment is at most one. -/
theorem deficit (hp : ρ.PosSemidef) (X Y U V : M) :
    let t := √2 / 2
    √2 * (2*√2 - score ρ X Y U V) =
      corr ρ (X-t • (U+V)) (X-t • (U+V)) + corr ρ (Y-t • (U-V)) (Y-t • (U-V)) +
      (1-corr ρ X X) + (1-corr ρ Y Y) + (1-corr ρ U U) + (1-corr ρ V V) := by
  intro t
  rw [squares hp,show t*t = 1/2 by
    dsimp [t]
    rw [div_mul_div_comm,Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num]
  dsimp [t]
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

variable [DecidableEq ι]

theorem second_le_one (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    {X : M} (hx : (1 - Xᴴ * X).PosSemidef) : corr ρ X X ≤ 1 := by
  have h := (Capacity.trace_mul_posSemidef_nonneg _ _ hp hx).1
  rwa [Matrix.mul_sub,Matrix.mul_one,trace_sub,ht,Complex.sub_re,Complex.one_re,
    sub_nonneg] at h

/-- A binary observable with spectrum in the unit interval about zero
has second moment at most one. Both endpoints can be absent. -/
theorem square_le_one {X : M} (lo : (1+X).PosSemidef) (hi : (1-X).PosSemidef) :
    (1 - X * X).PosSemidef := by
  have c : Commute (1+X) (1-X) := by
    show (1+X)*(1-X) = (1-X)*(1+X)
    noncomm_ring
  have h := Commute.mul_nonneg lo.nonneg hi.nonneg c
  rw [show (1+X)*(1-X) = 1-X*X by noncomm_ring] at h
  exact Matrix.nonneg_iff_posSemidef.mp h

omit [Fintype ι] in
theorem hermitian_of_lower {X : M} (lo : (1+X).PosSemidef) : X.IsHermitian := by
  have h := lo.isHermitian.eq
  rw [conjTranspose_add,conjTranspose_one] at h
  exact add_left_cancel h

section Product
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
local notation "L" => Matrix m m ℂ
local notation "R" => Matrix n n ℂ
local notation "P" => Matrix (m × n) (m × n) ℂ

theorem tensor_bound {σ : P} (hp : σ.PosSemidef) (ht : σ.trace = 1)
    (A B : L) (C D : R)
    (ha : A.IsHermitian) (hb : B.IsHermitian) (hc : C.IsHermitian) (hd : D.IsHermitian)
    (sa : (1-A*A).PosSemidef) (sb : (1-B*B).PosSemidef)
    (sc : (1-C*C).PosSemidef) (sd : (1-D*D).PosSemidef) :
    |(σ * (A ⊗ₖ C + A ⊗ₖ D + B ⊗ₖ C - B ⊗ₖ D)).trace.re| ≤ 2 * √2 ∧
      (σ * (A ⊗ₖ C + A ⊗ₖ D + B ⊗ₖ C - B ⊗ₖ D)).trace.im = 0 := by
  have lm (X : L) (hx : X.IsHermitian) (h : (1-X*X).PosSemidef) :
      corr σ (X ⊗ₖ (1 : R)) (X ⊗ₖ (1 : R)) ≤ 1 := by
    apply second_le_one hp ht
    rw [conjTranspose_kronecker,hx.eq,conjTranspose_one,← mul_kronecker_mul,one_mul]
    have eq : (1-X*X) ⊗ₖ (1 : R) = 1 - (X*X) ⊗ₖ (1 : R) := by
      rw [← one_kronecker_one (α := ℂ) (m := m) (n := n)]
      ext ⟨i,j⟩ ⟨k,l⟩
      simp only [kroneckerMap_apply,Matrix.sub_apply,sub_mul]
    exact eq ▸ h.kronecker PosSemidef.one
  have rm (X : R) (hx : X.IsHermitian) (h : (1-X*X).PosSemidef) :
      corr σ ((1 : L) ⊗ₖ X) ((1 : L) ⊗ₖ X) ≤ 1 := by
    apply second_le_one hp ht
    rw [conjTranspose_kronecker,conjTranspose_one,hx.eq,← mul_kronecker_mul,one_mul]
    have eq : (1 : L) ⊗ₖ (1-X*X) = 1 - (1 : L) ⊗ₖ (X*X) := by
      rw [← one_kronecker_one (α := ℂ) (m := m) (n := n)]
      ext ⟨i,j⟩ ⟨k,l⟩
      simp only [kroneckerMap_apply,Matrix.sub_apply,mul_sub]
    exact eq ▸ PosSemidef.one.kronecker h
  constructor
  · have b := unit_bound hp (lm A ha sa) (lm B hb sb) (rm C hc sc) (rm D hd sd)
    simpa only [score,corr,conjTranspose_kronecker,ha.eq,hb.eq,conjTranspose_one,
      ← mul_kronecker_mul,mul_one,one_mul,Matrix.mul_sub,Matrix.mul_add,trace_add,
      trace_sub,Complex.add_re,Complex.sub_re] using b
  · let X := A ⊗ₖ C + A ⊗ₖ D + B ⊗ₖ C - B ⊗ₖ D
    have self : Xᴴ = X := by
      simp only [X,conjTranspose_add,conjTranspose_sub,conjTranspose_kronecker,ha.eq,hb.eq,hc.eq,hd.eq]
    have h : conj (σ * X).trace = (σ * X).trace := by
      rw [← Complex.star_def,← trace_conjTranspose,conjTranspose_mul,hp.isHermitian.eq,self,trace_mul_comm]
    exact Complex.conj_eq_iff_im.mp h

/-- Tsirelson's bound for arbitrary two-outcome measurements. The
observable associated to the first effect E is E − (1 − E). -/
theorem unsharp {σ : P} (hp : σ.PosSemidef) (ht : σ.trace = 1)
    (A B : L) (C D : R)
    (ha : (1+A).PosSemidef) (ha' : (1-A).PosSemidef)
    (hb : (1+B).PosSemidef) (hb' : (1-B).PosSemidef)
    (hc : (1+C).PosSemidef) (hc' : (1-C).PosSemidef)
    (hd : (1+D).PosSemidef) (hd' : (1-D).PosSemidef) :
    |(σ * (A ⊗ₖ C + A ⊗ₖ D + B ⊗ₖ C - B ⊗ₖ D)).trace.re| ≤ 2 * √2 ∧
      (σ * (A ⊗ₖ C + A ⊗ₖ D + B ⊗ₖ C - B ⊗ₖ D)).trace.im = 0 :=
  tensor_bound hp ht A B C D (hermitian_of_lower ha) (hermitian_of_lower hb)
    (hermitian_of_lower hc) (hermitian_of_lower hd) (square_le_one ha ha')
    (square_le_one hb hb') (square_le_one hc hc') (square_le_one hd hd')

end Product
end
end Theory.CHSHMoments
