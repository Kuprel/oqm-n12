import math.WernerPair

/-!
# Moving to lower-rank faces of the two-qubit PPT cone

Perturb both positive matrices along a single traceless Hermitian direction.
Work over the complex numbers until the final symmetrization. The direction
may be followed up to an endpoint on either side, where a kernel must grow.
-/
namespace Theory.PPT
open Matrix Module Set Filter Topology WernerPair NoisyBell Locc
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
noncomputable section
abbrev Idx := Fin 2 × Fin 2
abbrev Vec := Idx → ℂ
def nullSp (X : Pair) := LinearMap.ker (Matrix.toLin' X)
def dimNull (X : Pair) := finrank ℂ (nullSp X)

theorem rank_null (X : Pair) :
    finrank ℂ (LinearMap.range (Matrix.toLin' X)) + dimNull X = 4 := by
  unfold dimNull nullSp
  rw [LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi]
  simp

@[simp] theorem pt_pt (X : Pair) : pt (pt X) = X := rfl
@[simp] theorem pt_add (X Y : Pair) : pt (X+Y) = pt X+pt Y := rfl
@[simp] theorem pt_neg (X : Pair) : pt (-X) = -pt X := rfl
@[simp] theorem pt_smul (r : ℝ) (X : Pair) : pt (r • X) = r • pt X := rfl
@[simp] theorem pt_smul' (r : ℂ) (X : Pair) : pt (r • X) = r • pt X := rfl
@[simp] theorem pt_adjoint (X : Pair) : pt Xᴴ = (pt X)ᴴ := rfl

def Both (X : Pair) : Prop := X.PosSemidef ∧ (pt X).PosSemidef
def Supported (X Y : Pair) : Prop := ∃ C : Pair, C.IsHermitian ∧ Y = X*C*X

variable {X Y : Pair}

theorem Supported.neg (h : Supported X Y) : Supported X (-Y) := by
  obtain ⟨C,hC,rfl⟩ := h
  exact ⟨-C,hC.neg,by simp⟩

theorem Supported.extend (h : Supported X Y) (t : ℝ) :
    nullSp X ≤ nullSp (X+t • Y) := by
  obtain ⟨C,_,rfl⟩ := h
  intro v hv
  change X *ᵥ v = 0 at hv
  change (X + t • (X*C*X)) *ᵥ v = 0
  rw [add_mulVec,smul_mulVec,← mulVec_mulVec,hv,mulVec_zero,smul_zero,add_zero]

theorem Supported.persist (h : Supported X Y) (t : ℝ)
    (hX : X.IsHermitian) (hZ : (X+t • Y).IsHermitian)
    (same : dimNull X = dimNull (X+t • Y)) : Supported (X+t • Y) Y := by
  have he := Submodule.eq_of_le_of_finrank_eq (h.extend t) same
  obtain ⟨C,hC,rfl⟩ := h
  let A : Pair := 1 + t • (C * X)
  let Z := X + t • (X*C*X)
  have eq : X*A = Z := by simp [A,Z,Matrix.mul_add,Matrix.mul_assoc]
  have ha : IsUnit A := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    change Function.Injective (Matrix.toLin' A)
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro v hv
    change A *ᵥ v = 0 at hv
    have hv' : v ∈ nullSp Z := by
      change Z *ᵥ v = 0
      rw [← eq,← mulVec_mulVec,hv,mulVec_zero]
    rw [← show nullSp X = nullSp Z from he] at hv'
    change X *ᵥ v = 0 at hv'
    unfold A at hv
    rw [add_mulVec,one_mulVec,smul_mulVec,← mulVec_mulVec,hv',mulVec_zero,smul_zero,add_zero] at hv
    exact hv
  have hz : Z*A⁻¹ = X := by
    rw [← eq, Matrix.mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).mp ha)]
  have hz' := congrArg Matrix.conjTranspose hz
  change Z.IsHermitian at hZ
  rw [conjTranspose_mul,hZ.eq,hX.eq] at hz'
  refine ⟨A⁻¹*C*(A⁻¹)ᴴ, ?_, ?_⟩
  · unfold Matrix.IsHermitian
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hC.eq,Matrix.mul_assoc]
  · change X*C*X = Z*(A⁻¹*C*(A⁻¹)ᴴ)*Z
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hz, Matrix.mul_assoc (X*C), hz']

theorem small_step {C : Pair} (hC : C.IsHermitian) :
    ∀ᶠ t : ℝ in 𝓝 0, (1 + t • C).PosSemidef := by
  have hc : Continuous (fun t : ℝ => ‖-(t • C)‖) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds
    (show ‖-((0:ℝ) • C)‖ < 1 by simp))] with t ht
  have hs : IsSelfAdjoint (-(t • C)) :=
    Matrix.isHermitian_iff_isSelfAdjoint.mp (hC.smul (show IsSelfAdjoint t from star_trivial t)).neg
  have h := hs.le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one] at h
  have he : -(t • C) ≤ (1:Pair) :=
    h.trans (by
      have hj : (0:Pair) ≤ 1 := Matrix.PosSemidef.one.nonneg
      simpa using smul_le_smul_of_nonneg_right (show ‖-(t • C)‖ ≤ 1 from le_of_lt ht) hj)
  exact Matrix.nonneg_iff_posSemidef.mp (by simpa [add_comm] using sub_nonneg.mpr he)

theorem Supported.step (h : Supported X Y) (hx : X.PosSemidef) :
    ∀ᶠ t : ℝ in 𝓝 0, (X + t • Y).PosSemidef := by
  obtain ⟨C,hC,rfl⟩ := h
  obtain ⟨B,hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx.nonneg
  rw [Matrix.star_eq_conjTranspose] at hb
  have he : (B*C*Bᴴ).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hC.eq,Matrix.mul_assoc]
  filter_upwards [small_step he] with t ht
  have hw := ht.conjTranspose_mul_mul_same B
  rw [hb]
  simpa only [Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_assoc] using hw

def complexity (X : Pair) := 8 - (dimNull X + dimNull (pt X))

theorem common_step (hx : Both X) (hu : Supported X Y) (hv : Supported (pt X) (pt Y)) :
    ∃ t : ℝ, 0 < t ∧ Both (X+t • Y) := by
  have hw : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,h,k⟩ := (hw.and (((hu.step hx.1).and (hv.step hx.2)).filter_mono
    nhdsWithin_le_nhds)).exists
  exact ⟨t,ht,h,k⟩

theorem end_step (hx : Both X) (hu : Supported X Y) (hv : Supported (pt X) (pt Y))
    (hy : Y ≠ 0) (htr : Y.trace = 0) :
    ∃ t : ℝ, 0 < t ∧ Both (X+t • Y) ∧ complexity (X+t • Y) < complexity X := by
  let S := {t : ℝ | Both (X + t • Y)}
  have hc : IsClosed S := by
    change IsClosed ({t : ℝ | (X+t • Y).PosSemidef} ∩
      {t : ℝ | (pt X + t • pt Y).PosSemidef})
    simp_rw [← Matrix.nonneg_iff_posSemidef]
    exact (isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le continuous_const (by fun_prop))
  have hb : BddAbove S := by
    have hn : Y ∈ (Ici (0:Pair))ᶜ := fun h => hy ((LE.le.posSemidef h).trace_eq_zero_iff.mp htr)
    have ht : Tendsto (fun r : ℝ => r⁻¹ • X + Y) atTop (𝓝 Y) := by
      simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const X).add_const Y
    obtain ⟨a,ha⟩ := eventually_atTop.mp
      ((eventually_gt_atTop (0:ℝ)).and (ht.eventually (isClosed_Ici.isOpen_compl.mem_nhds hn)))
    refine ⟨a, fun t h => le_of_not_gt fun hlt => ?_⟩
    obtain ⟨ht,hn'⟩ := ha t hlt.le
    have hn'' := h.1.smul (inv_nonneg.mpr ht.le)
    rw [smul_add,inv_smul_smul₀ ht.ne'] at hn''
    exact hn' hn''.nonneg
  obtain ⟨t,ht,hmem⟩ := common_step hx hu hv
  let r := sSup S
  have hz : Both (X+r • Y) := hc.csSup_mem ⟨t,hmem⟩ hb
  refine ⟨r,ht.trans_le (le_csSup hb hmem),hz,?_⟩
  have h₁ : dimNull X ≤ dimNull (X+r • Y) := Submodule.finrank_mono (hu.extend r)
  have h₂ : dimNull (pt X) ≤ dimNull (pt (X+r • Y)) := Submodule.finrank_mono (hv.extend r)
  by_contra! hbad
  unfold complexity at hbad
  have h₃ := rank_null (X+r • Y)
  have h₄ := rank_null (pt (X+r • Y))
  have a := hu.persist r hx.1.isHermitian hz.1.isHermitian (by omega)
  have b := hv.persist r hx.2.isHermitian hz.2.isHermitian
    (show dimNull (pt X) = dimNull (pt (X+r • Y)) by omega)
  obtain ⟨u,hu',hw⟩ := common_step hz a b
  have hr : r+u ∈ S := by
    change Both (X+(r+u) • Y)
    rwa [add_smul,← add_assoc]
  exact (lt_add_of_pos_right r hu').not_ge (le_csSup hb hr)

end
end Theory.PPT
