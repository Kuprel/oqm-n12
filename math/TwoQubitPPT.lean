import math.PPTPerturbation
import math.PPTSplit

/-!
# The positive partial transpose criterion for all two-qubit states

No trace normalization or nonsingularity is required. The induction
parameter is the sum of the two ranks, written using nullities.
-/
namespace Theory.PPT
open Matrix Module WernerPair NoisyBell Locc
open scoped ComplexOrder MatrixOrder Kronecker
noncomputable section

theorem transpose_separable {X : Pair} (h : Separable X) : Separable (pt X) := by
  obtain ⟨ι,_,a,b,ha,hb,rfl⟩ := h
  refine ⟨ι,inferInstance,a,fun i => (b i)ᵀ,ha,fun i => (hb i).transpose,?_⟩
  ext ⟨x,y⟩ ⟨z,w⟩
  simp [pt,Matrix.sum_apply]

theorem mix {X Y : Pair} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hp : Separable (X+r • Y)) (hn : Separable (X+s • (-Y))) : Separable X := by
  have h := (hp.smul (show 0 ≤ s/(s+r) by positivity)).add
    (hn.smul (show 0 ≤ r/(s+r) by positivity))
  rw [Complex.coe_smul,Complex.coe_smul,smul_add,smul_add,smul_smul,
    smul_smul,smul_neg,add_add_add_comm,← add_smul,
    show s/(s+r)+r/(s+r) = 1 by field_simp,one_smul,
    show s/(s+r)*r = r/(s+r)*s by ring,add_neg_cancel,add_zero] at h
  exact h

theorem sufficient {X : Pair} (hx : Both X) : Separable X := by
  induction hcx : complexity X using Nat.strong_induction_on generalizing X with
  | h n ih =>
    by_cases h : 2 ≤ dimNull X
    · exact low hx h
    by_cases g : 2 ≤ dimNull (pt X)
    · exact transpose_separable (low (X := pt X) ⟨hx.2,hx.1⟩ g)
    obtain ⟨Y,hy,ht,hu,hv⟩ := direction hx (by omega) (by omega)
    obtain ⟨r,hr,hp,h₁⟩ := end_step hx hu hv hy ht
    obtain ⟨s,hs,hn,h₂⟩ := end_step hx hu.neg hv.neg (neg_ne_zero.mpr hy) (by simp [ht])
    exact mix hr hs (ih _ (by omega : complexity (X+r • Y) < n) hp rfl)
      (ih _ (by omega : complexity (X+s • (-Y)) < n) hn rfl)

theorem iff_separable {X : Pair} (hx : X.PosSemidef) :
    (pt X).PosSemidef ↔ Separable X :=
  ⟨fun hp => sufficient ⟨hx,hp⟩,separable_ppt⟩

end
end Theory.PPT
