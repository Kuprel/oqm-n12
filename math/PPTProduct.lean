import math.PPTFaces

/-! Every two-dimensional complex subspace of two qubits contains a
nonzero product vector. Applying an invertible local change of basis
takes such a kernel vector to the first coordinate. -/
namespace Theory.PPT
open Matrix Module WernerPair NoisyBell Locc
open scoped ComplexOrder MatrixOrder Kronecker
noncomputable section
abbrev QVec := Fin 2 → ℂ
abbrev QMat := Matrix (Fin 2) (Fin 2) ℂ
def tensor (a b : QVec) : Vec := fun i => a i.1 * b i.2
def minor (x : Vec) := x (0,0)*x (1,1) - x (0,1)*x (1,0)

theorem minor_zero {x : Vec} (hx : x ≠ 0) (hd : minor x = 0) :
    ∃ a b, a ≠ 0 ∧ b ≠ 0 ∧ x = tensor a b := by
  obtain ⟨⟨i,j⟩,h⟩ := Function.ne_iff.mp hx
  change x (i,j) ≠ 0 at h
  refine ⟨fun k => x (k,j),fun l => x (i,l)/x (i,j),
    fun e => h (congrFun e i),fun e => (div_ne_zero h h) (congrFun e j),?_⟩
  funext ⟨k,l⟩
  change x (k,l) = x (k,j)*(x (i,l)/x (i,j))
  rw [← mul_div_assoc,eq_div_iff h]
  unfold minor at hd
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [Fin.zero_eta,Fin.mk_one] at * <;> first | ring1 | (linear_combination hd) | (linear_combination -hd)

theorem pencil (x y : Vec) (hy : minor y ≠ 0) :
    ∃ z : ℂ, minor (x + z • y) = 0 := by
  let b := x (0,0)*y (1,1)+x (1,1)*y (0,0)-x (0,1)*y (1,0)-x (1,0)*y (0,1)
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (b^2-4*minor y*minor x) (n := 2) (by decide)
  have e (z : ℂ) : minor (x + z • y) = minor y * z^2 + b*z + minor x := by
    simp only [minor,Pi.add_apply,Pi.smul_apply,smul_eq_mul,b]
    ring
  refine ⟨(-b+u)/(2*minor y),?_⟩
  rw [e]
  field_simp
  linear_combination hu

theorem kernel_product {X : Pair} (h : 2 ≤ dimNull X) :
    ∃ a b, a ≠ 0 ∧ b ≠ 0 ∧ X *ᵥ tensor a b = 0 := by
  obtain ⟨f,hf⟩ := exists_linearIndependent_of_le_finrank h
  have hi := hf.map' (nullSp X).subtype (Submodule.ker_subtype _)
  let x : Vec := (f 0).val
  let y : Vec := (f 1).val
  have hx : x ∈ nullSp X := (f 0).property
  have hy : y ∈ nullSp X := (f 1).property
  suffices ∃ v ∈ nullSp X, v ≠ 0 ∧ minor v = 0 by
    obtain ⟨v,hv,hv',he⟩ := this
    obtain ⟨a,b,ha,hb,rfl⟩ := minor_zero hv' he
    exact ⟨a,b,ha,hb,hv⟩
  by_cases hd : minor y = 0
  · exact ⟨y,hy,hi.ne_zero 1,hd⟩
  obtain ⟨z,hz⟩ := pencil x y hd
  refine ⟨_, (nullSp X).add_mem hx ((nullSp X).smul_mem z hy),?_,hz⟩
  intro e
  let w : Fin 2 → ℂ := ![1,z]
  have ez : ∑ i, w i • ((nullSp X).subtype ∘ f) i = 0 := by
    simpa [Fin.sum_univ_two,w,x,y] using e
  have h1 := Fintype.linearIndependent_iff.mp hi w ez 0
  exact one_ne_zero h1

def frame (x : QVec) : QMat := !![x 0, -star (x 1); x 1, star (x 0)]

theorem frame_unit {x : QVec} (hx : x ≠ 0) : IsUnit (frame x).det := by
  have h : 0 < Complex.normSq (x 0) + Complex.normSq (x 1) := by
    by_cases h0 : x 0 = 0
    · have h1 : x 1 ≠ 0 := fun e => hx (by ext i; fin_cases i <;> simp [h0,e])
      exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr h1)
    · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h0) (Complex.normSq_nonneg _)
  have he : (frame x).det = ((Complex.normSq (x 0) + Complex.normSq (x 1) : ℝ) : ℂ) := by
    simp [frame,Matrix.det_fin_two,Complex.normSq_eq_conj_mul_self]
    ring
  rw [he,isUnit_iff_ne_zero,Complex.ofReal_ne_zero]
  exact h.ne'

end
end Theory.PPT
