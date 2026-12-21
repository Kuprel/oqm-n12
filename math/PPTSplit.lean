import math.PPTProduct

/-! A product in the kernel forces a two-block decomposition. -/
namespace Theory.PPT
open Matrix Module WernerPair NoisyBell Locc
open scoped ComplexOrder MatrixOrder Kronecker
noncomputable section

theorem change_basis (X : Pair) (A B : QMat) :
    pt ((A ⊗ₖ B)ᴴ * X * (A ⊗ₖ B)) =
    (A ⊗ₖ Bᴴᵀ)ᴴ * pt X * (A ⊗ₖ Bᴴᵀ) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [pt,Matrix.of_apply,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,
    Matrix.transpose_apply,kroneckerMap_apply,star_mul,star_star,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ => by ring

theorem zero_column {X : Pair} (h : X.PosSemidef) {p : Idx} (he : X p p = 0)
    (i : Idx) : X i p = 0 := by
  have hh := (h.dotProduct_mulVec_zero_iff (Pi.single p 1)).mp (by
    rw [Pi.star_single,star_one,single_dotProduct,Matrix.mulVec_single_one,Matrix.col_apply,he,mul_zero])
  rw [Matrix.mulVec_single_one] at hh
  exact congrFun hh i

theorem zero_row {X : Pair} (h : X.PosSemidef) {p : Idx} (he : X p p = 0)
    (i : Idx) : X p i = 0 := by
  exact (congrArg (fun M : Pair => M p i) h.isHermitian.eq.symm).trans
    (by simp [zero_column h he])

def pin : QMat := diagonal fun i => if i = 1 then 1 else 0

theorem pin_positive : pin.PosSemidef := by
  rw [pin,posSemidef_diagonal_iff]
  intro i
  split <;> simp

theorem left_slice {X : Pair} (hx : X.PosSemidef)
    (h : ∀ i : Idx, i.1 = 0 → ∀ j, X i j = 0) : Separable X := by
  have he : X = pin ⊗ₖ (X.submatrix (fun i => (1,i)) (fun i => (1,i))) := by
    ext ⟨i,k⟩ ⟨j,l⟩
    have hh : X (1,k) (0,l) = 0 := zero_column hx (h (0,l) rfl _) _
    fin_cases i <;> fin_cases j <;> simp [pin,hh,h (0,k) rfl]
  rw [he]
  exact separable_product pin_positive (hx.submatrix _)

theorem right_slice {X : Pair} (hx : X.PosSemidef)
    (h : ∀ i : Idx, i.2 = 0 → ∀ j, X i j = 0) : Separable X := by
  have he : X = (X.submatrix (fun i => (i,1)) (fun i => (i,1))) ⊗ₖ pin := by
    ext ⟨k,i⟩ ⟨l,j⟩
    have hh : X (k,1) (l,0) = 0 := zero_column hx (h (l,0) rfl _) _
    fin_cases i <;> fin_cases j <;> simp [pin,hh,h (k,0) rfl]
  rw [he]
  exact separable_product (hx.submatrix _) pin_positive

def eliminate (X : Pair) (p : Idx) : Pair :=
  Matrix.of fun i j => if j = p then X i p / X p p else 0

theorem row_elim (X : Pair) (p i j : Idx) :
    (eliminate X p * X) i j = X i p / X p p * X p j := by
  simp [eliminate,Matrix.mul_apply,ite_mul]

theorem split {X : Pair} (hx : X.PosSemidef) (p : Idx) :
    X = (1-eliminate X p)*X*(1-eliminate X p)ᴴ + eliminate X p*X*(eliminate X p)ᴴ := by
  let T := eliminate X p
  have he (i : Idx) : ((1-T)*X) i p = 0 := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_apply,row_elim]
    by_cases h : X p p = 0
    · simp [zero_column hx h i,h]
    · rw [div_mul_cancel₀ _ h,sub_self]
  have hz : (1-T)*X*Tᴴ = 0 := by
    ext i j
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun a _ => by
      by_cases h : a = p
      · rw [h,he,zero_mul]
      · simp [T,eliminate,h]
  have hz' := congrArg Matrix.conjTranspose hz
  rw [conjTranspose_zero,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose,hx.isHermitian.eq,← Matrix.mul_assoc] at hz'
  have hz₁ : (1-T)*X*(1-T)ᴴ = (1-T)*X := by
    rw [conjTranspose_sub,conjTranspose_one,Matrix.mul_sub,hz,Matrix.mul_one,sub_zero]
  have hz₂ : T*X*Tᴴ = T*X := by
    rw [conjTranspose_sub,conjTranspose_one,Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at hz'
    exact hz'.symm
  change X = (1-T)*X*(1-T)ᴴ+T*X*Tᴴ
  rw [hz₁,hz₂,← Matrix.add_mul,sub_add_cancel,Matrix.one_mul]

theorem corner {X : Pair} (h : Both X) (he : X (0,0) (0,0) = 0) : Separable X := by
  let p : Idx := (0,1)
  have hc : X (1,0) (0,1) = 0 := zero_column h.2 (p := (0,0)) he (1,1)
  rw [split h.1 p]
  refine (left_slice (h.1.mul_mul_conjTranspose_same _) ?_).add
    (right_slice (h.1.mul_mul_conjTranspose_same _) ?_)
  · rintro ⟨a,b⟩ (ha : a = 0) j
    subst a
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_apply,row_elim]
    fin_cases b
    · simp [zero_row h.1 he]
    · by_cases hp : X p p = 0
      · change (X p k - X p p / X p p * X p k) * _ = _
        simp [zero_row h.1 hp]
      · change (X p k - X p p / X p p * X p k) * _ = _
        rw [div_self hp,one_mul,sub_self,zero_mul]
  · rintro ⟨a,b⟩ (hb : b = 0) j
    subst b
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [row_elim]
    fin_cases a <;> simp [p,hc,zero_row h.1 he]

theorem low {X : Pair} (hx : Both X) (hd : 2 ≤ dimNull X) : Separable X := by
  obtain ⟨a,b,ha,hb,he⟩ := kernel_product hd
  let A := frame a
  let B := frame b
  let W := A ⊗ₖ B
  have hc : W.col (0,0) = tensor a b := by
    ext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> simp [W,A,B,frame,tensor]
  have hz : Both (Wᴴ * X * W) := by
    refine ⟨hx.1.conjTranspose_mul_mul_same _, ?_⟩
    unfold W
    rw [change_basis]
    exact hx.2.conjTranspose_mul_mul_same _
  have he' : (Wᴴ * X * W) (0,0) (0,0) = 0 := by
    have h' : (Wᴴ * X * W) *ᵥ Pi.single (0,0) 1 = 0 := by
      rw [← mulVec_mulVec,mulVec_single_one,hc,← mulVec_mulVec,he,mulVec_zero]
    rw [mulVec_single_one] at h'
    exact congrFun h' (0,0)
  let V := A⁻¹ ⊗ₖ B⁻¹
  have hv : W*V = 1 := by
    unfold W V
    rw [← Matrix.mul_kronecker_mul,Matrix.mul_nonsing_inv _ (frame_unit ha),
      Matrix.mul_nonsing_inv _ (frame_unit hb)]
    simp
  have hw := (corner hz he').local (A⁻¹)ᴴ (B⁻¹)ᴴ
  rw [← Matrix.conjTranspose_kronecker,conjTranspose_conjTranspose] at hw
  change Separable (Vᴴ * (Wᴴ * X * W) * V) at hw
  rwa [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.conjTranspose_mul,hv,conjTranspose_one,
    Matrix.one_mul,Matrix.mul_assoc,hv,Matrix.mul_one] at hw

end
end Theory.PPT
