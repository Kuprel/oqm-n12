import math.PPTFaces

/-!
# A common direction when both ranks are at least three

Two three-dimensional compressions provide eighteen complex parameters.
Matching their images under partial transposition and fixing the trace
cost at most seventeen linear constraints.
-/
namespace Theory.PPT
open Matrix Module WernerPair NoisyBell Locc
open scoped ComplexOrder MatrixOrder Kronecker
noncomputable section
abbrev Col := Matrix Idx (Fin 3) ℂ
abbrev Tri := Matrix (Fin 3) (Fin 3) ℂ

theorem columns {X : Pair} (h : dimNull X ≤ 1) :
    ∃ (B : Col) (L : Matrix (Fin 3) Idx ℂ), L*(X*B) = 1 := by
  have hd : 3 ≤ finrank ℂ (LinearMap.range (Matrix.toLin' X)) := by
    have := rank_null X
    omega
  obtain ⟨f,hf⟩ := exists_linearIndependent_of_le_finrank hd
  choose v hv using fun i => (f i).property
  let B : Col := Matrix.of fun i j => v j i
  have hc : (X * B).col = (LinearMap.range (Matrix.toLin' X)).subtype ∘ f := by
    funext j
    exact hv j
  have hi : Function.Injective (Matrix.toLin' (X*B)) := by
    change Function.Injective (X*B).mulVec
    rw [Matrix.mulVec_injective_iff,hc]
    exact hf.map' _ (Submodule.ker_subtype _)
  obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨B,Matrix.toLin'.symm L,Matrix.toLin'.injective ?_⟩
  rw [Matrix.toLin'_mul,LinearEquiv.apply_symm_apply,Matrix.toLin'_one,hL]

def lift (A : Col) (U : Tri) : Pair := A * U * Aᴴ

theorem lift_zero {A : Col} {L : Matrix (Fin 3) Idx ℂ} (h : L*A = 1)
    {U : Tri} (hu : lift A U = 0) : U = 0 := by
  have he := congrArg (fun T : Pair => L*T*Lᴴ) hu
  have ht : Aᴴ * Lᴴ = 1 := by rw [← conjTranspose_mul,h,conjTranspose_one]
  dsimp only [lift] at he
  rwa [← Matrix.mul_assoc,← Matrix.mul_assoc,h,Matrix.one_mul,Matrix.mul_assoc,
    ht,Matrix.mul_one,Matrix.mul_zero,Matrix.zero_mul] at he

def constraints (A B : Col) : (Tri × Tri) →ₗ[ℂ] (Pair × ℂ) where
  toFun U := (pt (lift A U.1) - lift B U.2, (lift A U.1).trace)
  map_add' U V := by
    simp only [Prod.fst_add,Prod.snd_add,lift,Matrix.mul_add,Matrix.add_mul,pt_add,trace_add]
    exact Prod.ext (by dsimp; abel) rfl
  map_smul' c U := by
    simp [lift,Matrix.mul_smul,Matrix.smul_mul,smul_sub]

theorem nontrivial (A B : Col) :
    ∃ U : Tri × Tri, U ≠ 0 ∧ pt (lift A U.1) = lift B U.2 ∧ (lift A U.1).trace = 0 := by
  have hn : LinearMap.ker (constraints A B) ≠ ⊥ := by
    intro h
    have hw := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h)
    norm_num [finrank_prod,finrank_matrix,Tri,Pair,Idx] at hw
  obtain ⟨U,hu,hn'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  change (pt (lift A U.1) - lift B U.2, (lift A U.1).trace) = (0,0) at hu
  exact ⟨U, hn',sub_eq_zero.mp (congrArg Prod.fst hu),congrArg Prod.snd hu⟩

def herm (c : ℂ) (X : Pair) := c • X + (c • X)ᴴ

theorem herm_nonzero {Y : Pair} (hy : Y ≠ 0) : ∃ c, herm c Y ≠ 0 := by
  by_contra! h
  have he : Yᴴ = -Y := eq_neg_of_add_eq_zero_left (by simpa [herm,add_comm] using h 1)
  have hi := h Complex.I
  rw [herm,conjTranspose_smul,he,Complex.star_def,Complex.conj_I,neg_smul,smul_neg,
    neg_neg,← add_smul] at hi
  exact (smul_ne_zero (by intro h'; have := congrArg Complex.im h'; simp at this) hy) hi

theorem support_lift {X : Pair} (hx : X.IsHermitian) (c : ℂ) (B : Col) (U : Tri) :
    Supported X (herm c (lift (X*B) U)) := by
  let T := c • (B*U*Bᴴ)
  have he : c • lift (X*B) U = X*T*X := by
    simp only [T,lift,conjTranspose_mul,hx.eq,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
  refine ⟨T+Tᴴ,by simp [Matrix.IsHermitian,add_comm],?_⟩
  rw [herm,he,conjTranspose_mul,conjTranspose_mul,hx.eq,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_assoc X Tᴴ X]

theorem direction {X : Pair} (hx : Both X) (h : dimNull X ≤ 1) (g : dimNull (pt X) ≤ 1) :
    ∃ Y : Pair, Y ≠ 0 ∧ Y.trace = 0 ∧ Supported X Y ∧ Supported (pt X) (pt Y) := by
  obtain ⟨A,L,ha⟩ := columns h
  obtain ⟨B,M,hb⟩ := columns g
  obtain ⟨U,hu,he,ht⟩ := nontrivial (X*A) (pt X*B)
  have hn : lift (X*A) U.1 ≠ 0 := by
    intro hz
    have hy : lift (pt X*B) U.2 = 0 := by rw [← he,hz]; rfl
    exact hu (Prod.ext (lift_zero ha hz) (lift_zero hb hy))
  obtain ⟨c,hc⟩ := herm_nonzero hn
  refine ⟨_,hc,?_,support_lift hx.1.isHermitian c A U.1,?_⟩
  · simp [herm,trace_conjTranspose,ht]
  · rw [herm,pt_add,pt_adjoint,pt_smul',he]
    exact support_lift hx.2.isHermitian c B U.2

end
end Theory.PPT
