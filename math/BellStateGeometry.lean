import math.BellDistillation

/-!
# Positive matrices and finite convex approximations

Finite convex hulls can enclose a compact set of density matrices
while preserving a specified strict lower bound on joint expectations.
-/

namespace Theory.BellSigns
open Finset Matrix
open scoped Kronecker ComplexOrder MatrixOrder Topology
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

def states (I : Type) [Fintype I] : Set (Matrix I I ℂ) :=
  {A | A.PosSemidef ∧ A.trace = 1}

theorem trace_real {A : Matrix I I ℂ} (hA : A.PosSemidef) :
    A.trace = (A.trace.re : ℂ) :=
  (Complex.conj_eq_iff_re.mp (by rw [← Complex.star_def,← trace_conjTranspose,
    hA.isHermitian.eq])).symm

theorem trace_positive {A : Matrix I I ℂ} (hA : A.PosSemidef) (h : A ≠ 0) :
    0 < A.trace.re := by
  refine (Complex.nonneg_iff.mp hA.trace_nonneg).1.lt_of_ne ?_
  intro e
  exact h (hA.trace_eq_zero_iff.mp ((trace_real hA).trans (by rw [← e,Complex.ofReal_zero])))

theorem normalize {A : Matrix I I ℂ} (hA : A.PosSemidef) (h : A ≠ 0) :
    (A.trace.re)⁻¹ • A ∈ states I := by
  have ht := trace_positive hA h
  refine ⟨hA.smul (inv_nonneg.mpr ht.le),?_⟩
  rw [trace_smul,Complex.real_smul]
  convert inv_mul_cancel₀ (show (A.trace.re : ℂ) ≠ 0 by exact_mod_cast ht.ne') using 1
  simp only [Complex.ofReal_inv,← trace_real hA]

theorem states_convex (I : Type) [Fintype I] : Convex ℝ (states I) := by
  rintro A ⟨hA,eA⟩ B ⟨hB,eB⟩ a b ha hb h
  exact ⟨(hA.smul ha).add (hB.smul hb),by rw [trace_add,trace_smul,trace_smul,
    eA,eB,← add_smul,h,one_smul]⟩

open scoped Matrix.Norms.L2Operator in
theorem positive_closed (I : Type) [Fintype I] :
    IsClosed {A : Matrix I I ℂ | A.PosSemidef} := by
  classical
  simp only [← Matrix.nonneg_iff_posSemidef]
  exact isClosed_le (f := fun _ : Matrix I I ℂ => 0) continuous_const continuous_id

theorem trace_continuous (I : Type) [Fintype I] :
    Continuous (fun A : Matrix I I ℂ => A.trace) := by
  simp only [trace,diag_apply]
  fun_prop

open scoped Matrix.Norms.Elementwise in
theorem states_compact (I : Type) [Fintype I] : IsCompact (states I) := by
  have hc : IsClosed (states I) :=
    (positive_closed I).inter (isClosed_eq (trace_continuous I) continuous_const)
  apply (isCompact_closedBall (0 : Matrix I I ℂ) 1).of_isClosed_subset hc
  rintro A ⟨hp,he⟩
  rw [Metric.mem_closedBall,dist_zero_right,Matrix.norm_le_iff zero_le_one]
  intro i j
  have h := positive_size hp
  rw [he,Complex.one_re] at h
  have v : ‖A i j‖^2 ≤ mass (fun i : I × I => A i.1 i.2) :=
    single_le_sum (f := fun i : I × I => ‖A i.1 i.2‖^2) (fun _ _ => sq_nonneg _)
      (mem_univ (i,j))
  rw [← size_sq] at v
  exact (le_of_sq_le_sq v (size_nonneg _)).trans h

theorem trace_psd {A B : Matrix I I ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  classical
  obtain ⟨C,hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [Matrix.star_eq_conjTranspose] at hC
  rw [hC,← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc]
  exact (Complex.nonneg_iff.mp (hA.mul_mul_conjTranspose_same C).trace_nonneg).1

theorem trace_pd {A B : Matrix I I ℂ} (hA : A.PosDef) (hB : B.PosSemidef)
    (h : B ≠ 0) : 0 < (A * B).trace.re := by
  classical
  obtain ⟨C,hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [Matrix.star_eq_conjTranspose] at hC
  rw [hC,← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc]
  refine trace_positive (hA.posSemidef.mul_mul_conjTranspose_same C) ?_
  intro hz
  have hc : Cᴴ = 0 := by
    ext i j
    have hq : star (Cᴴ.col j) ⬝ᵥ (A *ᵥ Cᴴ.col j) = 0 := by
      have he := congrArg (fun M : Matrix I I ℂ => M j j) hz
      rw [Matrix.mul_assoc] at he
      simpa [Matrix.mul_apply,dotProduct,mulVec,col] using he
    by_contra hij
    exact (hA.re_dotProduct_pos (x := Cᴴ.col j) (by
      intro eq
      exact hij (congrFun eq i))).ne' (by rw [hq]; rfl)
  exact h (by rw [hC,hc,Matrix.zero_mul])

def expectPair (R : Matrix (I × J) (I × J) ℂ) (A : Matrix I I ℂ) (B : Matrix J J ℂ) : ℝ :=
  (R * (A ⊗ₖ B)).trace.re

theorem expect_continuous (R : Matrix (I × J) (I × J) ℂ) :
    Continuous (fun w : Matrix I I ℂ × Matrix J J ℂ => expectPair R w.1 w.2) := by
  simp only [expectPair,trace,diag_apply,Matrix.mul_apply,kroneckerMap_apply]
  fun_prop

theorem finite_tube {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace F] {S : Set E} {T : Set F}
    (hS : IsCompact S) (hT : IsCompact T) (hc : Convex ℝ S)
    {f : E × F → ℝ} (hf : Continuous f) (h : ∀ A ∈ S, ∀ B ∈ T, 0 < f (A,B)) :
    ∃ u : Finset E, S ⊆ convexHull ℝ (u : Set E) ∧ ∀ A ∈ u, ∀ B ∈ T, 0 < f (A,B) := by
  let O := {w : E × F | 0 < f w}
  have ho : IsOpen O := isOpen_lt continuous_const hf
  have hm : S ×ˢ T ⊆ O := fun ⟨A,B⟩ h' => h A h'.1 B h'.2
  obtain ⟨s,t,hs,_,hs',ht',hsub⟩ := generalized_tube_lemma hS hT ho hm
  obtain ⟨u,hu,hu'⟩ := hc.exists_subset_interior_convexHull_finset_of_isCompact hS
    (hs.mem_nhdsSet.mpr hs')
  refine ⟨u,hu.trans interior_subset,fun A hA B hB => ?_⟩
  exact hsub (show (A,B) ∈ s ×ˢ t from
    ⟨hu' (subset_convexHull ℝ _ (show A ∈ (u : Set E) from hA)),ht' hB⟩)

open scoped Matrix.Norms.Elementwise in
theorem finite_enclosure {R : Matrix (I × J) (I × J) ℂ} (hR : R.PosDef) :
    ∃ u : Finset (Matrix I I ℂ), states I ⊆ convexHull ℝ (u : Set (Matrix I I ℂ)) ∧
      ∀ A ∈ u, ∀ B ∈ states J, 0 < expectPair R A B := by
  refine finite_tube (states_compact I) (states_compact J) (states_convex I)
    (expect_continuous R) ?_
  rintro A ⟨hA,eA⟩ B ⟨hB,eB⟩
  refine trace_pd hR (hA.kronecker hB) ?_
  intro h
  have he := congrArg Matrix.trace h
  rw [trace_kronecker,eA,eB,trace_zero,mul_one] at he
  exact one_ne_zero he

end
end Theory.BellSigns

/-!
# Compactness of finite-dimensional separable states

The number of product terms is uniformly bounded by Carathéodory's theorem.
-/

namespace Theory.BellSigns
open Finset Matrix
open scoped Kronecker ComplexOrder MatrixOrder Topology
noncomputable section

theorem hull_compact {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  classical
  let D := Module.finrank ℝ E + 1
  let u (k : ℕ) := {w : Fin k → ℝ | ∑ i, w i = 1} ∩ Set.pi Set.univ (fun _ => Set.Icc (0:ℝ) 1)
  let t (k : ℕ) := Set.pi (Set.univ : Set (Fin k)) (fun _ => s)
  let f (k : ℕ) (p : (Fin k → ℝ) × (Fin k → E)) := ∑ i, p.1 i • p.2 i
  have e : convexHull ℝ s = ⋃ k ∈ (range (D+1) : Finset ℕ), f k '' (u k ×ˢ t k) := by
    ext x
    simp only [Set.mem_iUnion,Set.mem_image,Set.mem_prod,mem_range,exists_prop]
    constructor
    · intro hx
      obtain ⟨ι,hι,z,w,hz,hi,hw,hw',he⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let e := (Fintype.equivFin ι).symm
      refine ⟨Fintype.card ι,Nat.lt_succ_of_le (hi.card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1)),
        ⟨fun i => w (e i),fun i => z (e i)⟩,⟨⟨(e.sum_comp _).trans hw',?_⟩,?_⟩,?_⟩
      · intro i _
        refine ⟨(hw _).le,?_⟩
        exact (single_le_sum (f := w) (fun k _ => (hw k).le) (mem_univ (e i))).trans_eq hw'
      · exact fun i _ => hz ⟨e i,rfl⟩
      · exact (e.sum_comp (fun i => w i • z i)).trans he
    · rintro ⟨k,_,⟨w,z⟩,⟨⟨hw,hp⟩,hz⟩,he⟩
      exact mem_convexHull_of_exists_fintype w z (fun i => (hp i (Set.mem_univ i)).1) hw
        (fun i => hz i (Set.mem_univ i)) he
  rw [e]
  apply Set.Finite.isCompact_biUnion (finite_toSet _)
  intro k _
  have hu : IsCompact (u k) :=
    IsCompact.inter_left (isCompact_univ_pi (fun _ => isCompact_Icc))
      (isClosed_eq (by fun_prop) continuous_const)
  have ht : IsCompact (t k) := isCompact_univ_pi (fun _ => hs)
  exact (hu.prod ht).image (by unfold f; fun_prop)

end
end Theory.BellSigns

namespace Theory.BellSigns
open Finset Matrix
open scoped Kronecker ComplexOrder MatrixOrder Topology
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

/-- Allow zero to avoid any restriction on the dimensions. The trace-one
slice is precisely the set of separable density matrices. -/
def atoms (I J : Type) [Fintype I] [Fintype J] : Set (Matrix (I × J) (I × J) ℂ) :=
  insert 0 ((fun p : Matrix I I ℂ × Matrix J J ℂ => p.1 ⊗ₖ p.2) '' (states I ×ˢ states J))

open scoped Matrix.Norms.Elementwise in
theorem compact_products (I J : Type) [Fintype I] [Fintype J] :
    IsCompact (convexHull ℝ (atoms I J)) := by
  apply hull_compact
  apply IsCompact.insert
  apply ((states_compact I).prod (states_compact J)).image
  apply continuous_matrix
  intro i j
  simp only [kroneckerMap_apply]
  fun_prop

theorem atom_rescale {A : Matrix I I ℂ} {B : Matrix J J ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : ∃ Z ∈ atoms I J, (A ⊗ₖ B).trace.re • Z = A ⊗ₖ B := by
  by_cases ha : A = 0
  · exact ⟨0,Set.mem_insert _ _,by simp [ha]⟩
  by_cases hb : B = 0
  · exact ⟨0,Set.mem_insert _ _,by simp [hb]⟩
  refine ⟨_,Set.mem_insert_of_mem _ ⟨⟨_,_⟩,⟨normalize hA ha,normalize hB hb⟩,rfl⟩,?_⟩
  change (A ⊗ₖ B).trace.re • (((A.trace.re)⁻¹ • A) ⊗ₖ ((B.trace.re)⁻¹ • B)) = _
  have hp : (A ⊗ₖ B).trace.re = A.trace.re * B.trace.re := by
    rw [trace_kronecker,Complex.mul_re,← (Complex.nonneg_iff.mp hA.trace_nonneg).2,
      zero_mul,sub_zero]
  rw [hp,smul_kronecker,kronecker_smul,smul_smul,smul_smul,mul_assoc _ (A.trace.re)⁻¹,← mul_inv,
    mul_inv_cancel₀ (mul_pos (trace_positive hA ha) (trace_positive hB hb)).ne',one_smul]

theorem sum_mem_products {κ : Type} [Fintype κ] (A : κ → Matrix I I ℂ)
    (B : κ → Matrix J J ℂ) (hA : ∀ i, (A i).PosSemidef) (hB : ∀ i, (B i).PosSemidef)
    (ht : (∑ i, A i ⊗ₖ B i).trace = 1) :
    (∑ i, A i ⊗ₖ B i) ∈ convexHull ℝ (atoms I J) := by
  choose Z hZ e using fun i => atom_rescale (hA i) (hB i)
  refine mem_convexHull_of_exists_fintype (fun i => (A i ⊗ₖ B i).trace.re) Z
    (fun i => (Complex.nonneg_iff.mp ((hA i).kronecker (hB i)).trace_nonneg).1) ?_ hZ ?_
  · rw [← Complex.re_sum,← trace_sum,ht,Complex.one_re]
  · exact sum_congr rfl fun i _ => e i

end
end Theory.BellSigns
