import math.BellCompression

/-!
# A negative rank-two test suffices

The partial transpose is evaluated on vectors with at most two product
summands. This is the usual finite-copy distillation test. We implement
it by a signed permutation of the four matrix entries of a qubit.
-/

namespace Theory.BellSigns
open Finset Matrix
open scoped BigOperators ComplexConjugate Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {I J : Type}

def partialB (R : Matrix (I × J) (I × J) ℂ) : Matrix (I × J) (I × J) ℂ :=
  Matrix.of fun i j => R (i.1,j.2) (j.1,i.2)

def twoRows (A : Matrix (Fin 2) I ℂ) (B : Matrix (Fin 2) J ℂ) (i : I × J) :=
  ∑ r, star (A r i.1) * B r i.2

abbrev Bits2 := Fin 2 × Fin 2

def swapSum (σ : Matrix Bits2 Bits2 ℂ) : ℂ := ∑ r, ∑ s, σ (r,s) (s,r)

def swapTest (a b : Bits2) : ℂ :=
  if a.1 ≠ b.1 ∧ a.2 ≠ b.2 then (if a.1 = a.2 then 1 else -1) else 0

theorem swap_contract : Contractive swapTest := by
  intro v
  simp [mass,swapTest,Fintype.sum_prod_type,Fin.sum_univ_two]
  exact le_of_eq (by ring)

theorem swap_eval (σ : Matrix Bits2 Bits2 ℂ) :
    pairing swapTest (align σ) = σ.trace - swapSum σ := by
  simp [pairing,swapTest,align,trace,swapSum,Fintype.sum_prod_type,Fin.sum_univ_two]
  ring

variable [Fintype I] [Fintype J]

theorem negative_swap {σ : Matrix Bits2 Bits2 ℂ} (hσ : σ.PosSemidef)
    (h : (swapSum σ).re < 0) :
    ∃ v : ℝ, 0 < v ∧ σ.trace = (v:ℂ) ∧ v < ‖pairing swapTest (align σ)‖ := by
  have hh : (σ.trace.re : ℂ) = σ.trace :=
    Complex.conj_eq_iff_re.mp (by rw [← Complex.star_def,← trace_conjTranspose,hσ.isHermitian.eq])
  have h0 : 0 ≤ σ.trace.re := (Complex.nonneg_iff.mp hσ.trace_nonneg).1
  refine ⟨σ.trace.re,?_,hh.symm,?_⟩
  · refine h0.lt_of_ne ?_
    intro he
    have hz := hσ.trace_eq_zero_iff.mp (by rw [← hh,← he,Complex.ofReal_zero])
    simp [hz,swapSum] at h
  · rw [swap_eval]
    refine lt_of_lt_of_le ?_ (Complex.re_le_norm _)
    rw [Complex.sub_re]
    linarith

private def switchPairs (I J : Type) : Equiv.Perm ((I × J) × (I × J)) where
  toFun x := ((x.1.1,x.2.2),(x.2.1,x.1.2))
  invFun x := ((x.1.1,x.2.2),(x.2.1,x.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem swap_quadratic (R : Matrix (I × J) (I × J) ℂ)
    (A : Matrix (Fin 2) I ℂ) (B : Matrix (Fin 2) J ℂ) :
    swapSum (compress R A B) = star (twoRows A B) ⬝ᵥ (partialB R *ᵥ twoRows A B) := by
  let g (x : (I × J) × (I × J)) (rs : Bits2) :=
    (A rs.1 x.1.1 * B rs.2 x.1.2) * R x.1 x.2 *
      star (A rs.2 x.2.1 * B rs.1 x.2.2)
  calc
    _ = ∑ rs, ∑ x, g x rs := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
      rw [Fintype.sum_prod_type]
      simp only [compress,Matrix.mul_apply,conjTranspose_apply,kroneckerMap_apply,
        sum_mul,g]
      rw [sum_comm]
    _ = ∑ x, ∑ rs, g x rs := sum_comm
    _ = ∑ (x : (I × J) × (I × J)), star (twoRows A B x.1) *
          (partialB R x.1 x.2 * twoRows A B x.2) := by
      symm
      refine Fintype.sum_equiv (switchPairs I J) _ _ fun x => ?_
      simp only [twoRows,star_sum,star_mul,star_star,mul_sum,sum_mul,
        partialB,of_apply,g,switchPairs,Equiv.coe_fn_mk,Fintype.sum_prod_type]
      rw [sum_comm]
      refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
      ring
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [dotProduct,mulVec,Pi.star_apply,mul_sum]

variable [DecidableEq I] [DecidableEq J]

theorem pile_psd {R : Matrix (I × J) (I × J) ℂ} (h : R.PosSemidef) (b : ℕ) :
    (pile b R).PosSemidef := by
  obtain ⟨D,hD⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  rw [Matrix.star_eq_conjTranspose] at hD
  rw [hD,pile_mul,pile_star]
  exact posSemidef_conjTranspose_mul_self _

theorem two_rows_test {R : Matrix (I × J) (I × J) ℂ} (h : R.PosSemidef)
    (A : Matrix (Fin 2) I ℂ) (B : Matrix (Fin 2) J ℂ)
    (hn : (star (twoRows A B) ⬝ᵥ (partialB R *ᵥ twoRows A B)).re < 0) :
    Detected R := by
  rw [← swap_quadratic] at hn
  obtain ⟨v,hv,hs,hu⟩ := negative_swap (h.mul_mul_conjTranspose_same (A ⊗ₖ B)) hn
  exact compressed_test h.isHermitian A B swap_contract hv hs hu

theorem rank_two_test {R : Matrix (I × J) (I × J) ℂ} (h : R.PosSemidef)
    (z : I × J → ℂ) (hr : ∃ a a' : I → ℂ, ∃ b b' : J → ℂ,
      ∀ i j, z (i,j) = a i * b j + a' i * b' j)
    (hn : (star z ⬝ᵥ (partialB R *ᵥ z)).re < 0) : Detected R := by
  obtain ⟨a,a',b,b',e⟩ := hr
  let A := Matrix.of ![star a,star a']
  let B := Matrix.of ![b,b']
  have he : z = twoRows A B := by
    funext ⟨i,j⟩
    simp [e,twoRows,A,B,Fin.sum_univ_two]
  rw [he] at hn
  exact two_rows_test h A B hn

/-- The test acts on b copies. The Bell experiment may use additional copies
to overcome an arbitrarily small but strict negative value. -/
theorem distillation_test {R : Matrix (I × J) (I × J) ℂ} (h : R.PosSemidef)
    {b : ℕ} (hb : 0 < b) (z : (Fin b → I) × (Fin b → J) → ℂ)
    (hr : ∃ a a' : (Fin b → I) → ℂ, ∃ c c' : (Fin b → J) → ℂ,
      ∀ i j, z (i,j) = a i * c j + a' i * c' j)
    (hn : (star z ⬝ᵥ (partialB (pile b R) *ᵥ z)).re < 0) : Detected R :=
  (rank_two_test (pile_psd h b) z hr hn).blocks hb

/-- All negative-partial-transpose states with a qubit on Alice's side. -/
theorem qubit_test {R : Matrix (Fin 2 × J) (Fin 2 × J) ℂ}
    (h : R.PosSemidef) (hn : ¬(partialB R).PosSemidef) : Detected R := by
  have hh : (partialB R).IsHermitian :=
    IsHermitian.ext fun i j => h.isHermitian.apply (i.1,j.2) (j.1,i.2)
  by_contra hd
  apply hn
  apply posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨hh,fun z => Complex.nonneg_iff.mpr ⟨?_,(hh.im_star_dotProduct_mulVec_self z).symm⟩⟩
  by_contra! hz
  apply hd
  refine rank_two_test h z ⟨![1,0],![0,1],fun j => z (0,j),fun j => z (1,j),?_⟩ hz
  intro i j
  fin_cases i <;> simp

end
end Theory.BellSigns

/-!
# Full-rank PPT examples in local dimension three

Use the two-qutrit Horodecki family at parameter 4, mixed with white noise.
The diagonal matrix entries undergo a three-cycle in the test, while the
off-diagonal entries are fixed. The realignment score is strictly greater
than one for every t > 2 in the parametrization below.
-/

namespace Theory.BellSigns.Qutrit
open Finset Matrix
open scoped Kronecker ComplexOrder MatrixOrder
noncomputable section

abbrev D := Fin 3
abbrev Idx := D × D
abbrev Pair := Matrix Idx Idx ℂ

def cycle (a : Idx) : Idx := if a.1 = a.2 then (a.1+1,a.2+1) else a

def W (a b : Idx) : ℂ := if cycle a = b then 1 else 0

theorem certificate : Contractive W := by
  intro v
  let e : Equiv.Perm Idx := {
    toFun := cycle
    invFun := fun a => if a.1 = a.2 then (a.1-1,a.2-1) else a
    left_inv := by decide
    right_inv := by decide }
  simp only [mass,W,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  exact le_of_eq (Fintype.sum_equiv e _ _ fun _ => rfl)

def basis (i j : D) (p : Idx) : ℂ := if p = (i,j) then 1 else 0

def delta (p : Idx) : ℂ := if p.1 = p.2 then 1 else 0

def outer (u : Idx → ℂ) : Pair := vecMulVec u (star u)

theorem outer_pos (u : Idx → ℂ) : (outer u).PosSemidef := posSemidef_vecMulVec_self_star _

def base : Pair :=
  (2:ℂ) • outer delta +
    ∑ i : D, ((4:ℂ) • outer (basis i (i+1)) + outer (basis (i+1) i))

def crossed : Pair :=
  ∑ i : D, ((2:ℂ) • outer (basis i i) +
    outer (fun p => 2 * basis i (i+1) p + basis (i+1) i p))

theorem base_pos : base.PosSemidef := by
  have h2 : (0:ℂ) ≤ 2 := by norm_num
  have h4 : (0:ℂ) ≤ 4 := by norm_num
  exact ((outer_pos _).smul h2).add (posSemidef_sum _ fun i _ =>
    ((outer_pos _).smul h4).add (outer_pos _))

theorem crossed_pos : crossed.PosSemidef := by
  have h2 : (0:ℂ) ≤ 2 := by norm_num
  exact posSemidef_sum _ fun i _ => ((outer_pos _).smul h2).add (outer_pos _)

set_option maxHeartbeats 4000000 in
theorem base_pt : partialB base = crossed := by
  have h2 : (starRingEnd ℂ) 2 = 2 := by rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp (config := {decide := true}) [D,partialB,base,crossed,outer,vecMulVec,delta,basis,Fin.sum_univ_three,
      Matrix.sum_apply,Prod.mk.injEq,Fin.reduceFinMk,Fin.reduceAdd,h2] <;> norm_num

theorem trace_base : base.trace = 21 := by
  norm_num [base,outer,trace_add,trace_smul,trace_sum,trace_vecMulVec,dotProduct,
    Fintype.sum_prod_type,Fin.sum_univ_three,basis,delta,Fin.reduceAdd]

theorem score_base : pairing W (align base) = 24 := by
  have e : pairing W (align base) = ∑ i, align base i (cycle i) := by
    simp [pairing,W,ite_mul]
  rw [e,Fintype.sum_prod_type]
  simp (config := {decide := true}) [D,Fin.sum_univ_three,align,cycle,base,outer,delta,
    vecMulVec,basis,Fin.reduceAdd]
  norm_num

theorem score_identity : pairing W (align (1 : Pair)) = 3 := by
  have e : pairing W (align (1 : Pair)) = ∑ i, align (1 : Pair) i (cycle i) := by
    simp [pairing,W,ite_mul]
  rw [e,Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three]
  simp (config := {decide := true}) [align,cycle,Matrix.one_apply]
  norm_num

def state (t : ℝ) : Pair := (((9 + 21*t)⁻¹ : ℝ) : ℂ) • (1 + (t:ℂ) • base)

theorem state_pt (t : ℝ) :
    partialB (state t) = (((9 + 21*t)⁻¹ : ℝ) : ℂ) • (1 + (t:ℂ) • crossed) := by
  rw [← base_pt]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [state,partialB,Matrix.one_apply,eq_comm (a := d)]

theorem positive {t : ℝ} (ht : 0 ≤ t) :
    (state t).PosDef ∧ (partialB (state t)).PosDef := by
  have h : 0 < (((9 + 21*t)⁻¹ : ℝ) : ℂ) := Complex.zero_lt_real.mpr (by positivity)
  have h' : (0:ℂ) ≤ t := Complex.zero_le_real.mpr ht
  rw [state_pt,state]
  exact ⟨(PosDef.one.add_posSemidef (base_pos.smul h')).smul h,
    (PosDef.one.add_posSemidef (crossed_pos.smul h')).smul h⟩

theorem normalized {t : ℝ} (ht : 0 ≤ t) : (state t).trace = 1 := by
  have h : 0 < 9 + 21*t := by positivity
  rw [state,trace_smul,trace_add,trace_one,trace_smul,trace_base]
  simp only [smul_eq_mul,Fintype.card_prod,Fintype.card_fin]
  have hn : ((9 + 21*t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  push_cast at hn ⊢
  field_simp

theorem score (t : ℝ) :
    pairing W (align (state t)) = (((3 + 24*t)/(9 + 21*t) : ℝ) : ℂ) := by
  have e (A B : Pair) : pairing W (align (A+B)) = pairing W (align A) + pairing W (align B) := by
    simp only [pairing,align,Matrix.add_apply,mul_add,sum_add_distrib]
  rw [state,pairing_scale,e,pairing_scale,score_identity,score_base]
  push_cast
  ring

theorem strict {t : ℝ} (ht : 2 < t) : 1 < ‖pairing W (align (state t))‖ := by
  have h0 : 0 < t := by linarith
  rw [score,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
    lt_div_iff₀ (by positivity)]
  linarith

theorem detected {t : ℝ} (ht : 2 < t) : Detected (state t) := by
  have h0 : 0 ≤ t := by linarith
  exact direct_test (positive h0).1.posSemidef.isHermitian (normalized h0) certificate (strict ht)

end
end Theory.BellSigns.Qutrit

/-!
# Soundness of the realignment certificate

For every positive matrix the Euclidean norm of its entries is at most its
trace. This gives the separable bound without a singular value decomposition.
-/

namespace Theory.BellSigns
open Finset Matrix
open scoped BigOperators ComplexConjugate Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

theorem positive_size {A : Matrix I I ℂ} (ha : A.PosSemidef) :
    size (fun i : I × I => A i.1 i.2) ≤ A.trace.re := by
  classical
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  rw [Matrix.star_eq_conjTranspose] at hB
  let v (i : I) := fun k => B k i
  have h (i j : I) : ‖A i j‖^2 ≤ mass (v i) * mass (v j) := by
    have h0 := pow_le_pow_left₀ (norm_nonneg _) (cauchy (fun k => conj (v i k)) (v j)) 2
    rw [mul_pow,size_sq,size_sq] at h0
    simpa only [hB,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,v,mass,
      Complex.norm_conj] using h0
  have ht : A.trace = ((∑ i, mass (v i) : ℝ) : ℂ) := by
    simp only [hB,trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,
      Complex.conj_mul',Complex.ofReal_sum,Complex.ofReal_pow,mass,v]
  apply le_of_sq_le_sq _ (Complex.nonneg_iff.mp ha.trace_nonneg).1
  rw [size_sq,ht,Complex.ofReal_re,mass,Fintype.sum_prod_type,pow_two,sum_mul]
  apply sum_le_sum; intro i _
  rw [mul_sum]
  exact sum_le_sum fun j _ => h i j

theorem product_bound {T : I × I → J × J → ℂ} (ht : Contractive T)
    {A : Matrix I I ℂ} {B : Matrix J J ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    ‖pairing T (align (A ⊗ₖ B))‖ ≤ (A ⊗ₖ B).trace.re := by
  rw [trace_kronecker,Complex.mul_re,← (Complex.nonneg_iff.mp ha.trace_nonneg).2,
    zero_mul,sub_zero]
  exact (ht.bilinear (fun i => A i.1 i.2) (fun j => B j.1 j.2)).trans
    (mul_le_mul (positive_size ha) (positive_size hb) (size_nonneg _)
      (Complex.nonneg_iff.mp ha.trace_nonneg).1)

theorem separable_bound {T : I × I → J × J → ℂ} (ht : Contractive T)
    {κ : Type} [Fintype κ] (A : κ → Matrix I I ℂ) (B : κ → Matrix J J ℂ)
    (ha : ∀ i, (A i).PosSemidef) (hb : ∀ i, (B i).PosSemidef) :
    ‖pairing T (align (∑ i, A i ⊗ₖ B i))‖ ≤ (∑ i, A i ⊗ₖ B i).trace.re := by
  have eq : pairing T (align (∑ i, A i ⊗ₖ B i)) =
      ∑ i, pairing T (align (A i ⊗ₖ B i)) := by
    simp only [pairing,align,Matrix.sum_apply,mul_sum]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [eq,trace_sum,Complex.re_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => product_bound ht (ha i) (hb i))

end
end Theory.BellSigns
