import math.EntangledNumbers

/-!
# An entangled composition, part 5: the theorems

* `range_rows`: rows of the product terms of a separable matrix lie in its range;
* `link_not_separable`: `link opX opY` is not separable;
* `entangled_composition`: there are two linear maps with PPT Choi matrices whose composition has a
  Choi matrix that is not separable;
* `undetected_entangled`: there is an entangled state on `6 × 10`, positive definite with positive
  definite partial transpose, that does not satisfy the hypothesis `Gain` of Theorem A.

The use of a kernel between symmetric and exterior powers is taken from the counterexample to the
PPT-squared conjecture by OpenAI (2026). The maps and the proof here are different.
-/

namespace Theory.BellSigns.Entangled
open Finset Matrix Theory.BellSigns.Composition UnsolvedTargets
open scoped BigOperators ComplexConjugate Kronecker ComplexOrder MatrixOrder

/-- Rows of the product terms of a separable matrix lie in the span of its Kraus rows. -/
theorem range_rows {ρ κ : Type} [Fintype ρ] [Fintype κ] {m n : ℕ} (w : ρ → ℕ)
    (D : ρ → Fin m × Fin n → ℤ) (P : κ → Matrix (Fin m) (Fin m) ℂ)
    (Q : κ → Matrix (Fin n) (Fin n) ℂ)
    (hP : ∀ k, (P k).PosSemidef) (hQ : ∀ k, (Q k).PosSemidef)
    (h : gram w D = ∑ k, P k ⊗ₖ Q k) (k : κ) (p : Fin m) (q : Fin n) :
    ∃ y : ρ → ℂ, ∀ a b, P k p a * Q k q b = ∑ r, y r * (D r (a,b) : ℂ) := by
  classical
  let f (c : Fin m × Fin n → ℂ) : (Fin m × Fin n → ℂ) →ₗ[ℂ] ℂ := ∑ x, c x • LinearMap.proj x
  have fa (c v) : f c v = ∑ x, c x * v x := by simp [f,LinearMap.sum_apply]
  have key : f (fun x => P k p x.1 * Q k q x.2) ∈
      Submodule.span ℂ (Set.range fun r => f fun x => (D r x : ℂ)) := by
    refine mem_span_of_iInf_ker_le_ker fun v hv => ?_
    simp only [Submodule.mem_iInf,LinearMap.mem_ker,fa] at hv ⊢
    have z : gram w D *ᵥ v = 0 := by
      ext x
      simp only [Matrix.mulVec,dotProduct,gram,Pi.zero_apply]
      push_cast
      simp only [sum_mul]
      rw [sum_comm]
      refine sum_eq_zero fun r _ => ?_
      rw [show ∑ y, (w r:ℂ) * (D r x:ℂ) * (D r y:ℂ) * v y =
        (w r:ℂ) * (D r x:ℂ) * ∑ y, (D r y:ℂ) * v y by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring,
        hv r,mul_zero]
    have s : ∑ j, star v ⬝ᵥ ((P j ⊗ₖ Q j) *ᵥ v) = 0 := by
      rw [← dotProduct_sum,← Matrix.sum_mulVec,← h,z,dotProduct_zero]
    have pos (j) : (P j ⊗ₖ Q j).PosSemidef := (hP j).kronecker (hQ j)
    have zk := (sum_eq_zero_iff_of_nonneg fun j _ => (pos j).dotProduct_mulVec_nonneg v).mp s k
      (mem_univ k)
    have := congrFun ((pos k).dotProduct_mulVec_zero_iff v |>.mp zk) (p,q)
    simpa [Matrix.mulVec,dotProduct,Matrix.kroneckerMap_apply] using this
  obtain ⟨y,hy⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp key
  refine ⟨y,fun a b => ?_⟩
  have := congrArg (fun g => g (Pi.single (a,b) 1)) hy
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,fa,smul_eq_mul] at this
  simpa [Pi.single_apply] using this.symm

variable {K E : Type} [Fintype K] [DecidableEq K]

/-- The linear map with a given Choi matrix. -/
def ofChoi (X : Matrix (K × E) (K × E) ℂ) : Matrix K K ℂ →ₗ[ℂ] Matrix E E ℂ where
  toFun M := Matrix.of fun e f => ∑ a, ∑ b, M a b * X (a,e) (b,f)
  map_add' M N := by ext e f; simp [add_mul,sum_add_distrib]
  map_smul' c M := by ext e f; simp [mul_sum,mul_assoc]

theorem choi_ofChoi (X : Matrix (K × E) (K × E) ℂ) : choi (ofChoi X) = X := by
  ext x y
  change ∑ a, ∑ b, Matrix.single x.1 y.1 (1:ℂ) a b * X (a,x.2) (b,y.2) = _
  simp [Matrix.single_apply,ite_and]

theorem wts_ne {k : ℕ} (r : Fin k → Fin 6) : wts r ≠ 0 := by
  have : ∀ i, wt i ≠ 0 := by decide
  exact prod_ne_zero_iff.mpr fun t _ => this _

/-- A product of rows in the range of the composition vanishes at the monomial `x₀²`. -/
theorem first_entry (a : Fin 6 → ℂ) (b : Fin 10 → ℂ)
    (y : (Fin 2 → Fin 6) × (Fin 3 → Fin 6) → ℂ)
    (h : ∀ i j, a i * b j = ∑ r, y r * (tie r (i,j) : ℂ)) (ha : a 0 ≠ 0) : b = 0 := by
  obtain ⟨c,hc⟩ := tie_minor
  refine core minor minor_far minor_pts inverse minor_six a b (fun s => ∑ r, y r * (c r s:ℂ))
    (fun x => ?_) ha
  have e2 (i) : mon2 (fun j => (x j:ℂ)) i = ((mon2 x i : ℤ) : ℂ) :=
    (map_mon2 (Int.castRingHom ℂ) x i).symm
  have e3 (i) : mon3 (fun j => (x j:ℂ)) i = ((mon3 x i : ℤ) : ℂ) :=
    (map_mon3 (Int.castRingHom ℂ) x i).symm
  simp only [e2,e3]
  calc (∑ i, a i * ((mon2 x i : ℤ) : ℂ)) * (∑ j, b j * ((mon3 x j : ℤ) : ℂ))
      = ∑ i, ∑ j, ∑ r, y r * ((mon2 x i * mon3 x j * tie r (i,j) : ℤ) : ℂ) := by
        rw [sum_mul_sum]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [show a i * ((mon2 x i : ℤ) : ℂ) * (b j * ((mon3 x j : ℤ) : ℂ)) =
          (a i * b j) * (((mon2 x i : ℤ) : ℂ) * ((mon3 x j : ℤ) : ℂ)) by ring,h,sum_mul]
        refine sum_congr rfl fun r _ => ?_
        push_cast; ring
    _ = ∑ r, y r * ((∑ i, ∑ j, mon2 x i * mon3 x j * tie r (i,j) : ℤ) : ℂ) := by
        push_cast
        simp only [mul_sum]
        rw [sum_comm' (t' := univ) (s' := fun _ => univ) (by simp)]
        conv_lhs => enter [2,j]; rw [sum_comm]
        rw [sum_comm]
        exact sum_congr rfl fun r _ => sum_comm
    _ = ∑ s, (∑ r, y r * (c r s:ℂ)) * (minor x s : ℂ) := by
        simp only [hc,sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun r _ => ?_
        push_cast
        rw [mul_sum]
        exact sum_congr rfl fun s _ => by ring

/-- The composition is entangled. -/
theorem link_not_separable : ¬ Locc.Separable (link opX opY) := by
  rintro ⟨κ,_,P,Q,hP,hQ,h⟩
  rw [link_gram] at h
  have zero (k) (b : Fin 10) : P k 0 0 * Q k b b = 0 := by
    obtain ⟨y,hy⟩ := range_rows _ _ P Q hP hQ h k 0 b
    by_cases ha : P k 0 0 = 0
    · rw [ha,zero_mul]
    · rw [congrFun (first_entry _ _ y hy ha) b]; simp
  have diag (b : Fin 10) (r) : tie r (0,b) = 0 := by
    have e := congrFun (congrFun h (0,b)) (0,b)
    rw [Matrix.sum_apply,sum_eq_zero fun k _ => by
      rw [Matrix.kroneckerMap_apply]; exact zero k b] at e
    have e' := (sum_eq_zero_iff_of_nonneg fun r _ => by
      rw [mul_assoc]; exact mul_nonneg (Int.natCast_nonneg _) (mul_self_nonneg _)).mp
        (Int.cast_eq_zero.mp e) r (mem_univ r)
    simpa [wts_ne] using e'
  refine witness (sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_)
  by_cases ha : a = 0
  · rw [ha,diag,mul_zero]
  · have : ∀ a : Fin 6, a ≠ 0 → mon2 (![1,0,0] : Fin 3 → ℤ) a = 0 := by decide
    rw [this a ha,zero_mul,zero_mul]

/-- Two linear maps with PPT Choi matrices whose composition is not entanglement breaking. -/
theorem entangled_composition : ∃ (F : Mat (Fin 6) →ₗ[ℂ] Matrix Mid Mid ℂ)
    (G : Matrix Mid Mid ℂ →ₗ[ℂ] Mat (Fin 10)), PPT (choi F) ∧ PPT (choi G) ∧
      ¬ Locc.Separable (choi fun X => G (F X)) := by
  refine ⟨ofChoi opX,ofChoi (swapped opY),?_,?_,?_⟩
  · rw [choi_ofChoi]; exact opX_ppt
  · rw [choi_ofChoi]; exact swapped_ppt opY_ppt
  · rw [choi_comp,choi_ofChoi,choi_ofChoi]
    exact link_not_separable

/-- Theorem A misses an entangled state of full rank with positive definite partial transpose. -/
theorem undetected_entangled : ∃ ρ : Mat (Fin 6 × Fin 10), density ρ ∧ ρ.PosDef ∧
    (partialB ρ).PosDef ∧ ¬ Locc.Separable ρ ∧ ¬ Gain ρ := by
  obtain ⟨F,G,hF,hG,h⟩ := entangled_composition
  exact undetected_full_rank hF hG h

end Theory.BellSigns.Entangled
