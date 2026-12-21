import math.BellManyCopies
import math.BellErasurePowers

/-!
# What remains of U9 and an obstruction to any fixed copy bound

All statements in this file use the finite POVMs, deterministic local
tables, tensor powers, and separability predicate of the project.
-/

namespace Theory.BellSigns
open Finset Matrix UnsolvedTargets
open scoped Kronecker ComplexOrder MatrixOrder
noncomputable section

variable {m n k : ℕ}

theorem shared_iff_localTable {X Y A B : ℕ} {p : Fin X → Fin Y → Fin A → Fin B → ℝ} :
    Shared p ↔ localTable p := by
  constructor
  · rintro ⟨K,hK,w,f,g,hw,hs,he⟩
    let e := (Fintype.equivFin K).symm
    refine ⟨Fintype.card K,w ∘ e,f ∘ e,g ∘ e,fun i => hw _,(e.sum_comp w).trans hs,?_⟩
    intro x y a b
    exact (he x y a b).trans (e.sum_comp
      (fun i => if f i x = a ∧ g i y = b then w i else 0)).symm
  · rintro ⟨N,w,f,g,hw,hs,he⟩
    exact ⟨Fin N,inferInstance,w,f,g,hw,hs,he⟩

/-- Locality at exactly k copies, with the same quantifiers as in U9. -/
def LocalAt (ρ : Mat (Fin m × Fin n)) (k : ℕ) : Prop :=
  ∀ X Y A B : ℕ, 0 < X → 0 < Y →
    ∀ E : Fin X → Fin A → Mat (Fin k → Fin m),
    ∀ F : Fin Y → Fin B → Mat (Fin k → Fin n),
      (∀ x, povm (E x)) → (∀ y, povm (F y)) →
      localTable (fun x y a b => ((copies ρ k * (E x a ⊗ₖ F y b)).trace).re)

theorem localAt_iff {ρ : Mat (Fin m × Fin n)} : LocalAt ρ k ↔ Local (pile k ρ) := by
  constructor
  · exact fun h X Y A B hx hy E F he hf =>
      shared_iff_localTable.mpr (h X Y A B hx hy E F he hf)
  · exact fun h X Y A B hx hy E F he hf =>
      shared_iff_localTable.mp (h X Y A B hx hy E F he hf)

theorem failure_iff {ρ : Mat (Fin m × Fin n)} :
    ¬Conclusion ρ ↔ ∀ k, 0 < k → LocalAt ρ k := by
  constructor
  · intro h k hk X Y A B hx hy E F he hf
    by_contra hn
    exact h ⟨k,X,Y,A,B,hk,hx,hy,E,F,he,hf,hn⟩
  · rintro h ⟨k,X,Y,A,B,hk,hx,hy,E,F,he,hf,hn⟩
    exact hn (h k hk X Y A B hx hy E F he hf)

theorem separable_iff_hull {ρ : Mat (Fin m × Fin n)} (ht : ρ.trace = 1) :
    Locc.Separable ρ ↔ ρ ∈ convexHull ℝ (atoms (Fin m) (Fin n)) := by
  constructor
  · rintro ⟨K,hK,A,B,hA,hB,e⟩
    rw [e] at ht ⊢
    exact sum_mem_products A B hA hB ht
  · have h : Convex ℝ {R : Mat (Fin m × Fin n) | Locc.Separable R} := by
      intro A hA B hB a b ha hb _
      have hs := (Locc.Separable.smul hA ha).add (Locc.Separable.smul hB hb)
      rw [Complex.coe_smul,Complex.coe_smul] at hs
      exact hs
    refine fun hx => convexHull_min ?_ h hx
    rintro R (rfl | ⟨⟨A,B⟩,⟨⟨hA,_⟩,hB,_⟩,rfl⟩)
    · exact Locc.Separable.zero
    · exact Locc.separable_product hA hB

theorem counterexample_full_rank {ρ : Mat (Fin m × Fin n)} (hd : density ρ)
    (he : ¬Locc.Separable ρ) (hn : ¬Conclusion ρ) :
    ∃ S : Mat (Fin m × Fin n), density S ∧ S.PosDef ∧ ¬Locc.Separable S ∧ ¬Conclusion S := by
  have hc : Nonempty (Fin m × Fin n) := by
    by_contra h
    let _ := not_nonempty_iff.mp h
    have : ρ.trace = 0 := by simp [trace]
    exact one_ne_zero (hd.2.symm.trans this)
  obtain ⟨i,j⟩ := hc.some
  let _ : NeZero m := ⟨(Nat.zero_le i.val |>.trans_lt i.isLt).ne'⟩
  let _ : NeZero n := ⟨(Nat.zero_le j.val |>.trans_lt j.isLt).ne'⟩
  obtain ⟨S,hp,ht,hs,hl⟩ := full_counterexample hd.1 hd.2
    (fun h => he ((separable_iff_hull hd.2).mpr h))
    (fun k hk => localAt_iff.mp (failure_iff.mp hn k hk))
  exact ⟨S,⟨hp.posSemidef,ht⟩,hp,fun h => hs ((separable_iff_hull ht).mp h),
    failure_iff.mpr (fun k hk => localAt_iff.mpr (hl k hk))⟩

/-- A counterexample, if one exists, can be chosen positive definite in
the original dimensions. It must also evade both sufficient tests. -/
theorem manyCopyNonlocality_iff_full_rank :
    manyCopyNonlocality ↔
      ∀ m n : ℕ, ∀ ρ : Mat (Fin m × Fin n), density ρ → ρ.PosDef → ¬Locc.Separable ρ →
        ¬Distillable ρ → ¬Gain ρ → Conclusion ρ := by
  constructor
  · exact fun h m n ρ hd _ he _ _ => h m n ρ hd he
  · intro h m n ρ hd he
    by_contra hn
    obtain ⟨S,hs,hp,hu,hno⟩ := counterexample_full_rank hd he hn
    exact hno (h m n S hs hp hu
      (fun h => hno (manyCopyNonlocality_of_distillable hs h))
      (fun h => hno (manyCopyNonlocality_of_gain hs h)))

end
end Theory.BellSigns

namespace Theory.BellSigns
open Finset Matrix Filter UnsolvedTargets
open scoped Kronecker ComplexOrder MatrixOrder Topology
noncomputable section

variable {m n : ℕ}

/-- Local rectangular compression preserves separability, even when its
trace is small. This statement alone is not a Bell experiment. -/
theorem separable_compress {I J : Type} [Finite I] [Finite J] {R : Mat (Fin m × Fin n)}
    (hs : Locc.Separable R) (A : Matrix I (Fin m) ℂ) (B : Matrix J (Fin n) ℂ) :
    Locc.Separable (compress R A B) := by
  classical
  obtain ⟨K,hK,P,Q,hP,hQ,e⟩ := hs
  refine ⟨K,hK,fun i => A * P i * Aᴴ,fun i => B * Q i * Bᴴ,
    fun i => (hP i).mul_mul_conjTranspose_same _,fun i => (hQ i).mul_mul_conjTranspose_same _,?_⟩
  simp only [compress,e,Matrix.mul_sum,Matrix.sum_mul,mul_kronecker_mul,conjTranspose_kronecker]

theorem erasure_entangled [NeZero n] {R : Mat (Fin m × Fin n)}
    (h : ¬Locc.Separable R) {r : ℝ} (hr : 0 < r) :
    ¬Locc.Separable (Erasure.state R r) := by
  intro he
  have hs := separable_compress he (Erasure.dropFlag m) (1 : Mat (Fin n))
  rw [Erasure.recover] at hs
  have hp : 0 < Erasure.weight (Fin n) r * r^2 :=
    mul_pos (Erasure.weight_pos r) (pow_pos hr 2)
  have hn : ((Erasure.weight (Fin n) r * r^2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hx := hs.smul (inv_pos.mpr hp).le
  rw [Complex.ofReal_inv,smul_smul,inv_mul_cancel₀ hn,one_smul] at hx
  exact h hx

theorem ppt_not_distillable {R : Mat (Fin m × Fin n)} (h : (partialB R).PosSemidef) :
    ¬Distillable R := by
  rintro ⟨k,_,z,_,hz⟩
  have he : partialB (copies R k) = pile k (partialB R) := rfl
  rw [he] at hz
  exact hz.not_ge (Complex.nonneg_iff.mp ((pile_psd h k).dotProduct_mulVec_nonneg z)).1

/-- The same family is local for every experiment through N copies and
violates some Bell inequality at a larger finite number of copies. -/
theorem delayed_nonlocality [NeZero n] {R : Mat (Fin m × Fin n)}
    (hp : R.PosDef) (ht : R.trace = 1) (hpt : (partialB R).PosDef)
    {T : Fin m × Fin m → Fin n × Fin n → ℂ} (hc : Contractive T)
    (hs : 1 < ‖pairing T (align R)‖) (N : ℕ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, let ρ := Erasure.state R r
      density ρ ∧ ρ.PosDef ∧ (partialB ρ).PosDef ∧ ¬Locc.Separable ρ ∧ ¬Distillable ρ ∧
        (∀ k ≤ N, LocalAt ρ k) ∧ Conclusion ρ := by
  have he := entangled_of_score (ρ := R) ⟨hp.posSemidef,ht⟩ hc hs
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  filter_upwards [Erasure.early_local hp ht N,hr] with r hl hr'
  have hd := Erasure.state_pd hp hr'
  have hj : (partialB (Erasure.state R r)).PosDef := by
    rw [Erasure.state_pt]
    exact Erasure.state_pd hpt hr'
  exact ⟨⟨hd.posSemidef,Erasure.state_trace ht r⟩,hd,hj,erasure_entangled he hr',
    ppt_not_distillable hj.posSemidef,fun k hk => localAt_iff.mpr (hl k hk),
    (Erasure.late_nonlocal hp ht hc hs hr').conclusion⟩

/-- No dimension-only upper bound on the first violating copy number is
possible, even for strictly PPT, full-rank states in dimensions 4 by 3. -/
theorem ppt_no_uniform_copy_bound (N : ℕ) :
    ∃ ρ : Mat (Fin 4 × Fin 3), density ρ ∧ ρ.PosDef ∧ (partialB ρ).PosDef ∧
      ¬Locc.Separable ρ ∧ ¬Distillable ρ ∧ (∀ k ≤ N, LocalAt ρ k) ∧ Conclusion ρ := by
  obtain ⟨hp,hpt⟩ := Qutrit.positive (t := 3) (by norm_num)
  obtain ⟨r,hr⟩ := (delayed_nonlocality hp (Qutrit.normalized (by norm_num)) hpt
    Qutrit.certificate (Qutrit.strict (by norm_num)) N).exists
  exact ⟨Erasure.state (Qutrit.state 3) r,hr⟩

end
end Theory.BellSigns
