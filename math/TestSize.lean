import math.TestGap

/-!
# How small the losing probability of a test can be

* `passes_size`: if a state on `ℂ^m ⊗ ℂ^n` loses some test with probability at most `δ`, and every
  separable state loses it with probability at least `1 - δ`, then `δ` is at least `1/(m+1)` and at
  least `1/(n+1)`;
* `manyCopyNonlocality_iff_slow`: N12 is equivalent to a version of Huff's criterion that tolerates
  a losing probability `δ d` in dimension `d`, if `δ d` decreases more slowly than every power of `d`.
-/

namespace Theory.BellSigns.TestGap
open Finset Matrix UnsolvedTargets Filter
open scoped Kronecker ComplexOrder MatrixOrder
noncomputable section
set_option linter.unusedSectionVars false

variable {I J K A B : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A] [Fintype B]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-- The pinching inequality. -/
theorem pinch {R : Matrix I I ℂ} (hR : R.PosSemidef) {Q : K → Matrix I I ℂ}
    (hQ : ∀ i, (Q i)ᴴ = Q i) (h1 : ∑ i, Q i = 1) :
    ((Fintype.card K : ℂ) • ∑ i, Q i * R * Q i - R).PosSemidef := by
  have e : (Fintype.card K : ℂ) • ∑ i, Q i * R * Q i - R =
      (2⁻¹ : ℂ) • ∑ i, ∑ j, (Q i - Q j) * R * (Q i - Q j)ᴴ := by
    have a : ∑ i, ∑ j, Q i * R * Q j = R := by
      simp only [← Matrix.mul_sum,h1,Matrix.mul_one,← Matrix.sum_mul,Matrix.one_mul]
    have b : ∑ i, ∑ j, Q j * R * Q i = R := by rw [sum_comm]; exact a
    simp only [conjTranspose_sub,hQ,Matrix.sub_mul,Matrix.mul_sub,sum_sub_distrib,a,b,sum_const,
      card_univ,← smul_sum]
    simp only [← Nat.cast_smul_eq_nsmul ℂ]
    module
  rw [e]
  refine PosSemidef.smul (posSemidef_sum _ fun i _ => posSemidef_sum _ fun j _ =>
    hR.mul_mul_conjTranspose_same _) ?_
  rw [Complex.nonneg_iff]; norm_num

/-- The pinching inequality for the entries between equal labels. -/
theorem pinch_label {R : Matrix I I ℂ} (hR : R.PosSemidef) (f : I → K) :
    ((Fintype.card K : ℂ) • (Matrix.of fun x y => if f x = f y then R x y else 0) - R).PosSemidef := by
  have e : (Matrix.of fun x y => if f x = f y then R x y else 0) =
      ∑ i : K, diagonal (fun x => if f x = i then (1:ℂ) else 0) * R *
        diagonal (fun x => if f x = i then (1:ℂ) else 0) := by
    ext x y
    simp only [Matrix.sum_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.of_apply,mul_ite,
      mul_one,mul_zero,ite_mul,one_mul,zero_mul]
    rw [sum_eq_single (f y) (fun i _ h => if_neg (Ne.symm h)) (by simp),if_pos rfl]
  rw [e]
  refine pinch hR (fun i => ?_) ?_
  · rw [diagonal_conjTranspose]
    congr 1; ext x; by_cases h : f x = i <;> simp [h]
  · ext x y
    by_cases h : x = y
    · subst h; simp [Matrix.sum_apply]
    · simp [Matrix.sum_apply,h]

theorem single_psd (i : I) : (Matrix.single i i (1:ℂ)).PosSemidef := by
  have e : Matrix.single i i (1:ℂ) = vecMulVec (Pi.single i 1) (star (Pi.single i 1)) := by
    ext x y
    rw [vecMulVec_apply,Matrix.single_apply]
    simp only [Pi.star_apply,Pi.single_apply,eq_comm (a := i)]
    split_ifs <;> simp_all
  rw [e]
  exact posSemidef_vecMulVec_self_star _

variable {m n : ℕ}

open Classical in
/-- If a separable state dominates a multiple of `ρ`, it wins as often up to that factor. -/
theorem size_aux {ρ σ : Mat (Fin m × Fin n)} {δ : ℝ} (hρ : density ρ) (hσ : density σ)
    (hs : Locc.Separable σ) (c : ℕ) (hc : ((c : ℂ) • σ - ρ).PosSemidef) (h : Passes δ ρ) :
    1 ≤ (c + 1) * δ := by
  obtain ⟨A,B,E,F,hE,hF,L,hl,hL⟩ := h
  have win (τ : Mat (Fin m × Fin n)) (ht : density τ) :
      1 - loss τ E F L = ∑ a, ∑ b, if L a b then 0 else pr τ (E a ⊗ₖ F b) := by
    have t := pr_total τ hE hF
    rw [ht.2,Complex.one_re] at t
    rw [← t,loss,← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun b _ => by split_ifs <;> simp
  have k : 1 - loss ρ E F L ≤ c * (1 - loss σ E F L) := by
    rw [win ρ hρ,win σ hσ,mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun b _ => ?_
    split_ifs
    · simp
    have p := trace_psd hc ((hE.1 a).kronecker (hF.1 b))
    rw [Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re,Matrix.smul_mul,Matrix.trace_smul,
      smul_eq_mul,← Complex.ofReal_natCast,Complex.re_ofReal_mul] at p
    exact sub_nonneg.mp p
  have := hL σ hσ hs
  nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 - loss σ E F L ≤ δ) (Nat.cast_nonneg (α := ℝ) c)]

/-- **A lower bound for the losing probability of a test.** -/
theorem passes_size {ρ : Mat (Fin m × Fin n)} {δ : ℝ} (hρ : density ρ) (h : Passes δ ρ) :
    1 ≤ (m + 1) * δ ∧ 1 ≤ (n + 1) * δ := by
  constructor
  · have e : (Matrix.of fun x y : Fin m × Fin n => if x.1 = y.1 then ρ x y else 0) =
        ∑ i : Fin m, Matrix.single i i (1:ℂ) ⊗ₖ ρ.submatrix (fun y => (i,y)) (fun y => (i,y)) := by
      ext x y
      simp only [Matrix.sum_apply,kroneckerMap_apply,Matrix.single_apply,Matrix.of_apply,
        Matrix.submatrix_apply]
      rw [sum_eq_single x.1 (fun i _ h => by simp [h]) (by simp)]
      by_cases h : x.1 = y.1
      · rw [if_pos h,if_pos ⟨rfl,h⟩,one_mul]
        exact congrArg (ρ x) (Prod.ext h.symm rfl)
      · simp [h]
    have hp := pinch_label hρ.1 (fun x : Fin m × Fin n => x.1)
    rw [Fintype.card_fin] at hp
    have hs : Locc.Separable (Matrix.of fun x y : Fin m × Fin n => if x.1 = y.1 then ρ x y else 0) :=
      ⟨Fin m,inferInstance,_,_,fun i => single_psd i,fun i => hρ.1.submatrix _,e⟩
    refine size_aux hρ ⟨?_,?_⟩ hs m hp h
    · rw [e]
      exact posSemidef_sum _ fun i _ => (single_psd i).kronecker (hρ.1.submatrix _)
    · rw [← hρ.2]; simp [Matrix.trace]
  · have e : (Matrix.of fun x y : Fin m × Fin n => if x.2 = y.2 then ρ x y else 0) =
        ∑ i : Fin n, ρ.submatrix (fun y => (y,i)) (fun y => (y,i)) ⊗ₖ Matrix.single i i (1:ℂ) := by
      ext x y
      simp only [Matrix.sum_apply,kroneckerMap_apply,Matrix.single_apply,Matrix.of_apply,
        Matrix.submatrix_apply]
      rw [sum_eq_single x.2 (fun i _ h => by simp [h]) (by simp)]
      by_cases h : x.2 = y.2
      · rw [if_pos h,if_pos ⟨rfl,h⟩,mul_one]
        exact congrArg (ρ x) (Prod.ext rfl h.symm)
      · simp [h]
    have hp := pinch_label hρ.1 (fun x : Fin m × Fin n => x.2)
    rw [Fintype.card_fin] at hp
    have hs : Locc.Separable (Matrix.of fun x y : Fin m × Fin n => if x.2 = y.2 then ρ x y else 0) :=
      ⟨Fin n,inferInstance,_,_,fun i => hρ.1.submatrix _,fun i => single_psd i,e⟩
    refine size_aux hρ ⟨?_,?_⟩ hs n hp h
    · rw [e]
      exact posSemidef_sum _ fun i _ => (hρ.1.submatrix _).kronecker (single_psd i)
    · rw [← hρ.2]; simp [Matrix.trace]

/-- **N12 as a question about large dimensions.** -/
theorem manyCopyNonlocality_iff_slow {δ : ℕ → ℝ} (h0 : ∀ d, 0 < δ d) (h1 : ∀ d, δ d < 1/2)
    (hs : ∀ c : ℝ, 0 < c → ∀ᶠ d : ℕ in atTop, (d:ℝ)^(-c) ≤ δ d) :
    manyCopyNonlocality ↔ ∀ m n : ℕ, ∀ ρ : Mat (Fin m × Fin n), density ρ → ρ.PosDef →
      ¬Gain ρ → Passes (δ (max m n)) ρ → Conclusion ρ := by
  constructor
  · intro h m n ρ hρ hp hg ht
    exact (manyCopyNonlocality_iff_passes (h0 _) (h1 _)).mp h m n ρ hρ hp hg ht
  · rw [manyCopyNonlocality_iff_full_rank_gain]
    intro h m n ρ hρ hp he _
    obtain ⟨θ,t0,t1,ht⟩ := passes_power hρ he
    have mx (k : ℕ) : max (m^k) (n^k) = (max m n)^k := by
      rcases le_total m n with a | a
      · rw [max_eq_right a,max_eq_right (Nat.pow_le_pow_left a k)]
      · rw [max_eq_left a,max_eq_left (Nat.pow_le_pow_left a k)]
    obtain ⟨k,hk,hd⟩ : ∃ k, 0 < k ∧ θ^k ≤ δ (max (m^k) (n^k)) := by
      simp only [mx]
      rcases Nat.lt_or_ge 1 (max m n) with a | a
      · set D := max m n
        set t := max θ (1/2)
        have p0 : 0 < t := lt_max_of_lt_right (by norm_num)
        have p1 : t < 1 := max_lt t1 (by norm_num)
        have lD : 0 < Real.log D := Real.log_pos (by exact_mod_cast a)
        have c0 : 0 < -Real.log t / Real.log D := div_pos (neg_pos.mpr (Real.log_neg p0 p1)) lD
        obtain ⟨k,hk,hk'⟩ := (((tendsto_pow_atTop_atTop_of_one_lt a).eventually (hs _ c0)).and
          (eventually_gt_atTop 0)).exists
        refine ⟨k,hk',le_trans ?_ hk⟩
        have e : ((D^k : ℕ) : ℝ)^(-(-Real.log t / Real.log D)) = t^k := by
          have D0 : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
          rw [Nat.cast_pow,← Real.rpow_natCast,← Real.rpow_mul D0.le,Real.rpow_def_of_pos D0,
            ← Real.rpow_natCast t,Real.rpow_def_of_pos p0]
          congr 1
          field_simp
        rw [e]
        exact pow_le_pow_left₀ t0 (le_max_left _ _) k
      · obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (lt_min (h0 0) (h0 1)) t1
        refine ⟨k+1,Nat.succ_pos k,?_⟩
        have : (max m n)^(k+1) = 0 ∨ (max m n)^(k+1) = 1 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp a with b | b <;> simp [b]
        have s : θ^(k+1) ≤ θ^k := pow_le_pow_of_le_one t0 t1.le (Nat.le_succ k)
        rcases this with b | b <;> rw [b]
        · exact s.trans (hk.le.trans (min_le_left _ _))
        · exact s.trans (hk.le.trans (min_le_right _ _))
    have hf := flat_density hρ k
    refine conclusion_of_flat hk ?_
    by_cases g : Gain (flat k ρ)
    · exact manyCopyNonlocality_of_gain hf g
    refine h _ _ _ hf ((pile_pd hp k).submatrix (Equiv.injective _)) g ?_
    obtain ⟨A,B,E,F,hE,hF,L,hl,hs'⟩ := ht k
    exact ⟨A,B,E,F,hE,hF,L,hl.trans hd,
      fun σ a b => (by linarith : 1 - δ _ ≤ 1 - θ^k).trans (hs' σ a b)⟩
end
end Theory.BellSigns.TestGap
