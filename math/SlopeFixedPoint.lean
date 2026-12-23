import Mathlib

/-!
# Existence of a zero from slope bounds (Krawczyk/Newton test with slopes)

If `Y` is an approximate inverse and, for every pair of points `x, y` of the box
`|x i - c i| ≤ r`, there is a slope matrix `S` with `F x - F y = S (x - y)` and
`‖1 - Y S‖_∞ ≤ q < 1` (row sums), and `‖Y F c‖_∞ + q r ≤ r`, then `F` has a zero in the box.
The map `x ↦ x - Y F x` is a contraction of the box into itself; at its fixed point
`Y F x = 0`, and `Y` is invertible because `1 - Y S` has row sums below one.
-/

namespace Theory.Tiles

open Matrix

/-- Row-sum bound for a matrix acting on a vector with entries bounded by `d`. -/
lemma abs_mulVec_le_of_rowSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    (q d : ℝ) (hd : 0 ≤ d) (hA : ∀ i, ∑ j, |A i j| ≤ q) (hv : ∀ j, |v j| ≤ d) (i : Fin n) :
    |(A.mulVec v) i| ≤ q * d := by
  simp only [Matrix.mulVec, dotProduct]
  calc |∑ j, A i j * v j| ≤ ∑ j, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |A i j| * |v j| := by simp only [abs_mul]
    _ ≤ ∑ j, |A i j| * d :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
    _ = (∑ j, |A i j|) * d := (Finset.sum_mul _ _ _).symm
    _ ≤ q * d := mul_le_mul_of_nonneg_right (hA i) hd

lemma mem_closedBall_iff_abs {n : ℕ} (c x : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    x ∈ Metric.closedBall c r ↔ ∀ i, |x i - c i| ≤ r := by
  rw [Metric.mem_closedBall, dist_pi_le_iff hr]
  simp only [Real.dist_eq]

theorem exists_zero_of_slopes {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (c : Fin n → ℝ)
    (r q η : ℝ) (Y : Matrix (Fin n) (Fin n) ℝ)
    (hq : q < 1) (hr : 0 ≤ r) (hη : ∀ i, |(Y.mulVec (F c)) i| ≤ η) (hfit : η + q * r ≤ r)
    (hS : ∀ x y : Fin n → ℝ, (∀ i, |x i - c i| ≤ r) → (∀ i, |y i - c i| ≤ r) →
      ∃ S : Matrix (Fin n) (Fin n) ℝ, F x - F y = S.mulVec (x - y) ∧
        ∀ i, ∑ j, |(1 - Y * S) i j| ≤ q) :
    ∃ x : Fin n → ℝ, (∀ i, |x i - c i| ≤ r) ∧ F x = 0 := by
  classical
  set B : Set (Fin n → ℝ) := Metric.closedBall c r with hB
  set N : (Fin n → ℝ) → (Fin n → ℝ) := fun x => x - Y.mulVec (F x) with hN
  have hmem : ∀ x, x ∈ B ↔ ∀ i, |x i - c i| ≤ r := fun x => mem_closedBall_iff_abs c x hr
  have hcB' : ∀ i, |c i - c i| ≤ r := fun i => by simp [hr]
  have hcB : c ∈ B := (hmem c).2 hcB'
  -- slope identity for `N`
  have hdiff : ∀ x, (∀ i, |x i - c i| ≤ r) → ∀ y, (∀ i, |y i - c i| ≤ r) →
      ∃ S : Matrix (Fin n) (Fin n) ℝ, N x - N y = (1 - Y * S).mulVec (x - y) ∧
        ∀ i, ∑ j, |(1 - Y * S) i j| ≤ q := by
    intro x hx y hy
    obtain ⟨S, hS1, hS2⟩ := hS x y hx hy
    refine ⟨S, ?_, hS2⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← hS1,
      Matrix.mulVec_sub]
    simp only [hN]
    abel
  -- Lipschitz bound on `B`
  have hlip : ∀ x, (∀ i, |x i - c i| ≤ r) → ∀ y, (∀ i, |y i - c i| ≤ r) →
      ∀ i, |N x i - N y i| ≤ q * dist x y := by
    intro x hx y hy i
    obtain ⟨S, hS1, hS2⟩ := hdiff x hx y hy
    have h := abs_mulVec_le_of_rowSum (1 - Y * S) (x - y) q (dist x y) dist_nonneg hS2
      (fun j => by
        have := dist_le_pi_dist x y j
        rwa [Real.dist_eq] at this) i
    rw [← hS1] at h
    simpa only [Pi.sub_apply] using h
  -- `N` maps `B` into itself
  have hmaps : Set.MapsTo N B B := by
    intro x hx
    rw [hmem] at hx ⊢
    intro i
    obtain ⟨S, hS1, hS2⟩ := hdiff x hx c hcB'
    have h3 : |N x i - N c i| ≤ q * r := by
      have h := abs_mulVec_le_of_rowSum (1 - Y * S) (x - c) q r hr hS2 hx i
      rw [← hS1] at h
      simpa only [Pi.sub_apply] using h
    have h2 : N c i - c i = -(Y.mulVec (F c)) i := by simp [hN]
    have h1 : N x i - c i = (N x i - N c i) + (N c i - c i) := by ring
    calc |N x i - c i| ≤ |N x i - N c i| + |N c i - c i| := by rw [h1]; exact abs_add_le _ _
      _ ≤ q * r + η := add_le_add h3 (by rw [h2, abs_neg]; exact hη i)
      _ ≤ r := by linarith
  -- contraction
  have hKlt : Real.toNNReal q < 1 := Real.toNNReal_lt_one.2 hq
  have hcon : ContractingWith (Real.toNNReal q) (hmaps.restrict N B B) := by
    refine ⟨hKlt, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, Set.MapsTo.val_restrict_apply,
      Set.MapsTo.val_restrict_apply, Real.coe_toNNReal']
    have hx := (hmem x.1).1 x.2
    have hy := (hmem y.1).1 y.2
    rw [dist_pi_le_iff (mul_nonneg (le_max_right _ _) dist_nonneg)]
    intro i
    rw [Real.dist_eq]
    exact (hlip x.1 hx y.1 hy i).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  obtain ⟨x, hxB, hfix, -, -⟩ :=
    hcon.exists_fixedPoint' (Metric.isClosed_closedBall.isComplete) hmaps hcB
      (edist_ne_top c (N c))
  have hYF : Y.mulVec (F x) = 0 := by
    have : x - Y.mulVec (F x) = x := hfix
    exact sub_eq_self.mp this
  -- `Y` is invertible
  obtain ⟨S0, -, hS0⟩ := hS c c hcB' hcB'
  have hdet : (Y * S0).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr h0
    apply hv0
    have hvv : (1 - Y * S0).mulVec v = v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv, sub_zero]
    have hle : ∀ i, |v i| ≤ q * ‖v‖ := fun i => by
      have h := abs_mulVec_le_of_rowSum (1 - Y * S0) v q ‖v‖ (norm_nonneg v) hS0
        (fun j => by
          have := norm_le_pi_norm v j
          rwa [Real.norm_eq_abs] at this) i
      rwa [hvv] at h
    have hm : max q 0 < 1 := max_lt hq zero_lt_one
    have hn : ‖v‖ ≤ max q 0 * ‖v‖ := by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg (le_max_right _ _) (norm_nonneg _))]
      intro i
      rw [Real.norm_eq_abs]
      exact (hle i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have h0' : ‖v‖ ≤ 0 := by nlinarith [norm_nonneg v]
    exact norm_le_zero_iff.mp h0'
  have hdetY : Y.det ≠ 0 := by
    rw [Matrix.det_mul] at hdet
    exact left_ne_zero_of_mul hdet
  refine ⟨x, (hmem x).1 hxB, ?_⟩
  by_contra hFx
  exact hdetY ((Matrix.exists_mulVec_eq_zero_iff).mp ⟨F x, hFx, hYF⟩)

end Theory.Tiles
