import math.BellSignBounds

/-!
# Contractions between families with equal Gram matrices

If two finite families of vectors in `κ → ℂ` have the same Gram matrix, then some
contraction (in the sense of `Contractive`) maps the second family onto the first.
The map `∑ c_k v_k ↦ ∑ c_k u_k` is a well-defined linear isometry on the span of the
`v_k`; it extends to a linear isometry of the whole space (`LinearIsometry.extend`),
whose matrix is the required contraction.
-/

namespace Theory.BellSigns
open Finset
noncomputable section

private lemma inner_toLp_euclidean {κ : Type} [Fintype κ] (x y : κ → ℂ) :
    inner ℂ (WithLp.toLp 2 x : EuclideanSpace ℂ κ) (WithLp.toLp 2 y) =
      ∑ i, star (x i) * y i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply']
  rfl

theorem exists_contractive_of_gram {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (u v : ι → κ → ℂ)
    (h : ∀ j k, ∑ i, star (u j i) * u k i = ∑ i, star (v j i) * v k i) :
    ∃ T : κ → κ → ℂ, Contractive T ∧ ∀ k i, ∑ l, T i l * v k l = u k i := by
  classical
  -- the synthesis maps of the two families
  let A : (ι → ℂ) →ₗ[ℂ] EuclideanSpace ℂ κ :=
    Fintype.linearCombination ℂ (fun k => (WithLp.toLp 2 (v k) : EuclideanSpace ℂ κ))
  let B : (ι → ℂ) →ₗ[ℂ] EuclideanSpace ℂ κ :=
    Fintype.linearCombination ℂ (fun k => (WithLp.toLp 2 (u k) : EuclideanSpace ℂ κ))
  have hin : ∀ j k,
      inner ℂ (WithLp.toLp 2 (v j) : EuclideanSpace ℂ κ) (WithLp.toLp 2 (v k)) =
        inner ℂ (WithLp.toLp 2 (u j) : EuclideanSpace ℂ κ) (WithLp.toLp 2 (u k)) := by
    intro j k
    rw [inner_toLp_euclidean, inner_toLp_euclidean]
    exact (h j k).symm
  have hAB : ∀ c, inner ℂ (A c) (A c) = inner ℂ (B c) (B c) := by
    intro c
    simp only [A, B, Fintype.linearCombination_apply, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, hin]
  have hn : ∀ c, ‖A c‖ = ‖B c‖ := by
    intro c
    have h3 : ‖A c‖ ^ 2 = ‖B c‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), hAB]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3
  have hker : LinearMap.ker A ≤ LinearMap.ker B := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    rw [← norm_eq_zero, ← hn, hc, norm_zero]
  -- the induced map on the range of `A`
  let S0 : LinearMap.range A →ₗ[ℂ] EuclideanSpace ℂ κ :=
    ((LinearMap.ker A).liftQ B hker).comp A.quotKerEquivRange.symm.toLinearMap
  have hS0 : ∀ c, S0 ⟨A c, LinearMap.mem_range_self A c⟩ = B c := by
    intro c
    simp [S0]
  have hS0n : ∀ x, ‖S0 x‖ = ‖x‖ := by
    rintro ⟨y, c, rfl⟩
    rw [hS0]
    exact (hn c).symm
  let L : LinearMap.range A →ₗᵢ[ℂ] EuclideanSpace ℂ κ :=
    { toLinearMap := S0, norm_map' := hS0n }
  let Lx := L.extend
  have hLx : ∀ c, Lx (A c) = B c := by
    intro c
    have e := L.extend_apply ⟨A c, LinearMap.mem_range_self A c⟩
    exact e.trans (hS0 c)
  -- the extension as a map on `κ → ℂ`
  let F : (κ → ℂ) →ₗ[ℂ] (κ → ℂ) :=
    (WithLp.linearEquiv 2 ℂ (κ → ℂ)).toLinearMap ∘ₗ Lx.toLinearMap ∘ₗ
      (WithLp.linearEquiv 2 ℂ (κ → ℂ)).symm.toLinearMap
  have hF : ∀ w, F w = WithLp.ofLp (Lx (WithLp.toLp 2 w)) := fun w => rfl
  have hT : ∀ w i, ∑ l, LinearMap.toMatrix' F i l * w l = F w i := by
    intro w i
    have := congrFun (LinearMap.toMatrix'_mulVec F w) i
    simpa [Matrix.mulVec, dotProduct] using this
  refine ⟨LinearMap.toMatrix' F, ?_, ?_⟩
  · intro w
    apply le_of_eq
    have e1 : (fun i => ∑ j, LinearMap.toMatrix' F i j * w j) = F w := funext (hT w)
    rw [e1, hF]
    unfold mass
    have e2 := EuclideanSpace.norm_sq_eq (Lx (WithLp.toLp 2 w))
    have e3 := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 w : EuclideanSpace ℂ κ)
    rw [LinearIsometry.norm_map] at e2
    exact e2.symm.trans e3
  · intro k i
    rw [hT, hF]
    have hv : (WithLp.toLp 2 (v k) : EuclideanSpace ℂ κ) = A (Pi.single k 1) := by
      simp [A, Fintype.linearCombination_apply_single]
    rw [hv, hLx]
    simp [B, Fintype.linearCombination_apply_single]

end
end Theory.BellSigns
