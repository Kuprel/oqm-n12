import math.PerfectKernel

/-!
# Kernel vectors in general position

`wins_of_general_position`: let a state be supported on local subspaces of dimensions `M` and `N`,
and let its kernel contain at least `M+N-1` product vectors of these subspaces, such that any `M` of
the first factors and any `N` of the second factors are linearly independent. Then finitely many
copies win a finite game with certainty that no classical strategy always wins.

For `M = N = 3` this covers every entangled state of rank four with positive partial transpose: by a
theorem of Chen and Djokovic (2011), which is not formalized here, its kernel contains six product
vectors in general position.
-/

namespace Theory.BellSigns.Perfect
open Finset Matrix UnsolvedTargets
open scoped Kronecker ComplexOrder MatrixOrder ComplexConjugate
noncomputable section

/-- A functional that vanishes on `M` of the vectors is zero if any `M` of them are independent. -/
theorem few_zeros {M r : ℕ} {u : Fin r → Fin M → ℂ}
    (hu : ∀ t : Fin M → Fin r, Function.Injective t → LinearIndependent ℂ (u ∘ t))
    {a : Fin M → ℂ} (ha : a ≠ 0) {A : Finset (Fin r)} (hA : ∀ j ∈ A, a ⬝ᵥ u j = 0) :
    A.card < M := by
  by_contra hc
  obtain ⟨B,hB,hM⟩ := exists_subset_card_eq (not_lt.mp hc)
  let t : Fin M → Fin r := fun i => (B.equivFinOfCardEq hM).symm i
  have ht : Function.Injective t := fun i j h =>
    (B.equivFinOfCardEq hM).symm.injective (Subtype.ext h)
  have hs := (hu t ht).span_eq_top_of_card_eq_finrank' (by simp)
  refine ha (dotProduct_eq_zero a fun w => ?_)
  have hw : w ∈ Submodule.span ℂ (Set.range (u ∘ t)) := hs ▸ Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact hA _ (hB ((B.equivFinOfCardEq hM).symm i).2)
  | zero => simp
  | add x y _ _ hx hy => rw [dotProduct_add,hx,hy,add_zero]
  | smul c x _ hx => rw [dotProduct_smul,hx,smul_zero]

theorem kronecker_mulVec {m n : ℕ} (P : Mat (Fin m)) (Q : Mat (Fin n)) (a : Fin m → ℂ)
    (b : Fin n → ℂ) : (P ⊗ₖ Q) *ᵥ (fun x => a x.1 * b x.2) =
      fun x => (P *ᵥ a) x.1 * (Q *ᵥ b) x.2 := by
  ext x
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,sum_mul_sum,kroneckerMap_apply]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- A functional that vanishes on the range of `1 - V Vᴴ` is determined by its values on `V`. -/
theorem restrict_ne_zero {m M : ℕ} {V : Matrix (Fin m) (Fin M) ℂ} {a : Fin m → ℂ} (ha : a ≠ 0)
    (h : ∀ i, a ⬝ᵥ ((1 - V * Vᴴ) *ᵥ Pi.single i 1) = 0) : a ᵥ* V ≠ 0 := by
  intro z
  refine ha (funext fun i => ?_)
  have e := h i
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub,Matrix.dotProduct_mulVec,
    ← Matrix.vecMul_vecMul,z] at e
  simpa using e

/-- **Kernel vectors in general position.** The matrices `V`, `W` embed the local supports. -/
theorem wins_of_general_position {m n M N r : ℕ} {ρ : Mat (Fin m × Fin n)} (hρ : density ρ)
    (V : Matrix (Fin m) (Fin M) ℂ) (W : Matrix (Fin n) (Fin N) ℂ)
    (hs : ρ * ((V * Vᴴ) ⊗ₖ (W * Wᴴ)) = ρ) (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1)
    (u : Fin r → Fin M → ℂ) (v : Fin r → Fin N → ℂ)
    (h0 : ∀ j, ρ *ᵥ (fun x => (V *ᵥ u j) x.1 * (W *ᵥ v j) x.2) = 0) (hr : M + N ≤ r + 1)
    (hu : ∀ t : Fin M → Fin r, Function.Injective t → LinearIndependent ℂ (u ∘ t))
    (hv : ∀ t : Fin N → Fin r, Function.Injective t → LinearIndependent ℂ (v ∘ t)) : Wins ρ := by
  classical
  have hP : (V * Vᴴ) * (1 - V * Vᴴ) = 0 := by
    rw [mul_sub,mul_one,Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ,hV,Matrix.one_mul,sub_self]
  have hQ : (W * Wᴴ) * (1 - W * Wᴴ) = 0 := by
    rw [mul_sub,mul_one,Matrix.mul_assoc,← Matrix.mul_assoc Wᴴ,hW,Matrix.one_mul,sub_self]
  have kP (x : Fin m → ℂ) : (V * Vᴴ) *ᵥ ((1 - V * Vᴴ) *ᵥ x) = 0 := by
    rw [Matrix.mulVec_mulVec,hP,Matrix.zero_mulVec]
  have kQ (x : Fin n → ℂ) : (W * Wᴴ) *ᵥ ((1 - W * Wᴴ) *ᵥ x) = 0 := by
    rw [Matrix.mulVec_mulVec,hQ,Matrix.zero_mulVec]
  have red (a : Fin m → ℂ) (b : Fin n → ℂ) (h : (V * Vᴴ) *ᵥ a = 0 ∨ (W * Wᴴ) *ᵥ b = 0) :
      ρ *ᵥ (fun x => a x.1 * b x.2) = 0 := by
    rw [← hs,← Matrix.mulVec_mulVec,kronecker_mulVec]
    have : (fun x : Fin m × Fin n => ((V * Vᴴ) *ᵥ a) x.1 * ((W * Wᴴ) *ᵥ b) x.2) = 0 := by
      ext x; rcases h with h | h <;> simp [h]
    rw [this,Matrix.mulVec_zero]
  let u' : Fin r ⊕ (Fin m × Fin n) ⊕ (Fin m × Fin n) → Fin m → ℂ :=
    Sum.elim (fun j => V *ᵥ u j)
      (Sum.elim (fun p => (1 - V * Vᴴ) *ᵥ Pi.single p.1 1) fun p => Pi.single p.1 1)
  let v' : Fin r ⊕ (Fin m × Fin n) ⊕ (Fin m × Fin n) → Fin n → ℂ :=
    Sum.elim (fun j => W *ᵥ v j)
      (Sum.elim (fun p => Pi.single p.2 1) fun p => (1 - W * Wᴴ) *ᵥ Pi.single p.2 1)
  refine wins_of_kernel hρ u' v' ?_ ?_
  · rintro (j | p | p)
    · exact h0 j
    · exact red _ _ (.inl (kP _))
    · exact red _ _ (.inr (kQ _))
  · intro a b h
    by_contra hc
    obtain ⟨ha,hb⟩ := not_or.mp hc
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hb
    have ha' := restrict_ne_zero (V := V) ha fun p =>
      (mul_eq_zero.mp (h (.inr (.inl (p,k))))).resolve_right (by simpa [v'] using hk)
    have hb' := restrict_ne_zero (V := W) hb fun p =>
      (mul_eq_zero.mp (h (.inr (.inr (i,p))))).resolve_left (by simpa [u'] using hi)
    have hA := few_zeros hu ha' (A := univ.filter fun j => (a ᵥ* V) ⬝ᵥ u j = 0) (by simp)
    have hB := few_zeros hv hb' (A := univ.filter fun j => (b ᵥ* W) ⬝ᵥ v j = 0) (by simp)
    have cover : (univ : Finset (Fin r)) ⊆ (univ.filter fun j => (a ᵥ* V) ⬝ᵥ u j = 0) ∪
        univ.filter fun j => (b ᵥ* W) ⬝ᵥ v j = 0 := by
      intro j _
      have := mul_eq_zero.mp (h (.inl j))
      simp only [u',v',Sum.elim_inl,Matrix.dotProduct_mulVec] at this
      simpa using this
    have := (card_le_card cover).trans (card_union_le _ _)
    simp only [card_univ,Fintype.card_fin] at this
    omega

/-- Six kernel vectors in general position on two qutrits, the case of rank four. -/
theorem wins_of_six {ρ : Mat (Fin 3 × Fin 3)} (hρ : density ρ) (u v : Fin 6 → Fin 3 → ℂ)
    (h0 : ∀ j, ρ *ᵥ (fun x => u j x.1 * v j x.2) = 0)
    (hu : ∀ t : Fin 3 → Fin 6, Function.Injective t → LinearIndependent ℂ (u ∘ t))
    (hv : ∀ t : Fin 3 → Fin 6, Function.Injective t → LinearIndependent ℂ (v ∘ t)) : Wins ρ :=
  wins_of_general_position hρ 1 1 (by simp) (by simp) (by simp) u v (by simpa using h0)
    (by norm_num) hu hv

end
end Theory.BellSigns.Perfect
