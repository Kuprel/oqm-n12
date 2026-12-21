import math.BellActivation

/-!
# Distillable states satisfy the filtered realignment criterion

Written for the N12 package. The swap witness of `two_rows_test`, applied to the
two rows of a negative Schmidt-rank-two vector, supplies the data of `Gain`.
The hypothesis `¬Distillable` in `manyCopyNonlocality_iff_full_rank` can
therefore be dropped.
-/

namespace Theory.BellSigns
open Finset Matrix UnsolvedTargets
open scoped Kronecker ComplexOrder MatrixOrder

variable {m n : ℕ}

/-- Every distillable state is detected by filtered realignment: the swap witness
on the two rows of a negative Schmidt-rank-two vector gives a strict gap. -/
theorem gain_of_distillable {ρ : Mat (Fin m × Fin n)} (hρ : density ρ)
    (h : Distillable ρ) : Gain ρ := by
  obtain ⟨b,hb,z,⟨a,a',c,c',e⟩,hn⟩ := h
  let A : Matrix (Fin 2) (Fin b → Fin m) ℂ := Matrix.of ![star a,star a']
  let B : Matrix (Fin 2) (Fin b → Fin n) ℂ := Matrix.of ![c,c']
  have he : z = twoRows A B := by
    funext ⟨i,j⟩
    simp [e,twoRows,A,B,Fin.sum_univ_two]
  have hn' : (star (twoRows A B) ⬝ᵥ (partialB (pile b ρ) *ᵥ twoRows A B)).re < 0 := by
    rw [← he]
    exact hn
  rw [← swap_quadratic] at hn'
  obtain ⟨v,hv,hs,hu⟩ :=
    negative_swap ((pile_psd hρ.1 b).mul_mul_conjTranspose_same (A ⊗ₖ B)) hn'
  exact ⟨b,hb,Fin 2,Fin 2,inferInstance,inferInstance,A,B,swapTest,v,swap_contract,hv,hs,hu⟩

/-- Reduction to full rank without the distillability hypothesis: a counterexample
can be taken positive definite and not detected by filtered realignment. -/
theorem manyCopyNonlocality_iff_full_rank_gain :
    manyCopyNonlocality ↔
      ∀ m n : ℕ, ∀ ρ : Mat (Fin m × Fin n), density ρ → ρ.PosDef → ¬Locc.Separable ρ →
        ¬Gain ρ → Conclusion ρ := by
  rw [manyCopyNonlocality_iff_full_rank]
  exact ⟨fun h m n ρ hd hp he hg => h m n ρ hd hp he (fun hd' => hg (gain_of_distillable hd hd')) hg,
    fun h m n ρ hd hp he _ hg => h m n ρ hd hp he hg⟩

end Theory.BellSigns
