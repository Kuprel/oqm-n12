import math.BellDistillation
import math.TwoQubitPPT
import math.GisinTheorem

/-!
# Many-copy Bell nonlocality in the notation of U9

The positive result uses two outcomes on each side. The local table has
exactly the input-independent weights in the problem statement.
-/

namespace Theory.BellSigns
open Finset Matrix UnsolvedTargets
open scoped Kronecker ComplexOrder MatrixOrder
noncomputable section

variable {m n : ℕ}

/-- The existential conclusion of U9 at a fixed state. -/
def Conclusion (ρ : Mat (Fin m × Fin n)) : Prop :=
  ∃ k X Y A B : ℕ, 0 < k ∧ 0 < X ∧ 0 < Y ∧
    ∃ E : Fin X → Fin A → Mat (Fin k → Fin m),
    ∃ F : Fin Y → Fin B → Mat (Fin k → Fin n),
      (∀ x, povm (E x)) ∧ (∀ y, povm (F y)) ∧
      ¬localTable (fun x y a b => ((copies ρ k * (E x a ⊗ₖ F y b)).trace).re)

def binary {I : Type} [DecidableEq I] (E : Mat I) : Fin 2 → Mat I := ![E,1-E]

theorem Effect.povm {I : Type} [Fintype I] [DecidableEq I] {E : Mat I} (h : Effect E) :
    povm (binary E) := by
  constructor
  · intro a
    fin_cases a
    · exact h.1
    · exact h.2
  · simp [binary,Fin.sum_univ_two]

theorem Detected.conclusion {ρ : Mat (Fin m × Fin n)} (h : Detected ρ) : Conclusion ρ := by
  classical
  obtain ⟨k,hk,X,Y,hX,hY,hx,hy,E,F,hE,hF,hn⟩ := h
  let e := Fintype.equivFin X
  let d := Fintype.equivFin Y
  refine ⟨k,Fintype.card X,Fintype.card Y,2,2,hk,Fintype.card_pos,Fintype.card_pos,
    fun i => binary (E (e.symm i)),fun j => binary (F (d.symm j)),
    fun i => (hE _).povm,fun j => (hF _).povm,?_⟩
  rintro ⟨r,w,f,g,hw,hs,hfg⟩
  apply hn
  refine ⟨r,w,fun i x => if f i (e x) = 0 then 1 else 0,
    fun i y => if g i (d y) = 0 then 1 else 0,hw,hs,?_,?_,?_⟩
  · intro i x
    by_cases h : f i (e x) = 0 <;> simp [h]
  · intro i y
    by_cases h : g i (d y) = 0 <;> simp [h]
  · intro x y
    have hh := hfg (e x) (d y) 0 0
    simp only [Equiv.symm_apply_apply,binary,Matrix.cons_val_zero] at hh
    refine hh.trans (sum_congr rfl ?_)
    intro i _
    by_cases a : f i (e x) = 0 <;> by_cases b : g i (d y) = 0 <;> simp [a,b]

/-- A compressed block with strict realignment gain suffices. -/
theorem manyCopyNonlocality_of_gain {ρ : Mat (Fin m × Fin n)} (hρ : density ρ)
    (h : Gain ρ) : Conclusion ρ := (h.detected hρ.1.isHermitian).conclusion

/-- Direct realignment test without any compression. -/
theorem manyCopyNonlocality_of_score {ρ : Mat (Fin m × Fin n)} (hρ : density ρ)
    {T : Fin m × Fin m → Fin n × Fin n → ℂ} (ht : Contractive T)
    (h : 1 < ‖pairing T (align ρ)‖) : Conclusion ρ :=
  Detected.conclusion (direct_test hρ.1.isHermitian hρ.2 ht h)

/-- The usual finite-block rank-two condition for distillation. -/
def Distillable (ρ : Mat (Fin m × Fin n)) : Prop :=
  ∃ b : ℕ, 0 < b ∧ ∃ z : Copies m n b → ℂ,
    (∃ a a' : (Fin b → Fin m) → ℂ, ∃ c c' : (Fin b → Fin n) → ℂ,
      ∀ i j, z (i,j) = a i * c j + a' i * c' j) ∧
    (star z ⬝ᵥ (partialB (copies ρ b) *ᵥ z)).re < 0

theorem manyCopyNonlocality_of_distillable {ρ : Mat (Fin m × Fin n)} (hρ : density ρ)
    (h : Distillable ρ) : Conclusion ρ := by
  obtain ⟨b,hb,z,hr,hn⟩ := h
  exact (distillation_test hρ.1 hb z hr hn).conclusion

/-- All entangled two-qubit mixed states, using the repository's PPT theorem. -/
theorem manyCopyNonlocality_two_qubit {ρ : Mat (Fin 2 × Fin 2)} (hρ : density ρ)
    (he : ¬Locc.Separable ρ) : Conclusion ρ :=
  (qubit_test hρ.1 (fun h => he ((PPT.iff_separable hρ.1).mp h))).conclusion

theorem manyCopyNonlocality_qubit_npt {ρ : Mat (Fin 2 × Fin n)} (hρ : density ρ)
    (hn : ¬(partialB ρ).PosSemidef) : Conclusion ρ :=
  (qubit_test hρ.1 hn).conclusion

theorem entangled_of_score {ρ : Mat (Fin m × Fin n)} (hρ : density ρ)
    {T : Fin m × Fin m → Fin n × Fin n → ℂ} (ht : Contractive T)
    (h : 1 < ‖pairing T (align ρ)‖) : ¬Locc.Separable ρ := by
  rintro ⟨κ,hκ,A,B,hA,hB,eq⟩
  have hb := separable_bound ht A B hA hB
  rw [← eq,hρ.2,Complex.one_re] at hb
  exact h.not_ge hb

/-- An explicit family with strictly positive state and partial transpose. -/
theorem manyCopyNonlocality_ppt_qutrit {t : ℝ} (ht : 2 < t) :
    let ρ := Qutrit.state t
    density ρ ∧ ρ.PosDef ∧ (partialB ρ).PosDef ∧ ¬Locc.Separable ρ ∧ Conclusion ρ := by
  have ht' : 0 ≤ t := by linarith
  obtain ⟨hp,hpt⟩ := Qutrit.positive ht'
  have hρ : density (Qutrit.state t) := ⟨hp.posSemidef,Qutrit.normalized ht'⟩
  exact ⟨hρ,hp,hpt,entangled_of_score hρ Qutrit.certificate (Qutrit.strict ht),
    (Qutrit.detected ht).conclusion⟩

/-- Precise residual problem after the sufficient criteria. -/
theorem manyCopyNonlocality_iff :
    manyCopyNonlocality ↔
      ∀ m n : ℕ, ∀ ρ : Mat (Fin m × Fin n), density ρ → ¬Locc.Separable ρ →
      (¬∃ ψ : Fin m × Fin n → ℂ, ρ = vecMulVec ψ (star ψ)) →
      ¬Distillable ρ → ¬Gain ρ → Conclusion ρ := by
  constructor
  · exact fun h m n ρ hd he _ _ _ => h m n ρ hd he
  · intro h
    apply GisinTheorem.manyCopyNonlocality_of_mixed
    intro m n ρ hd he hm
    by_cases hu : Distillable ρ
    · exact manyCopyNonlocality_of_distillable hd hu
    by_cases hg : Gain ρ
    · exact manyCopyNonlocality_of_gain hd hg
    exact h m n ρ hd he hm hu hg

end
end Theory.BellSigns
