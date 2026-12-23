import Mathlib

/-!
# Separable states

`Separable` and the lemmas below are copied verbatim from `math/Locc.lean` of Kuprel/quantum
(lines 70–97 and 104–111 at commit ff8df458233ffb72dec33da116b09931d6970bda), under the same
namespace and `open` lines. The N12 statement uses `Separable`; the proofs use these lemmas.
-/

namespace Theory.Locc

open Matrix
open scoped ComplexOrder MatrixOrder Kronecker

variable {m n : Type*}

/-- A state of a pair is unentangled (separable) when it is a finite sum of products of
positive matrices. No normalization is asked here. The trace is handled separately. -/
def Separable (ρ : Matrix (m × n) (m × n) ℂ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (α : κ → Matrix m m ℂ) (β : κ → Matrix n n ℂ),
    (∀ k, (α k).PosSemidef) ∧ (∀ k, (β k).PosSemidef) ∧ ρ = ∑ k, α k ⊗ₖ β k

/-- A product of two positive matrices is unentangled. -/
theorem separable_product {α : Matrix m m ℂ} {β : Matrix n n ℂ} (hα : α.PosSemidef)
    (hβ : β.PosSemidef) : Separable (α ⊗ₖ β) :=
  ⟨Unit, inferInstance, fun _ => α, fun _ => β, fun _ => hα, fun _ => hβ, by simp⟩

/-- The zero matrix counts as unentangled. It is the empty sum. -/
theorem Separable.zero : Separable (0 : Matrix (m × n) (m × n) ℂ) :=
  ⟨Empty, inferInstance, fun _ => 0, fun _ => 0, fun k => k.elim, fun k => k.elim, by simp⟩

/-- Two unentangled states add up to an unentangled state. -/
theorem Separable.add {ρ σ : Matrix (m × n) (m × n) ℂ} (hρ : Separable ρ)
    (hσ : Separable σ) : Separable (ρ + σ) := by
  obtain ⟨κ₁, _, α₁, β₁, hα₁, hβ₁, rfl⟩ := hρ
  obtain ⟨κ₂, _, α₂, β₂, hα₂, hβ₂, rfl⟩ := hσ
  refine ⟨κ₁ ⊕ κ₂, inferInstance, Sum.elim α₁ α₂, Sum.elim β₁ β₂, ?_, ?_, ?_⟩
  · rintro (k | k)
    · exact hα₁ k
    · exact hα₂ k
  · rintro (k | k)
    · exact hβ₁ k
    · exact hβ₂ k
  · exact (Fintype.sum_sum_type fun k => Sum.elim α₁ α₂ k ⊗ₖ Sum.elim β₁ β₂ k).symm

/-- A multiple of an unentangled state by a number that is not negative is unentangled. -/
theorem Separable.smul {ρ : Matrix (m × n) (m × n) ℂ} (hρ : Separable ρ) {c : ℝ}
    (hc : 0 ≤ c) : Separable ((c : ℂ) • ρ) := by
  obtain ⟨κ, _, α, β, hα, hβ, rfl⟩ := hρ
  refine ⟨κ, inferInstance, fun k => (c : ℂ) • α k, β, fun k => ?_, hβ, ?_⟩
  · exact (hα k).smul (Complex.zero_le_real.mpr hc)
  · rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => (Matrix.smul_kronecker _ _ _).symm

end Theory.Locc
