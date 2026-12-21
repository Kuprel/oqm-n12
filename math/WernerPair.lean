import math.NoisyBell
import math.Qubit

/-!
# Partial transpose and the two-qubit noisy singlet

The witness is the unnormalized maximally entangled vector. At visibility
one third an explicit mixture uses the six opposite Pauli eigenstate pairs.
-/
namespace Theory.WernerPair
open Matrix Locc NoisyBell Qubit
open scoped ComplexOrder Kronecker
noncomputable section

/-- Transpose only the second laboratory in the computational basis. -/
def pt {A B : Type*} (X : Matrix (A × B) (A × B) ℂ) : Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun i j => X (i.1,j.2) (j.1,i.2)

theorem separable_ppt {A B : Type*} [Fintype A] [Fintype B]
    {X : Matrix (A × B) (A × B) ℂ} (h : Separable X) : (pt X).PosSemidef := by
  obtain ⟨ι,_,a,b,ha,hb,rfl⟩ := h
  have he : pt (∑ i, a i ⊗ₖ b i) = ∑ i, a i ⊗ₖ (b i)ᵀ := by
    ext ⟨x,y⟩ ⟨z,w⟩
    simp [pt, Matrix.sum_apply]
  rw [he]
  exact Matrix.posSemidef_sum _ fun i _ => (ha i).kronecker (hb i).transpose

def witness (p : Fin 2 × Fin 2) : ℂ := if p.1 = p.2 then 1 else 0

theorem ppt_witness (v : ℝ) :
    star witness ⬝ᵥ (pt (state v) *ᵥ witness) = (((1-3*v)/2 : ℝ) : ℂ) := by
  simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, witness, pt,
    state, singlet_apply, singletVec, Matrix.one_apply]
  ring

theorem ppt_bound {v : ℝ} (h : (pt (state v)).PosSemidef) : v ≤ 1/3 := by
  have hw := h.dotProduct_mulVec_nonneg witness
  rw [ppt_witness, Complex.zero_le_real] at hw
  linarith

def opposite (x y z : ℝ) : Pair :=
  ρ x y z ⊗ₖ ρ (-x) (-y) (-z) + ρ (-x) (-y) (-z) ⊗ₖ ρ x y z

theorem opposite_separable (x y z : ℝ) (h : x^2 + y^2 + z^2 = 1) :
    Separable (opposite x y z) := by
  have hp := (ρ_posSemidef_iff x y z).mpr h.le
  have hm := (ρ_posSemidef_iff (-x) (-y) (-z)).mpr (by simpa using h.le)
  exact (separable_product hp hm).add (separable_product hm hp)

set_option maxHeartbeats 1200000 in
theorem six_directions :
    state (1/3) = ((1/6 : ℝ) : ℂ) •
      (opposite 1 0 0 + opposite 0 1 0 + opposite 0 0 1) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [state, opposite, ρ_eq, singlet_apply, singletVec, Matrix.one_apply,
      Complex.I_mul_I] <;> ring_nf <;> norm_num [Complex.I_sq]

theorem at_threshold : Separable (state (1/3)) := by
  rw [six_directions]
  exact (((opposite_separable 1 0 0 (by norm_num)).add
    (opposite_separable 0 1 0 (by norm_num))).add
    (opposite_separable 0 0 1 (by norm_num))).smul (by norm_num)

theorem separable_iff {v : ℝ} (hv : 0 ≤ v) :
    Separable (state v) ↔ v ≤ 1/3 := by
  refine ⟨fun h => ppt_bound (separable_ppt h),fun h => ?_⟩
  have hi : Separable (1 : Pair) := by
    simpa using (separable_product (Matrix.PosSemidef.one (n := Fin 2) (R := ℂ))
      (Matrix.PosSemidef.one (n := Fin 2) (R := ℂ)))
  have mix : state v = ((3*v : ℝ) : ℂ) • state (1/3) +
      (((1-3*v)/4 : ℝ) : ℂ) • (1 : Pair) := by
    simp only [state,smul_add,smul_smul,add_assoc,← add_smul]
    push_cast
    ring_nf
  rw [mix]
  exact (at_threshold.smul (by positivity)).add (hi.smul (by linarith))

theorem ppt_iff_separable {v : ℝ} (hv : 0 ≤ v) :
    (pt (state v)).PosSemidef ↔ Separable (state v) :=
  ⟨fun h => (separable_iff hv).mpr (ppt_bound h),separable_ppt⟩

end
end Theory.WernerPair
