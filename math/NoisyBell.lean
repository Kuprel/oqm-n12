import math.Locc

/-!
# How much white noise can a singlet tolerate?

The Bell operator for the four specified directions has trace zero.
Only the singlet term contributes to its average.
-/
namespace Theory.NoisyBell
open Matrix Locc
open scoped ComplexOrder Kronecker
noncomputable section

abbrev Pair := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

def state (v : ℝ) : Pair := (v : ℂ) • singlet + (((1-v)/4 : ℝ) : ℂ) • (1 : Pair)

theorem density (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    (state v).PosSemidef ∧ (state v).trace = 1 := by
  constructor
  · exact (singlet_posSemidef.smul (Complex.nonneg_iff.mpr ⟨hv,rfl⟩)).add
      (Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr
        ⟨div_nonneg (sub_nonneg.mpr hv') (by norm_num),rfl⟩))
  · rw [state,trace_add,trace_smul,trace_smul,singlet_trace,trace_one]
    simp only [smul_eq_mul,Fintype.card_prod,Fintype.card_fin]
    push_cast
    ring

def settings : Pair :=
  tilt 1 0 ⊗ₖ tilt (√2 / 2) (√2 / 2) + tilt 1 0 ⊗ₖ tilt (√2 / 2) (-(√2 / 2))
  + tilt 0 1 ⊗ₖ tilt (√2 / 2) (√2 / 2) - tilt 0 1 ⊗ₖ tilt (√2 / 2) (-(√2 / 2))

theorem traceless : settings.trace = 0 := by
  have e (c s : ℝ) : (tilt c s).trace = 0 := by simp [trace,Fin.sum_univ_two,tilt]
  simp [settings,trace_kronecker,e]

theorem score (v : ℝ) : (state v * settings).trace = ((-(2 * √2 * v) : ℝ) : ℂ) := by
  have e : (singlet * settings).trace = ((-(2 * √2) : ℝ) : ℂ) := singlet_chsh_sqrt_two
  rw [state,add_mul,smul_mul_assoc,smul_mul_assoc,one_mul,trace_add,trace_smul,
    trace_smul,traceless,e,smul_zero,add_zero,smul_eq_mul]
  push_cast
  ring

theorem magnitude (v : ℝ) (hv : 0 ≤ v) :
    |(state v * settings).trace.re| = 2 * √2 * v := by
  rw [score,Complex.ofReal_re,abs_neg,abs_of_nonneg (by positivity)]

theorem violation (v : ℝ) (hv : 0 ≤ v) :
    2 < |(state v * settings).trace.re| ↔ 1 / √2 < v := by
  rw [magnitude v hv,div_lt_iff₀ (by positivity),mul_assoc,mul_comm (√2) v]
  constructor <;> intro h <;> linarith

end
end Theory.NoisyBell
