import math.TilesGain
import math.ManyCopyTarget

/-!
# The Tiles state and its noisy family

The Tiles state is the normalised projector onto the complement of the Tiles unextendible
product basis. Its entries are the table `rt72 / 72` used by the system; the complement has an
integer orthogonal basis, which shows the state is positive. At a zero of the system the noisy
state is a sum of twelve real product projectors, so it is separable there and above.
-/

namespace Theory.Tiles
open Matrix UnsolvedTargets
open scoped Kronecker ComplexOrder MatrixOrder

/-- The Tiles unextendible product basis `ψ_k = α_k ⊗ β_k` (not normalised). -/
def tilesA : Fin 5 → Fin 3 → ℚ := ![![1, 0, 0], ![0, 0, 1], ![1, -1, 0], ![0, 1, -1], ![1, 1, 1]]
def tilesB : Fin 5 → Fin 3 → ℚ := ![![1, -1, 0], ![0, 1, -1], ![0, 0, 1], ![1, 0, 0], ![1, 1, 1]]
/-- `‖ψ_k‖²`. -/
def tilesN : Fin 5 → ℚ := ![2, 2, 2, 2, 9]

noncomputable def tilesPsi (k : Fin 5) : Fin 3 × Fin 3 → ℂ := fun p => ((tilesA k p.1 * tilesB k p.2 : ℚ) : ℂ)

/-- The Tiles bound entangled state `(1 - ∑ |ψ_k⟩⟨ψ_k| / ‖ψ_k‖²) / 4`. -/
noncomputable def tilesState : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  (1/4 : ℂ) • (1 - ∑ k, (((tilesN k)⁻¹ : ℚ) : ℂ) • vecMulVec (tilesPsi k) (tilesPsi k))

/-- The Tiles state with white noise of weight `e`. -/
noncomputable def noisyTiles (e : ℝ) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  ((1 - e : ℝ) : ℂ) • tilesState + ((e / 9 : ℝ) : ℂ) • 1

/-- The entries of the Tiles state, in exact arithmetic. -/
def tilesQ (p q : Fin 3 × Fin 3) : ℚ :=
  1/4 * ((if p = q then 1 else 0) - ∑ k, (tilesN k)⁻¹ * ((tilesA k p.1 * tilesB k p.2) * (tilesA k q.1 * tilesB k q.2)))

theorem tilesQ_eq : ∀ p q, tilesQ p q = rt72 (fidx p) (fidx q) / 72 := by decide +kernel

theorem tilesState_apply (p q : Fin 3 × Fin 3) :
    tilesState p q = (((rt72 (fidx p) (fidx q) / 72 : ℚ) : ℝ) : ℂ) := by
  rw [← tilesQ_eq]
  simp only [tilesState, tilesQ, Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply, vecMulVec_apply,
    tilesPsi, Matrix.one_apply, smul_eq_mul]
  push_cast
  split_ifs <;> simp

theorem noisyTiles_eq (e : ℝ) : noisyTiles e = rhoMat e := by
  ext p q
  have hf : fidx p = fidx q ↔ p = q := by
    constructor
    · intro h
      obtain ⟨p1, p2⟩ := p
      obtain ⟨q1, q2⟩ := q
      simp only [fidx, Fin.mk.injEq] at h
      ext <;> simp <;> omega
    · rintro rfl; rfl
  simp only [noisyTiles, rhoMat, rhoE, Matrix.add_apply, Matrix.smul_apply, tilesState_apply,
    Matrix.one_apply, of_apply, smul_eq_mul, ar_add_real, ar_sub_real, ar_mul_real, k1_real, k0_real,
    ar_ofQ_real, hf]
  split_ifs <;> push_cast <;> ring

/-- An integer orthogonal basis of the range of the Tiles state, and its squared norms. -/
def tilesPhi : Fin 4 → Fin 9 → ℚ :=
  ![![7, 7, -2, -2, -2, -2, -2, -2, -2], ![0, 0, 5, -2, -2, 5, -2, -2, -2],
    ![0, 0, 0, 3, -2, 0, 3, -2, -2], ![0, 0, 0, 0, 2, 0, 0, -1, -1]]
def tilesM : Fin 4 → ℚ := ![126, 70, 30, 6]

theorem tilesPhi_eq : ∀ p q : Fin 3 × Fin 3, rt72 (fidx p) (fidx q) / 72 =
    ∑ j, (4 * tilesM j)⁻¹ * (tilesPhi j (fidx p) * tilesPhi j (fidx q)) := by decide +kernel

noncomputable def phiC (j : Fin 4) : Fin 3 × Fin 3 → ℂ := fun p => ((tilesPhi j (fidx p) : ℚ) : ℂ)

theorem tilesState_eq_sum :
    tilesState = ∑ j, ((((4 * tilesM j)⁻¹ : ℚ) : ℝ) : ℂ) • vecMulVec (phiC j) (phiC j) := by
  ext p q
  rw [tilesState_apply, tilesPhi_eq]
  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, phiC, smul_eq_mul]
  push_cast
  rfl

theorem tilesState_psd : tilesState.PosSemidef := by
  rw [tilesState_eq_sum]
  refine posSemidef_sum _ fun j _ => ?_
  have hs : star (phiC j) = phiC j := by
    funext p; simp [phiC]
  have h := posSemidef_vecMulVec_self_star (phiC j)
  rw [hs] at h
  refine h.smul ?_
  have : (0 : ℚ) ≤ (4 * tilesM j)⁻¹ := by
    fin_cases j <;> simp [tilesM]
  exact_mod_cast this

theorem trace_tilesState : tilesState.trace = 1 := by
  have h : ∑ p : Fin 3 × Fin 3, rt72 (fidx p) (fidx p) / 72 = 1 := by decide +kernel
  simp only [trace, diag_apply, tilesState_apply]
  exact_mod_cast h

theorem noisyTiles_density {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) : density (noisyTiles e) := by
  refine ⟨?_, ?_⟩
  · refine (tilesState_psd.smul ?_).add (PosSemidef.one.smul ?_)
    · exact_mod_cast (sub_nonneg.mpr h1)
    · exact_mod_cast (div_nonneg h0 (by norm_num : (0:ℝ) ≤ 9))
  · simp only [noisyTiles, trace_add, trace_smul, trace_tilesState, trace_one, Fintype.card_prod,
      Fintype.card_fin, smul_eq_mul]
    push_cast
    ring

/-! ## Separability at and above a zero of the system -/

theorem separable_of_decomp (x : Fin 29 → ℝ) (hdec : ∀ i j : Fin 9, rhoE (x 0) i j = dsum x i j) :
    Theory.Locc.Separable (rhoMat (x 0)) := by
  rw [rhoMat_thr x hdec]
  refine ⟨Fin 12, inferInstance, fun k => vecMulVec (ofR (fac x k).1) (star (ofR (fac x k).1)),
    fun k => vecMulVec (ofR (fac x k).2) (star (ofR (fac x k).2)),
    fun k => posSemidef_vecMulVec_self_star _, fun k => posSemidef_vecMulVec_self_star _, ?_⟩
  unfold prodSum
  refine Finset.sum_congr rfl fun k _ => ?_
  ext p q
  simp only [vecMulVec_apply, kroneckerMap_apply, Pi.star_apply, star_mul']
  ring

theorem separable_above {e0 : ℝ} (hs : Theory.Locc.Separable (rhoMat e0)) (h1 : e0 < 1) {e : ℝ}
    (he : e0 ≤ e) (he1 : e ≤ 1) : Theory.Locc.Separable (rhoMat e) := by
  rw [rhoMat_lin e e0 _ _ h1 rfl rfl]
  have hd : 0 < 1 - e0 := by linarith
  refine (hs.smul (div_nonneg (by linarith) hd.le)).add ?_
  refine Theory.Locc.Separable.smul ?_ (div_nonneg (by linarith) (by positivity))
  rw [← Matrix.one_kronecker_one]
  exact Theory.Locc.separable_product PosSemidef.one PosSemidef.one

end Theory.Tiles
