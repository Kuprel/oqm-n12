import math.TilesCheck
import math.TilesDecomp
import math.TilesIsometry
import math.TilesState
import math.GainEntangled
import math.BellManyCopies

/-!
# The exact entanglement threshold of noisy Tiles

`noisyTiles e = (1 - e) ρ_Tiles + e 1/9` mixes the Tiles bound entangled state with white noise.
There is a number `e₀ = 0.13518800904732473041772635031…` such that, for `0 ≤ e ≤ 1`:
* for `e < e₀` the state has a strict realignment gain (`Gain`; the proof filters one copy), so
  it is entangled and, by `manyCopyNonlocality_of_gain`, many-copy Bell nonlocal;
* for `e ≥ e₀` the state is separable.
So the separability threshold of the family equals its filtered realignment threshold, and every
entangled member of the family is many-copy Bell nonlocal.

The number `e₀` is the first coordinate of an exact zero of a square system of 29 polynomial
and rational equations (`TilesSystem.lean`), found by a fixed-point argument whose interval
arithmetic is checked by the Lean kernel (`TilesCheck.lean`).
-/

namespace Theory.Tiles
open Theory.BellSigns UnsolvedTargets

theorem frame_c (x : Fin 29 → ℝ) : (frame x).c = pq x := rfl

@[simp] theorem fin3_mk_two (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := rfl

theorem side11 (x : Fin 29 → ℝ) : (side x).getD 11 0 = trPf x ^ 2 - frobP x := by
  simp only [side, List.getD_cons_succ, List.getD_cons_zero, frame_c, ar_add_real, ar_sub_real,
    ar_mul_real, k2_real, ar_ofQ_real, trPf, frobP]
  push_cast; ring

theorem side12 (x : Fin 29 → ℝ) : (side x).getD 12 0 =
    4 * (lf x (nu (arep x 0)) * lf x (nu (brep x 0)) + lf x (nu (arep x 1)) * lf x (nu (brep x 1)) +
      lf x (nu (arep x 2)) * lf x (nu (brep x 2))) - x 0 * trPf x ^ 2 / 9 := by
  simp only [side, List.getD_cons_succ, List.getD_cons_zero, frame_c, ar_add_real, ar_sub_real,
    ar_mul_real, k2_real, ar_ofQ_real, trPf, lf]
  push_cast; ring

theorem sum12 (x : Fin 29 → ℝ) : ∑ k : Fin 12, lf x (nu (fac x k).1) * lf x (nu (fac x k).2) =
    4 * (lf x (nu (arep x 0)) * lf x (nu (brep x 0)) + lf x (nu (arep x 1)) * lf x (nu (brep x 1)) +
      lf x (nu (arep x 2)) * lf x (nu (brep x 2))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [fac]
  norm_num
  simp only [lf_nu_rev3]
  ring

theorem lf_fac_ne (x : Fin 29 → ℝ) (ha : ∀ r, lf x (nu (arep x r)) ≠ 0)
    (hb : ∀ r, lf x (nu (brep x r)) ≠ 0) : ∀ k : Fin 12, lf x (nu (fac x k).1) ≠ 0 := by
  intro k
  fin_cases k
  · exact ha 0
  · show lf x (nu (rev3 (brep x 0))) ≠ 0; rw [lf_nu_rev3]; exact hb 0
  · show lf x (nu (rev3 (arep x 0))) ≠ 0; rw [lf_nu_rev3]; exact ha 0
  · exact hb 0
  · exact ha 1
  · show lf x (nu (rev3 (brep x 1))) ≠ 0; rw [lf_nu_rev3]; exact hb 1
  · show lf x (nu (rev3 (arep x 1))) ≠ 0; rw [lf_nu_rev3]; exact ha 1
  · exact hb 1
  · exact ha 2
  · show lf x (nu (rev3 (brep x 2))) ≠ 0; rw [lf_nu_rev3]; exact hb 2
  · show lf x (nu (rev3 (arep x 2))) ≠ 0; rw [lf_nu_rev3]; exact ha 2
  · exact hb 2

/-- **The exact threshold.** -/
theorem noisyTiles_threshold :
    ∃ e₀ : ℝ, 13518800904732473041772635030 / 10 ^ 29 ≤ e₀ ∧
      e₀ ≤ 13518800904732473041772635032 / 10 ^ 29 ∧
      (∀ e, 0 ≤ e → e < e₀ → Gain (noisyTiles e)) ∧
      (∀ e, e₀ ≤ e → e ≤ 1 → Theory.Locc.Separable (noisyTiles e)) := by
  obtain ⟨x, hx, hsys⟩ := tiles_root
  have sg := tiles_side_sign hx
  have huu : dot6 (frame x).u (frame x).Gu ≠ 0 := (sg 0).2
  have hww : dot6 (frame x).w (frame x).Gw ≠ 0 := (sg 1).2
  have hm0 : mvec (frame x) (arep x 0) (brep x 0) (lrep x 0) 2 ≠ 0 := (sg 2).2
  have hm1 : mvec (frame x) (arep x 1) (brep x 1) (lrep x 1) 0 +
      mvec (frame x) (arep x 1) (brep x 1) (lrep x 1) 2 ≠ 0 := (sg 3).2
  have hm2 : mvec (frame x) (arep x 2) (brep x 2) (lrep x 2) 4 ≠ 0 := (sg 4).2
  have ha : ∀ r, lf x (nu (arep x r)) ≠ 0 := by
    intro r; fin_cases r
    exacts [(sg 5).2, (sg 6).2, (sg 7).2]
  have hb : ∀ r, lf x (nu (brep x r)) ≠ 0 := by
    intro r; fin_cases r
    exacts [(sg 8).2, (sg 9).2, (sg 10).2]
  have h11 : 0 < (side x).getD 11 0 := (sg 11).1 rfl
  have h12 : 0 < (side x).getD 12 0 := (sg 12).1 rfl
  have he0 : 0 < x 0 := (sg 13).1 rfl
  have he1 : 0 < (k1 : ℝ) - x 0 := (sg 14).1 rfl
  have hs : x 8 ≠ 0 := (sg 15).2
  have hl : ∀ r, lrep x r ≠ 0 := by
    intro r; fin_cases r
    exacts [(sg 16).2, (sg 17).2, (sg 18).2]
  rw [side11] at h11
  rw [side12] at h12
  rw [k1_real] at he1
  have hdec := tiles_decomp x hsys
  have hgram := tiles_gram x hsys huu hww hs hl hm0 hm1 hm2
  have hbox : |x 0 * (Sn : ℝ) - (tilesX.getD 0 DI.zero).m| ≤ (tilesX.getD 0 DI.zero).r := hx 0
  have hX : tilesX.getD 0 DI.zero = ⟨tilesCm.getD 0 0, tilesRN⟩ := rfl
  rw [hX] at hbox
  simp only [tilesCm, tilesRN, List.getD_cons_zero, Sn] at hbox
  rw [abs_le] at hbox
  refine ⟨x 0, ?_, ?_, fun e he hlt => ?_, fun e he he' => ?_⟩
  · push_cast at hbox ⊢; linarith [hbox.1]
  · push_cast at hbox ⊢; linarith [hbox.2]
  · rw [noisyTiles_eq]
    exact tiles_gain x hdec hgram (lf_fac_ne x ha hb) (by linarith) (by rw [sum12]; linarith)
      (by linarith) he hlt
  · rw [noisyTiles_eq]
    exact separable_above (separable_of_decomp x hdec) (by linarith) he he'

/-- For `0 ≤ e ≤ 1`, the noisy Tiles state is separable exactly when `e ≥ e₀`; below `e₀` it has a
strict realignment gain (`Gain`; the proof filters one copy). -/
theorem noisyTiles_separable_iff :
    ∃ e₀ : ℝ, 13518800904732473041772635030 / 10 ^ 29 ≤ e₀ ∧
      e₀ ≤ 13518800904732473041772635032 / 10 ^ 29 ∧
      ∀ e, 0 ≤ e → e ≤ 1 → (Theory.Locc.Separable (noisyTiles e) ↔ e₀ ≤ e) ∧
        (e < e₀ → Gain (noisyTiles e)) := by
  obtain ⟨e₀, hlo, hhi, hg, hs⟩ := noisyTiles_threshold
  refine ⟨e₀, hlo, hhi, fun e h0 h1 => ⟨⟨fun hsep => ?_, fun he => hs e he h1⟩, hg e h0⟩⟩
  by_contra hlt
  exact not_separable_of_gain (hg e h0 (lt_of_not_ge hlt)) hsep

/-- **N12 for noisy Tiles.** Every entangled state of the family is many-copy Bell nonlocal. -/
theorem noisyTiles_manyCopy {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1)
    (hent : ¬ Theory.Locc.Separable (noisyTiles e)) : Conclusion (noisyTiles e) := by
  obtain ⟨e₀, -, -, hg, hs⟩ := noisyTiles_threshold
  have hlt : e < e₀ := lt_of_not_ge fun he => hent (hs e he h1)
  exact manyCopyNonlocality_of_gain (noisyTiles_density h0 h1) (hg e h0 hlt)

end Theory.Tiles
