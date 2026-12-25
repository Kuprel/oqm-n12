import math.TilesMain
import math.WernerTwoCopies

/-!
# The threshold with one copy

`noisyTiles_threshold` allows filters on any finite number of copies. Here one copy is part of the
statement: below the threshold, a filter on a single copy of the noisy Tiles state is enough.
-/

namespace Theory.Tiles
open Theory.BellSigns UnsolvedTargets

open scoped Matrix Kronecker in
/-- `tiles_gain` with one copy. -/
theorem tiles_gain_one (x : Fin 29 → ℝ)
    (hdec : ∀ i j : Fin 9, rhoE (x 0) i j = dsum x i j)
    (hgram : ∀ j k : Fin 12,
      Bf x (nu (fac x j).1) (nu (fac x k).1) * (lf x (nu (fac x j).2) * lf x (nu (fac x k).2)) =
        Bf x (nu (fac x j).2) (nu (fac x k).2) * (lf x (nu (fac x j).1) * lf x (nu (fac x k).1)))
    (hla : ∀ k : Fin 12, lf x (nu (fac x k).1) ≠ 0)
    (hfrob : frobP x < trPf x ^ 2)
    (htT : trPf x ^ 2 * x 0 / 9 < ∑ k : Fin 12, lf x (nu (fac x k).1) * lf x (nu (fac x k).2))
    (he1 : x 0 < 1) {e : ℝ} (he : 0 ≤ e) (hlt : e < x 0) :
    TwoCopy.GainAt (rhoMat e) 1 := by
  -- the contraction from the Gram identities
  have hx0 : ∀ k, mass (Hm x *ᵥ ofR (fac x k).1) ≠ 0 := fun k => by rw [mass_Hm]; exact hla k
  have hg : ∀ j k, mass (Hm x *ᵥ ofR (fac x j).2) * mass (Hm x *ᵥ ofR (fac x k).2) *
        ‖∑ i, star ((Hm x *ᵥ ofR (fac x j).1) i) * (Hm x *ᵥ ofR (fac x k).1) i‖ ^ 2 =
      mass (Hm x *ᵥ ofR (fac x j).1) * mass (Hm x *ᵥ ofR (fac x k).1) *
        ‖∑ i, star ((Hm x *ᵥ ofR (fac x j).2) i) * (Hm x *ᵥ ofR (fac x k).2) i‖ ^ 2 := by
    intro j k
    simp only [mass_Hm, inner_Hm_sq]
    linear_combination hgram j k
  obtain ⟨T, hT, hpair⟩ := gram_pairing (fun k => Hm x *ᵥ ofR (fac x k).1)
    (fun k => Hm x *ᵥ ofR (fac x k).2) hx0 hg
  simp only [mass_Hm] at hpair
  obtain ⟨tS, htS⟩ : ∃ t : ℝ, t = ∑ k : Fin 12, lf x (nu (fac x k).1) * lf x (nu (fac x k).2) :=
    ⟨_, rfl⟩
  rw [← htS] at hpair htT
  -- white noise
  have hz : ‖pairing T (align (Pmat (pq x) ⊗ₖ Pmat (pq x)))‖ ≤ frobP x :=
    (pairing_kron_le hT (Pmat (pq x))).trans_eq (mass_Pmat (pq x))
  -- the noisy state as an affine combination
  obtain ⟨α, hα⟩ : ∃ a : ℝ, a = (1 - e) / (1 - x 0) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ b : ℝ, b = (e - x 0) / (9 * (1 - x 0)) := ⟨_, rfl⟩
  have hne : (1 - x 0) ≠ 0 := (sub_pos.2 he1).ne'
  have hαp : 0 < α := by rw [hα]; exact div_pos (by linarith) (by linarith)
  have hβn : β < 0 := by rw [hβ]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hσ : compress (pile 1 (rhoMat e)) (lift1 (Hm x)) (lift1 (Hm x)) =
      (α : ℂ) • prodSum (fun k => Hm x *ᵥ ofR (fac x k).1) (fun k => Hm x *ᵥ ofR (fac x k).2) +
        (β : ℂ) • (Pmat (pq x) ⊗ₖ Pmat (pq x)) := by
    rw [compress_pile_one, rhoMat_lin e (x 0) α β he1 hα hβ, compress_lin, rhoMat_thr x hdec,
      compress_prodSum, compress_one, Hm_conj, Hm_sq]
  have htr : (compress (pile 1 (rhoMat e)) (lift1 (Hm x)) (lift1 (Hm x))).trace =
      ((α * tS + β * trPf x ^ 2 : ℝ) : ℂ) := by
    rw [hσ, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_prodSum,
      Matrix.trace_kronecker, trace_Pmat]
    simp only [mass_Hm, smul_eq_mul]
    rw [← htS, trPf]
    push_cast
    ring
  have hv : 0 < α * tS + β * trPf x ^ 2 := by
    have e1 : α * tS + β * trPf x ^ 2 = α * (tS - trPf x ^ 2 * x 0 / 9) + e * trPf x ^ 2 / 9 := by
      rw [hα, hβ]
      field_simp
      ring
    rw [e1]
    exact add_pos_of_pos_of_nonneg (mul_pos hαp (by linarith))
      (div_nonneg (mul_nonneg he (sq_nonneg _)) (by norm_num))
  have hgt : α * tS + β * trPf x ^ 2 <
      ‖pairing T (align (compress (pile 1 (rhoMat e)) (lift1 (Hm x)) (lift1 (Hm x))))‖ := by
    rw [hσ, pairing_align_lin, hpair]
    refine lt_of_lt_of_le ?_ (Complex.re_le_norm _)
    simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    have h1 := (Complex.re_le_norm (pairing T (align (Pmat (pq x) ⊗ₖ Pmat (pq x))))).trans hz
    have h2 := mul_le_mul_of_nonpos_left h1 hβn.le
    have h3 := mul_lt_mul_of_neg_left hfrob hβn
    linarith
  exact ⟨Fin 3, Fin 3, inferInstance, inferInstance, lift1 (Hm x), lift1 (Hm x), T, _,
    hT, hv, htr, hgt⟩


/-- **The exact threshold, with one copy.** -/
theorem noisyTiles_threshold_one :
    ∃ e₀ : ℝ, 13518800904732473041772635030 / 10 ^ 29 ≤ e₀ ∧
      e₀ ≤ 13518800904732473041772635032 / 10 ^ 29 ∧
      (∀ e, 0 ≤ e → e < e₀ → TwoCopy.GainAt (noisyTiles e) 1) ∧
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
    exact tiles_gain_one x hdec hgram (lf_fac_ne x ha hb) (by linarith) (by rw [sum12]; linarith)
      (by linarith) he hlt
  · rw [noisyTiles_eq]
    exact separable_above (separable_of_decomp x hdec) (by linarith) he he'

end Theory.Tiles
