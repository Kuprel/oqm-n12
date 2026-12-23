import math.TilesSystem

/-!
# The isometry `O` and the Gram identities

`omap (frame x)` is an isometry of the form `Bf x` with `O u = u`, `ℓ ∘ O = ℓ` and
`O ∘ O = Ad_R`. At a zero of the system each orbit representative satisfies
`ν(a) = λ O ν(b)` in all six coordinates (the dropped one by the quadric `B(Z,Z) = ℓ(Z)²`),
hence so do all twelve product vectors, and the two families of factors have proportional
Gram matrices.
-/

namespace Theory.Tiles

section IsoBasic

variable (x : Fin 29 → ℝ)

/-! ### Fields of the frame -/

theorem iso_fG : (frame x).G = grows (pq x) := rfl
theorem iso_fu : (frame x).u = uvec x := rfl
theorem iso_fl : (frame x).l = ell (pq x) := rfl
theorem iso_fc : (frame x).c = pq x := rfl
theorem iso_fGu : (frame x).Gu = gmul (frame x).G (frame x).u := rfl
theorem iso_fGw : (frame x).Gw = gmul (frame x).G (frame x).w := rfl
theorem iso_fiuu : (frame x).iuu = (dot6 (frame x).u (frame x).Gu)⁻¹ := rfl
theorem iso_fiww : (frame x).iww = (dot6 (frame x).w (frame x).Gw)⁻¹ := rfl
theorem iso_fis : (frame x).is = (x 8)⁻¹ := rfl
theorem iso_fg11 : (frame x).g11 = (frame x).G 0 0 - k2 * (frame x).G 0 2 + (frame x).G 2 2 := rfl
theorem iso_fg12 : (frame x).g12 =
    (frame x).G 0 3 - (frame x).G 0 5 - (frame x).G 2 3 + (frame x).G 2 5 := rfl
theorem iso_fg22 : (frame x).g22 = (frame x).G 3 3 - k2 * (frame x).G 3 5 + (frame x).G 5 5 := rfl

/-! ### Linear algebra of `dot6` and `Bf` -/

theorem iso_dot6_comm (X Y : V6 ℝ) : dot6 X Y = dot6 Y X := by
  simp only [dot6, ar_add_real, ar_mul_real]; ring

theorem iso_Bf_add_left (X Y Z : V6 ℝ) : Bf x (X + Y) Z = Bf x X Z + Bf x Y Z := by
  simp only [Bf, dot6, Pi.add_apply, ar_add_real, ar_mul_real]; ring

theorem iso_Bf_add_right (X Y Z : V6 ℝ) : Bf x X (Y + Z) = Bf x X Y + Bf x X Z := by
  simp [Bf, dot6, gmul]; ring

theorem iso_Bf_smul_left (c : ℝ) (X Y : V6 ℝ) : Bf x (c • X) Y = c * Bf x X Y := by
  simp only [Bf, dot6, Pi.smul_apply, smul_eq_mul, ar_add_real, ar_mul_real]; ring

theorem iso_Bf_smul_right (c : ℝ) (X Y : V6 ℝ) : Bf x X (c • Y) = c * Bf x X Y := by
  simp [Bf, dot6, gmul]; ring

theorem iso_Bf_neg_left (X Y : V6 ℝ) : Bf x (-X) Y = -Bf x X Y := by
  simp only [Bf, dot6, Pi.neg_apply, ar_add_real, ar_mul_real]; ring

theorem iso_Bf_neg_right (X Y : V6 ℝ) : Bf x X (-Y) = -Bf x X Y := by
  simp [Bf, dot6, gmul]; ring

theorem iso_Bf_sub_left (X Y Z : V6 ℝ) : Bf x (X - Y) Z = Bf x X Z - Bf x Y Z := by
  simp only [Bf, dot6, Pi.sub_apply, ar_add_real, ar_mul_real]; ring

theorem iso_Bf_sub_right (X Y Z : V6 ℝ) : Bf x X (Y - Z) = Bf x X Y - Bf x X Z := by
  simp [Bf, dot6, gmul]; ring

theorem iso_Bf_comm (X Y : V6 ℝ) : Bf x X Y = Bf x Y X := by
  simp [Bf, dot6, gmul, iso_fG, grows]; ring

theorem iso_Bf_adR (X Y : V6 ℝ) : Bf x (adR X) (adR Y) = Bf x X Y := by
  simp [Bf, dot6, gmul, iso_fG, grows, adR]; ring

/-! ### The splitting `V6 = E₊ ⊕ E₋` -/

def isoF5 : V6 ℝ := ![1, 0, -1, 0, 0, 0]
def isoF6 : V6 ℝ := ![0, 0, 0, 1, 0, -1]
noncomputable def isoP (X : V6 ℝ) : V6 ℝ :=
  ![(X 0 + X 2) / 2, X 1, (X 0 + X 2) / 2, (X 3 + X 5) / 2, X 4, (X 3 + X 5) / 2]
noncomputable def isoY1 (X : V6 ℝ) : ℝ := (X 0 - X 2) / 2
noncomputable def isoY2 (X : V6 ℝ) : ℝ := (X 3 - X 5) / 2

theorem iso_decomp (X : V6 ℝ) : X = isoP X + isoY1 X • isoF5 + isoY2 X • isoF6 := by
  ext i; fin_cases i <;> simp [isoP, isoY1, isoY2, isoF5, isoF6] <;> ring

theorem iso_adR_P (X : V6 ℝ) : adR (isoP X) = isoP X := by
  ext i; fin_cases i <;> simp [isoP, adR]

theorem iso_adR_F5 : adR isoF5 = -isoF5 := by
  ext i; fin_cases i <;> simp [isoF5, adR]

theorem iso_adR_F6 : adR isoF6 = -isoF6 := by
  ext i; fin_cases i <;> simp [isoF6, adR]

theorem iso_adR_u : adR (frame x).u = (frame x).u := by
  ext i; fin_cases i <;> rfl

theorem iso_fw : (frame x).w =
    nvec x - (Bf x (nvec x) (frame x).u * (frame x).iuu) • (frame x).u := by
  ext i; fin_cases i <;> rfl

theorem iso_adR_w : adR (frame x).w = (frame x).w := by
  rw [iso_fw]; ext i; fin_cases i <;> simp [adR, nvec, iso_fu, uvec]

theorem iso_Bf_pm {X Y : V6 ℝ} (hX : adR X = X) (hY : adR Y = -Y) : Bf x X Y = 0 := by
  have h := iso_Bf_adR x X Y
  rw [hX, hY, iso_Bf_neg_right] at h
  linarith

theorem iso_Bf_mp {X Y : V6 ℝ} (hX : adR X = -X) (hY : adR Y = Y) : Bf x X Y = 0 := by
  rw [iso_Bf_comm]; exact iso_Bf_pm x hY hX

theorem iso_Bf_F5F5 : Bf x isoF5 isoF5 = (frame x).g11 := by
  rw [iso_fg11]; simp [Bf, dot6, gmul, isoF5, iso_fG, grows]; ring

theorem iso_Bf_F5F6 : Bf x isoF5 isoF6 = (frame x).g12 := by
  rw [iso_fg12]; simp [Bf, dot6, gmul, isoF5, isoF6, iso_fG, grows]; ring

theorem iso_Bf_F6F5 : Bf x isoF6 isoF5 = (frame x).g12 := by
  rw [iso_fg12]; simp [Bf, dot6, gmul, isoF5, isoF6, iso_fG, grows]; ring

theorem iso_Bf_F6F6 : Bf x isoF6 isoF6 = (frame x).g22 := by
  rw [iso_fg22]; simp [Bf, dot6, gmul, isoF6, iso_fG, grows]; ring

theorem iso_Bf_split (X Y : V6 ℝ) : Bf x X Y = Bf x (isoP X) (isoP Y) +
    isoY1 X * isoY1 Y * (frame x).g11 + isoY1 X * isoY2 Y * (frame x).g12 +
    isoY2 X * isoY1 Y * (frame x).g12 + isoY2 X * isoY2 Y * (frame x).g22 := by
  conv_lhs => rw [iso_decomp X, iso_decomp Y]
  have e1 := iso_Bf_pm x (iso_adR_P X) iso_adR_F5
  have e2 := iso_Bf_pm x (iso_adR_P X) iso_adR_F6
  have e3 := iso_Bf_mp x iso_adR_F5 (iso_adR_P Y)
  have e4 := iso_Bf_mp x iso_adR_F6 (iso_adR_P Y)
  simp only [iso_Bf_add_left, iso_Bf_add_right, iso_Bf_smul_left, iso_Bf_smul_right, e1, e2, e3,
    e4, iso_Bf_F5F5, iso_Bf_F5F6, iso_Bf_F6F5, iso_Bf_F6F6]
  ring

/-- `O X = -X₊ + 2 Π X + J X₋` as a vector identity. -/
theorem iso_omap_eq (X : V6 ℝ) : omap (frame x) X =
    -isoP X + (2 * (Bf x X (frame x).u * (frame x).iuu)) • (frame x).u
      + (2 * (Bf x X (frame x).w * (frame x).iww)) • (frame x).w
      + (((frame x).g22 * isoY2 X + (frame x).g12 * isoY1 X) * (frame x).is) • isoF5
      + ((-((frame x).g12 * isoY2 X) - (frame x).g11 * isoY1 X) * (frame x).is) • isoF6 := by
  have hu : dot6 (frame x).Gu X = Bf x X (frame x).u := by rw [iso_dot6_comm]; rfl
  have hw : dot6 (frame x).Gw X = Bf x X (frame x).w := by rw [iso_dot6_comm]; rfl
  ext i
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> simp [omap, hu, hw, isoP, isoY1, isoY2, isoF5, isoF6] <;> ring

theorem iso_plus_02 {X : V6 ℝ} (hX : adR X = X) : X 2 = X 0 := by
  have h := congrFun hX 0; simpa [adR] using h

theorem iso_plus_35 {X : V6 ℝ} (hX : adR X = X) : X 5 = X 3 := by
  have h := congrFun hX 3; simpa [adR] using h

theorem iso_P_of_plus {X : V6 ℝ} (hX : adR X = X) : isoP X = X := by
  have h02 := iso_plus_02 hX; have h35 := iso_plus_35 hX
  ext i; fin_cases i <;> simp [isoP, h02, h35]

theorem iso_Y1_of_plus {X : V6 ℝ} (hX : adR X = X) : isoY1 X = 0 := by
  simp [isoY1, iso_plus_02 hX]

theorem iso_Y2_of_plus {X : V6 ℝ} (hX : adR X = X) : isoY2 X = 0 := by
  simp [isoY2, iso_plus_35 hX]

theorem iso_omap_smul (c : ℝ) (X : V6 ℝ) : omap (frame x) (c • X) = c • omap (frame x) X := by
  ext i; fin_cases i <;> simp [omap, dot6] <;> ring

theorem iso_adR_adR (X : V6 ℝ) : adR (adR X) = X := by
  ext i; fin_cases i <;> rfl

theorem iso_adR_smul (c : ℝ) (X : V6 ℝ) : adR (c • X) = c • adR X := by
  ext i; fin_cases i <;> simp [adR]

theorem iso_nu_rev3 (a : Fin 3 → ℝ) : nu (rev3 a) = adR (nu a) := by
  ext i; fin_cases i <;> simp [nu, rev3, adR] <;> ring

theorem iso_lf_add (X Y : V6 ℝ) : lf x (X + Y) = lf x X + lf x Y := by
  simp only [lf, dot6, Pi.add_apply, ar_add_real, ar_mul_real]; ring

theorem iso_lf_sub (X Y : V6 ℝ) : lf x (X - Y) = lf x X - lf x Y := by
  simp only [lf, dot6, Pi.sub_apply, ar_add_real, ar_mul_real]; ring

theorem iso_lf_smul (c : ℝ) (X : V6 ℝ) : lf x (c • X) = c * lf x X := by
  simp only [lf, dot6, Pi.smul_apply, smul_eq_mul, ar_add_real, ar_mul_real]; ring

/-- The quadric: `B(ν a, ν a) = ℓ(ν a)²`. -/
theorem iso_quadric (a : Fin 3 → ℝ) : Bf x (nu a) (nu a) = lf x (nu a) ^ 2 := by
  simp [Bf, lf, dot6, gmul, nu, iso_fG, iso_fl, grows, ell]; ring

theorem iso_Gu02 : (frame x).Gu 2 = (frame x).Gu 0 := by
  simp [iso_fGu, iso_fG, iso_fu, gmul, grows, uvec, dot6]; ring

theorem iso_Gu35 : (frame x).Gu 5 = (frame x).Gu 3 := by
  simp [iso_fGu, iso_fG, iso_fu, gmul, grows, uvec, dot6]; ring

theorem iso_adR_sub (X Y : V6 ℝ) : adR (X - Y) = adR X - adR Y := by
  ext i; fin_cases i <;> rfl

theorem iso_dvec_eq (F : Frame ℝ) (a b : Fin 3 → ℝ) (l : ℝ) :
    dvec F a b l = nu a - l • omap F (nu b) := by
  ext i; fin_cases i <;> rfl

/-- `D · M S = B(D, S) - ℓ(D) ℓ(S)` with `S = ν(a) + λ O ν(b)`. -/
theorem iso_dot_mvec (Z : V6 ℝ) (a b : Fin 3 → ℝ) (l : ℝ) :
    dot6 Z (mvec (frame x) a b l) = Bf x Z (nu a + l • omap (frame x) (nu b)) -
      lf x Z * lf x (nu a + l • omap (frame x) (nu b)) := by
  have hS : nu a + l • omap (frame x) (nu b) =
      ![nu a 0 + l * omap (frame x) (nu b) 0, nu a 1 + l * omap (frame x) (nu b) 1,
        nu a 2 + l * omap (frame x) (nu b) 2, nu a 3 + l * omap (frame x) (nu b) 3,
        nu a 4 + l * omap (frame x) (nu b) 4, nu a 5 + l * omap (frame x) (nu b) 5] := by
    ext i; fin_cases i <;> rfl
  rw [hS]
  simp [mvec, Bf, lf, dot6]
  ring

theorem iso_vec_zero {X : V6 ℝ} (h0 : X 0 = 0) (h1 : X 1 = 0) (h2 : X 2 = 0) (h3 : X 3 = 0)
    (h4 : X 4 = 0) (h5 : X 5 = 0) : X = 0 := by
  ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4, h5]

end IsoBasic

/-! ### The isometry -/

section IsoHyp

theorem iso_hUU {x : Fin 29 → ℝ} (huu : dot6 (frame x).u (frame x).Gu ≠ 0) :
    Bf x (frame x).u (frame x).u * (frame x).iuu = 1 := by
  rw [iso_fiuu]; exact mul_inv_cancel₀ huu

theorem iso_hWW {x : Fin 29 → ℝ} (hww : dot6 (frame x).w (frame x).Gw ≠ 0) :
    Bf x (frame x).w (frame x).w * (frame x).iww = 1 := by
  rw [iso_fiww]; exact mul_inv_cancel₀ hww

theorem iso_hsi {x : Fin 29 → ℝ} (hs : x 8 ≠ 0) : x 8 * (frame x).is = 1 := by
  rw [iso_fis]; exact mul_inv_cancel₀ hs

theorem iso_Bf_u_w {x : Fin 29 → ℝ} (huu : dot6 (frame x).u (frame x).Gu ≠ 0) :
    Bf x (frame x).u (frame x).w = 0 := by
  have h := iso_hUU huu
  rw [iso_fw, iso_Bf_sub_right, iso_Bf_smul_right, iso_Bf_comm x (frame x).u (nvec x)]
  linear_combination (-(Bf x (nvec x) (frame x).u)) * h

theorem iso_Bf_w_u {x : Fin 29 → ℝ} (huu : dot6 (frame x).u (frame x).Gu ≠ 0) :
    Bf x (frame x).w (frame x).u = 0 := by
  rw [iso_Bf_comm]; exact iso_Bf_u_w huu

theorem iso_omap_u {x : Fin 29 → ℝ} (huu : dot6 (frame x).u (frame x).Gu ≠ 0) :
    omap (frame x) (frame x).u = (frame x).u := by
  rw [iso_omap_eq, iso_hUU huu, iso_Bf_u_w huu, iso_P_of_plus (iso_adR_u x),
    iso_Y1_of_plus (iso_adR_u x), iso_Y2_of_plus (iso_adR_u x)]
  ext i; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem iso_omap_w {x : Fin 29 → ℝ} (huu : dot6 (frame x).u (frame x).Gu ≠ 0)
    (hww : dot6 (frame x).w (frame x).Gw ≠ 0) :
    omap (frame x) (frame x).w = (frame x).w := by
  rw [iso_omap_eq, iso_hWW hww, iso_Bf_w_u huu, iso_P_of_plus (iso_adR_w x),
    iso_Y1_of_plus (iso_adR_w x), iso_Y2_of_plus (iso_adR_w x)]
  ext i; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- `O` is an isometry of `B`. -/
theorem iso_Bf_omap {x : Fin 29 → ℝ} (huu : dot6 (frame x).u (frame x).Gu ≠ 0)
    (hww : dot6 (frame x).w (frame x).Gw ≠ 0) (hs : x 8 ≠ 0)
    (hdet : x 8 * x 8 - ((frame x).g11 * (frame x).g22 - (frame x).g12 * (frame x).g12) = 0)
    (X Y : V6 ℝ) : Bf x (omap (frame x) X) (omap (frame x) Y) = Bf x X Y := by
  have hU := iso_hUU huu
  have hW := iso_hWW hww
  have hsi := iso_hsi hs
  have huw := iso_Bf_u_w huu
  have hwu := iso_Bf_w_u huu
  have pu : ∀ Z : V6 ℝ, Bf x Z (frame x).u = Bf x (isoP Z) (frame x).u := fun Z => by
    rw [iso_Bf_split x Z (frame x).u, iso_Y1_of_plus (iso_adR_u x),
      iso_Y2_of_plus (iso_adR_u x), iso_P_of_plus (iso_adR_u x)]; ring
  have pw : ∀ Z : V6 ℝ, Bf x Z (frame x).w = Bf x (isoP Z) (frame x).w := fun Z => by
    rw [iso_Bf_split x Z (frame x).w, iso_Y1_of_plus (iso_adR_w x),
      iso_Y2_of_plus (iso_adR_w x), iso_P_of_plus (iso_adR_w x)]; ring
  rw [iso_omap_eq x X, iso_omap_eq x Y, iso_Bf_split x X Y, pu X, pu Y, pw X, pw Y]
  simp only [iso_Bf_add_left, iso_Bf_add_right, iso_Bf_smul_left, iso_Bf_smul_right,
    iso_Bf_neg_left, iso_Bf_neg_right, iso_Bf_pm, iso_Bf_mp, iso_adR_P, iso_adR_F5, iso_adR_F6,
    iso_adR_u, iso_adR_w, huw, hwu, iso_Bf_F5F5, iso_Bf_F5F6, iso_Bf_F6F5, iso_Bf_F6F6,
    iso_Bf_comm x (frame x).u (isoP Y), iso_Bf_comm x (frame x).w (isoP Y)]
  linear_combination
    (4 * Bf x (isoP X) (frame x).u * Bf x (isoP Y) (frame x).u * (frame x).iuu) * hU +
    (4 * Bf x (isoP X) (frame x).w * Bf x (isoP Y) (frame x).w * (frame x).iww) * hW +
    (-((frame x).is ^ 2) * (isoY1 X * isoY1 Y * (frame x).g11 + isoY1 X * isoY2 Y * (frame x).g12 +
      isoY2 X * isoY1 Y * (frame x).g12 + isoY2 X * isoY2 Y * (frame x).g22)) * hdet +
    ((x 8 * (frame x).is + 1) * (isoY1 X * isoY1 Y * (frame x).g11 +
      isoY1 X * isoY2 Y * (frame x).g12 + isoY2 X * isoY1 Y * (frame x).g12 +
      isoY2 X * isoY2 Y * (frame x).g22)) * hsi

end IsoHyp

/-! ### The hypotheses used, as a bundle -/

structure IsoHyps (x : Fin 29 → ℝ) : Prop where
  huu : dot6 (frame x).u (frame x).Gu ≠ 0
  hww : dot6 (frame x).w (frame x).Gw ≠ 0
  hs : x 8 ≠ 0
  hdet : x 8 * x 8 - ((frame x).g11 * (frame x).g22 - (frame x).g12 * (frame x).g12) = 0
  e12 : (frame x).Gu 0 + (frame x).Gu 2 - k2 * (frame x).c 0 = 0
  e13 : (frame x).Gu 1 - (frame x).c 3 = 0
  e14 : (frame x).Gu 4 - k2 * (frame x).c 2 = 0
  e15 : (frame x).Gu 3 + (frame x).Gu 5 - k2 * (k2 * (frame x).c 1) = 0

section IsoMain

variable {x : Fin 29 → ℝ} (H : IsoHyps x)
include H

theorem iso_J1 (y1 y2 : ℝ) :
    ((frame x).g22 * ((-((frame x).g12 * y2) - (frame x).g11 * y1) * (frame x).is) +
      (frame x).g12 * (((frame x).g22 * y2 + (frame x).g12 * y1) * (frame x).is)) *
        (frame x).is = -y1 := by
  have hsi := iso_hsi H.hs
  linear_combination (y1 * (frame x).is ^ 2) * H.hdet - (y1 * (x 8 * (frame x).is + 1)) * hsi

theorem iso_J2 (y1 y2 : ℝ) :
    (-((frame x).g12 * ((-((frame x).g12 * y2) - (frame x).g11 * y1) * (frame x).is)) -
      (frame x).g11 * (((frame x).g22 * y2 + (frame x).g12 * y1) * (frame x).is)) *
        (frame x).is = -y2 := by
  have hsi := iso_hsi H.hs
  linear_combination (y2 * (frame x).is ^ 2) * H.hdet - (y2 * (x 8 * (frame x).is + 1)) * hsi

theorem iso_isom (X Y : V6 ℝ) : Bf x (omap (frame x) X) (omap (frame x) Y) = Bf x X Y :=
  iso_Bf_omap H.huu H.hww H.hs H.hdet X Y

/-- `O ∘ O = Ad_R`. -/
theorem iso_omap_omap (X : V6 ℝ) : omap (frame x) (omap (frame x) X) = adR X := by
  have h1 : Bf x (omap (frame x) X) (frame x).u = Bf x X (frame x).u := by
    conv_lhs => rw [← iso_omap_u H.huu]
    exact iso_isom H X (frame x).u
  have h2 : Bf x (omap (frame x) X) (frame x).w = Bf x X (frame x).w := by
    conv_lhs => rw [← iso_omap_w H.huu H.hww]
    exact iso_isom H X (frame x).w
  have u02 := iso_plus_02 (iso_adR_u x)
  have u35 := iso_plus_35 (iso_adR_u x)
  have w02 := iso_plus_02 (iso_adR_w x)
  have w35 := iso_plus_35 (iso_adR_w x)
  rw [iso_omap_eq x (omap (frame x) X), h1, h2, iso_omap_eq x X]
  ext i
  simp only [isoP, isoY1, isoY2, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> simp [isoF5, isoF6, adR, u02, u35, w02, w35] <;> first
    | ring1
    | linear_combination iso_J1 H ((X 0 - X 2) / 2) ((X 3 - X 5) / 2)
    | linear_combination (-1 : ℝ) * iso_J1 H ((X 0 - X 2) / 2) ((X 3 - X 5) / 2)
    | linear_combination iso_J2 H ((X 0 - X 2) / 2) ((X 3 - X 5) / 2)
    | linear_combination (-1 : ℝ) * iso_J2 H ((X 0 - X 2) / 2) ((X 3 - X 5) / 2)

theorem iso_omap_adR (X : V6 ℝ) : omap (frame x) (adR X) = adR (omap (frame x) X) := by
  rw [← iso_omap_omap H (omap (frame x) X), ← iso_omap_omap H X]

/-- `ℓ(X) = B(X, u)`. -/
theorem iso_lf_eq (X : V6 ℝ) : lf x X = Bf x X (frame x).u := by
  have hB : Bf x X (frame x).u = dot6 X (frame x).Gu := rfl
  have g02 := iso_Gu02 x
  have g35 := iso_Gu35 x
  have e12 := H.e12
  have e13 := H.e13
  have e14 := H.e14
  have e15 := H.e15
  simp only [k2_real, iso_fc] at e12 e13 e14 e15
  rw [hB]
  simp [lf, iso_fl, ell, dot6]
  linear_combination (-(X 0 + X 2) / 2) * e12 + ((X 0 - X 2) / 2) * g02 - X 1 * e13 -
    X 4 * e14 + (-(X 3 + X 5) / 2) * e15 + ((X 3 - X 5) / 2) * g35

theorem iso_lf_omap (X : V6 ℝ) : lf x (omap (frame x) X) = lf x X := by
  rw [iso_lf_eq H, iso_lf_eq H X]
  conv_lhs => rw [← iso_omap_u H.huu]
  exact iso_isom H X (frame x).u


theorem iso_rep_dot (a b : Fin 3 → ℝ) (l : ℝ) :
    dot6 (dvec (frame x) a b l) (mvec (frame x) a b l) = 0 := by
  rw [iso_dot_mvec, iso_dvec_eq]
  have e1 := iso_quadric x a
  have e2 := iso_quadric x b
  have e3 := iso_Bf_comm x (nu a) (omap (frame x) (nu b))
  have e4 := iso_isom H (nu b) (nu b)
  have e5 := iso_lf_omap H (nu b)
  simp only [iso_Bf_sub_left, iso_Bf_add_right, iso_Bf_smul_left, iso_Bf_smul_right, iso_lf_add,
    iso_lf_sub, iso_lf_smul]
  linear_combination e1 + l * e3 - l ^ 2 * e4 - l ^ 2 * e2 +
    l ^ 2 * (lf x (omap (frame x) (nu b)) + lf x (nu b)) * e5

omit H in
theorem iso_rep_of {a b : Fin 3 → ℝ} {l : ℝ} (hD : dvec (frame x) a b l = 0) :
    nu a = l • omap (frame x) (nu b) := by
  rw [iso_dvec_eq] at hD; exact sub_eq_zero.mp hD

theorem iso_rep0 (h0 : dvec (frame x) (arep x 0) (brep x 0) (lrep x 0) 0 = 0)
    (h1 : dvec (frame x) (arep x 0) (brep x 0) (lrep x 0) 1 = 0)
    (h3 : dvec (frame x) (arep x 0) (brep x 0) (lrep x 0) 3 = 0)
    (h4 : dvec (frame x) (arep x 0) (brep x 0) (lrep x 0) 4 = 0)
    (h5 : dvec (frame x) (arep x 0) (brep x 0) (lrep x 0) 5 = 0)
    (hm : mvec (frame x) (arep x 0) (brep x 0) (lrep x 0) 2 ≠ 0) :
    nu (arep x 0) = lrep x 0 • omap (frame x) (nu (brep x 0)) := by
  have hd := iso_rep_dot H (arep x 0) (brep x 0) (lrep x 0)
  simp only [dot6, ar_add_real, ar_mul_real] at hd
  rw [h0, h1, h3, h4, h5] at hd
  have h2 : dvec (frame x) (arep x 0) (brep x 0) (lrep x 0) 2 *
      mvec (frame x) (arep x 0) (brep x 0) (lrep x 0) 2 = 0 := by linear_combination hd
  exact iso_rep_of (iso_vec_zero h0 h1 ((mul_eq_zero.mp h2).resolve_right hm) h3 h4 h5)

theorem iso_rep1 (h1 : dvec (frame x) (arep x 1) (brep x 1) (lrep x 1) 1 = 0)
    (h4 : dvec (frame x) (arep x 1) (brep x 1) (lrep x 1) 4 = 0)
    (h3 : dvec (frame x) (arep x 1) (brep x 1) (lrep x 1) 3 = 0)
    (hm : mvec (frame x) (arep x 1) (brep x 1) (lrep x 1) 0 +
      mvec (frame x) (arep x 1) (brep x 1) (lrep x 1) 2 ≠ 0) :
    nu (arep x 1) = lrep x 1 • omap (frame x) (nu (brep x 1)) := by
  have ha : adR (nu (arep x 1)) = nu (arep x 1) := by
    ext i; fin_cases i <;> simp [adR, nu, arep]
  have hb : adR (nu (brep x 1)) = nu (brep x 1) := by
    ext i; fin_cases i <;> simp [adR, nu, brep] <;> ring
  have hplus : adR (dvec (frame x) (arep x 1) (brep x 1) (lrep x 1)) =
      dvec (frame x) (arep x 1) (brep x 1) (lrep x 1) := by
    rw [iso_dvec_eq, iso_adR_sub, iso_adR_smul, ← iso_omap_adR H, ha, hb]
  have h02 := iso_plus_02 hplus
  have h35 := iso_plus_35 hplus
  have hd := iso_rep_dot H (arep x 1) (brep x 1) (lrep x 1)
  simp only [dot6, ar_add_real, ar_mul_real] at hd
  rw [h02, h35, h1, h3, h4] at hd
  have h0' : dvec (frame x) (arep x 1) (brep x 1) (lrep x 1) 0 *
      (mvec (frame x) (arep x 1) (brep x 1) (lrep x 1) 0 +
        mvec (frame x) (arep x 1) (brep x 1) (lrep x 1) 2) = 0 := by linear_combination hd
  have h0 := (mul_eq_zero.mp h0').resolve_right hm
  exact iso_rep_of (iso_vec_zero h0 h1 (h02.trans h0) h3 h4 (h35.trans h3))

theorem iso_rep2 (h0 : dvec (frame x) (arep x 2) (brep x 2) (lrep x 2) 0 = 0)
    (h1 : dvec (frame x) (arep x 2) (brep x 2) (lrep x 2) 1 = 0)
    (h2 : dvec (frame x) (arep x 2) (brep x 2) (lrep x 2) 2 = 0)
    (h3 : dvec (frame x) (arep x 2) (brep x 2) (lrep x 2) 3 = 0)
    (h5 : dvec (frame x) (arep x 2) (brep x 2) (lrep x 2) 5 = 0)
    (hm : mvec (frame x) (arep x 2) (brep x 2) (lrep x 2) 4 ≠ 0) :
    nu (arep x 2) = lrep x 2 • omap (frame x) (nu (brep x 2)) := by
  have hd := iso_rep_dot H (arep x 2) (brep x 2) (lrep x 2)
  simp only [dot6, ar_add_real, ar_mul_real] at hd
  rw [h0, h1, h2, h3, h5] at hd
  have h4 : dvec (frame x) (arep x 2) (brep x 2) (lrep x 2) 4 *
      mvec (frame x) (arep x 2) (brep x 2) (lrep x 2) 4 = 0 := by linear_combination hd
  exact iso_rep_of (iso_vec_zero h0 h1 h2 h3 ((mul_eq_zero.mp h4).resolve_right hm) h5)

/-- From `ν a = λ O ν b`, the other three members of the orbit. -/
theorem iso_four {a b : Fin 3 → ℝ} {l : ℝ} (hl : l ≠ 0) (h : nu a = l • omap (frame x) (nu b)) :
    nu (rev3 b) = l⁻¹ • omap (frame x) (nu a) ∧
      nu (rev3 a) = l • omap (frame x) (nu (rev3 b)) ∧
      nu b = l⁻¹ • omap (frame x) (nu (rev3 a)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [h, iso_omap_smul, iso_omap_omap H, ← iso_nu_rev3, smul_smul, inv_mul_cancel₀ hl, one_smul]
  · rw [iso_nu_rev3 a, iso_nu_rev3 b, h, iso_adR_smul, iso_omap_adR H]
  · rw [iso_nu_rev3, h, iso_adR_smul, iso_omap_smul, ← iso_omap_adR H, iso_omap_omap H,
      iso_adR_adR, smul_smul, inv_mul_cancel₀ hl, one_smul]

theorem iso_fac_rel
    (hrep : ∀ r : Fin 3, nu (arep x r) = lrep x r • omap (frame x) (nu (brep x r)))
    (hl : ∀ r, lrep x r ≠ 0) (k : Fin 12) :
    ∃ μ : ℝ, nu (fac x k).1 = μ • omap (frame x) (nu (fac x k).2) := by
  obtain ⟨k, hk⟩ := k
  have h0 := hrep ⟨k / 4, by omega⟩
  have h4 := iso_four H (hl ⟨k / 4, by omega⟩) h0
  unfold fac
  dsimp only
  split
  · exact ⟨_, h0⟩
  · exact ⟨_, h4.1⟩
  · exact ⟨_, h4.2.1⟩
  · exact ⟨_, h4.2.2⟩

end IsoMain

theorem iso_hyps (x : Fin 29 → ℝ) (hsys : ∀ i : Fin 29, (sys x).getD i 0 = 0)
    (huu : dot6 (frame x).u (frame x).Gu ≠ 0) (hww : dot6 (frame x).w (frame x).Gw ≠ 0)
    (hs : x 8 ≠ 0) : IsoHyps x where
  huu := huu
  hww := hww
  hs := hs
  hdet := hsys 11
  e12 := hsys 12
  e13 := hsys 13
  e14 := hsys 14
  e15 := hsys 15

/-- `ℓ` is invariant under the flip `R`. -/
theorem lf_nu_rev3 (x : Fin 29 → ℝ) (a : Fin 3 → ℝ) : lf x (nu (rev3 a)) = lf x (nu a) := by
  simp [lf, iso_fl, ell, nu, rev3, dot6]; ring

theorem tiles_gram (x : Fin 29 → ℝ) (hsys : ∀ i : Fin 29, (sys x).getD i 0 = 0)
    (huu : dot6 (frame x).u (frame x).Gu ≠ 0) (hww : dot6 (frame x).w (frame x).Gw ≠ 0)
    (hs : x 8 ≠ 0) (hl : ∀ r, lrep x r ≠ 0)
    (hm0 : mvec (frame x) (arep x 0) (brep x 0) (lrep x 0) 2 ≠ 0)
    (hm1 : mvec (frame x) (arep x 1) (brep x 1) (lrep x 1) 0 +
      mvec (frame x) (arep x 1) (brep x 1) (lrep x 1) 2 ≠ 0)
    (hm2 : mvec (frame x) (arep x 2) (brep x 2) (lrep x 2) 4 ≠ 0) (j k : Fin 12) :
    Bf x (nu (fac x j).1) (nu (fac x k).1) * (lf x (nu (fac x j).2) * lf x (nu (fac x k).2)) =
      Bf x (nu (fac x j).2) (nu (fac x k).2) * (lf x (nu (fac x j).1) * lf x (nu (fac x k).1)) := by
  have H := iso_hyps x hsys huu hww hs
  have hrep : ∀ r : Fin 3, nu (arep x r) = lrep x r • omap (frame x) (nu (brep x r)) := by
    intro r; fin_cases r
    · exact iso_rep0 H (hsys 16) (hsys 17) (hsys 18) (hsys 19) (hsys 20) hm0
    · exact iso_rep1 H (hsys 21) (hsys 22) (hsys 23) hm1
    · exact iso_rep2 H (hsys 24) (hsys 25) (hsys 26) (hsys 27) (hsys 28) hm2
  obtain ⟨μj, hj⟩ := iso_fac_rel H hrep hl j
  obtain ⟨μk, hk⟩ := iso_fac_rel H hrep hl k
  rw [hj, hk, iso_Bf_smul_left, iso_Bf_smul_right, iso_isom H, iso_lf_smul, iso_lf_smul,
    iso_lf_omap H, iso_lf_omap H]
  ring

end Theory.Tiles
