import Mathlib

/-!
# Dyadic intervals in midpoint–radius form

An interval `⟨m, r⟩` (with `m : ℤ`, `r : ℕ`) stands for the real numbers `x` with
`|x * 2^128 - m| ≤ r`. Every operation below is computable on integers, so the Lean kernel
can evaluate long chains of them (`decide +kernel`), and each comes with a soundness lemma.
-/

namespace Theory.Tiles

/-- The scale `2^128`, as a literal so that the kernel does not recompute it. -/
def Sn : ℕ := 340282366920938463463374607431768211456
def Sc : ℤ := 340282366920938463463374607431768211456

theorem Sn_eq : Sn = 2 ^ 128 := by unfold Sn; norm_num
theorem Sc_eq : Sc = (Sn : ℤ) := by unfold Sc Sn; norm_num

structure DI where
  m : ℤ
  r : ℕ

namespace DI

/-- `x` lies in the interval `a`. -/
def mem (x : ℝ) (a : DI) : Prop := |x * (Sn : ℝ) - a.m| ≤ a.r

def zero : DI := ⟨0, 0⟩
def one : DI := ⟨Sc, 0⟩
def add (a b : DI) : DI := ⟨a.m + b.m, a.r + b.r⟩
def neg (a : DI) : DI := ⟨-a.m, a.r⟩
def sub (a b : DI) : DI := ⟨a.m - b.m, a.r + b.r⟩
def mul (a b : DI) : DI :=
  ⟨a.m * b.m / Sc, (a.m.natAbs * b.r + b.m.natAbs * a.r + a.r * b.r) / Sn + 2⟩
/-- Reciprocal; meaningful when `a.r < a.m.natAbs` (the interval avoids `0`). -/
def inv (a : DI) : DI :=
  ⟨Sc * Sc / a.m, Sn * Sn * a.r / ((a.m.natAbs - a.r) * a.m.natAbs) + 2⟩
/-- A rational, rounded down at the scale, with radius one. -/
def ofQ (q : ℚ) : DI := ⟨q.num * Sc / q.den, 1⟩
/-- An upper bound for `|x| * 2^128` on the interval. -/
def mag (a : DI) : ℕ := a.m.natAbs + a.r
/-- The interval lies in the positive reals. -/
def pos (a : DI) : Bool := decide ((a.r : ℤ) < a.m)
/-- The interval avoids zero. -/
def nz (a : DI) : Bool := decide (a.r < a.m.natAbs)

variable {x y : ℝ} {a b : DI}

private lemma Sn_pos' : 0 < Sn := by rw [Sn_eq]; positivity
private lemma S_pos : (0:ℝ) < (Sn:ℝ) := by exact_mod_cast Sn_pos'
private lemma Sc_pos : (0:ℤ) < Sc := by rw [Sc_eq]; exact_mod_cast Sn_pos'
private lemma Sc_cast : ((Sc:ℤ):ℝ) = (Sn:ℝ) := by rw [Sc_eq]; exact Int.cast_natCast _
private lemma natAbs_cast (n : ℤ) : ((n.natAbs : ℕ) : ℝ) = |(n:ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

theorem mem_zero : mem 0 zero := by simp [mem, zero]
theorem mem_one : mem 1 one := by simp [mem, one, Sc_cast]
theorem mem_add (hx : mem x a) (hy : mem y b) : mem (x + y) (add a b) := by
  simp only [mem, add] at *
  push_cast
  rw [abs_le] at *
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
theorem mem_neg (hx : mem x a) : mem (-x) (neg a) := by
  simp only [mem, neg] at *
  push_cast
  rw [abs_le] at *
  constructor <;> linarith [hx.1, hx.2]
theorem mem_sub (hx : mem x a) (hy : mem y b) : mem (x - y) (sub a b) := by
  simp only [mem, sub] at *
  push_cast
  rw [abs_le] at *
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
theorem mem_mul (hx : mem x a) (hy : mem y b) : mem (x * y) (mul a b) := by
  obtain ⟨am, ar⟩ := a
  obtain ⟨bm, br⟩ := b
  simp only [mem, mul] at *
  have hS : (0:ℝ) < Sn := S_pos
  have hScpos : (0:ℤ) < Sc := Sc_pos
  have hq := Int.mul_ediv_add_emod (am * bm) Sc
  have hr0 := Int.emod_nonneg (am * bm) hScpos.ne'
  have hr1 := Int.emod_lt_of_pos (am * bm) hScpos
  generalize am * bm / Sc = q at hq ⊢
  generalize am * bm % Sc = rm at hq hr0 hr1
  have hk := Nat.div_add_mod (am.natAbs * br + bm.natAbs * ar + ar * br) Sn
  have hk1 := Nat.mod_lt (am.natAbs * br + bm.natAbs * ar + ar * br) Sn_pos'
  generalize (am.natAbs * br + bm.natAbs * ar + ar * br) / Sn = k at hk ⊢
  generalize (am.natAbs * br + bm.natAbs * ar + ar * br) % Sn = rn at hk hk1
  have hqR : (Sn:ℝ) * q + rm = (am:ℝ) * bm := by
    rw [← Sc_cast]; exact_mod_cast hq
  have hr0R : (0:ℝ) ≤ rm := by exact_mod_cast hr0
  have hr1R : (rm:ℝ) < Sn := by rw [← Sc_cast]; exact_mod_cast hr1
  have hkR : (Sn:ℝ) * k + rn = |(am:ℝ)| * br + |(bm:ℝ)| * ar + ar * br := by
    have := congrArg (fun z : ℕ => (z:ℝ)) hk
    simp only [Nat.cast_add, Nat.cast_mul, natAbs_cast] at this
    exact this
  have hk1R : (rn:ℝ) < Sn := by exact_mod_cast hk1
  push_cast
  generalize hu : x * (Sn:ℝ) - am = u at hx
  generalize hv : y * (Sn:ℝ) - bm = v at hy
  have key : (x * y * Sn - q) * Sn = rm + ((am:ℝ) * v + (bm:ℝ) * u + u * v) := by
    subst hu hv
    linear_combination (-1:ℝ) * hqR
  have hb1 : |(am:ℝ) * v| ≤ |(am:ℝ)| * br := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  have hb2 : |(bm:ℝ) * u| ≤ |(bm:ℝ)| * ar := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have hb3 : |u * v| ≤ (ar:ℝ) * br := by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) (Nat.cast_nonneg _)
  have t1 := abs_add_le (rm:ℝ) ((am:ℝ) * v + (bm:ℝ) * u + u * v)
  have t2 := abs_add_le ((am:ℝ) * v + (bm:ℝ) * u) (u * v)
  have t3 := abs_add_le ((am:ℝ) * v) ((bm:ℝ) * u)
  have hsum := abs_mul (x * y * Sn - q) (Sn:ℝ)
  rw [key, abs_of_pos hS] at hsum
  rw [abs_of_nonneg hr0R] at t1
  have hfin : |x * y * (Sn:ℝ) - q| * Sn ≤ (k + 2) * Sn := by linarith
  exact le_of_mul_le_mul_right hfin hS
theorem mem_inv (h : nz a = true) (hx : mem x a) : mem x⁻¹ (inv a) := by
  obtain ⟨m, r⟩ := a
  have hlt : r < m.natAbs := of_decide_eq_true h
  simp only [mem, inv] at hx ⊢
  have hS : (0:ℝ) < Sn := S_pos
  have hSne : (Sn:ℝ) ≠ 0 := hS.ne'
  have hm0 : m ≠ 0 := by rintro rfl; simp at hlt
  have hq := Int.mul_ediv_add_emod (Sc * Sc) m
  have hr0 := Int.emod_nonneg (Sc * Sc) hm0
  have hr1 := Int.emod_lt_abs (Sc * Sc) hm0
  generalize Sc * Sc / m = q at hq ⊢
  generalize Sc * Sc % m = rm at hq hr0 hr1
  have hD : 0 < (m.natAbs - r) * m.natAbs := Nat.mul_pos (Nat.sub_pos_of_lt hlt) (by omega)
  have hk := Nat.div_add_mod (Sn * Sn * r) ((m.natAbs - r) * m.natAbs)
  have hk1 := Nat.mod_lt (Sn * Sn * r) hD
  generalize Sn * Sn * r / ((m.natAbs - r) * m.natAbs) = k at hk ⊢
  generalize Sn * Sn * r % ((m.natAbs - r) * m.natAbs) = rn at hk hk1
  have hMr : (r:ℝ) < |(m:ℝ)| := by
    have := (Nat.cast_lt (α := ℝ)).mpr hlt
    rwa [natAbs_cast] at this
  have hqR : (Sn:ℝ) * Sn = (m:ℝ) * q + rm := by
    rw [← Sc_cast]; exact_mod_cast hq.symm
  have hr0R : (0:ℝ) ≤ rm := by exact_mod_cast hr0
  have hr1R : (rm:ℝ) < |(m:ℝ)| := by
    have : (rm:ℝ) < ((|m| : ℤ) : ℝ) := by exact_mod_cast hr1
    rwa [Int.cast_abs] at this
  have hkR : (|(m:ℝ)| - r) * |(m:ℝ)| * k + rn = (Sn:ℝ) * Sn * r := by
    have := congrArg (fun z : ℕ => (z:ℝ)) hk
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hlt.le, natAbs_cast] at this
    exact this
  have hk1R : (rn:ℝ) < (|(m:ℝ)| - r) * |(m:ℝ)| := by
    have := (Nat.cast_lt (α := ℝ)).mpr hk1
    rwa [Nat.cast_mul, Nat.cast_sub hlt.le, natAbs_cast] at this
  push_cast
  have hMpos : 0 < |(m:ℝ)| - r := by linarith
  have hm0R : (m:ℝ) ≠ 0 := by exact_mod_cast hm0
  have hMpos' : 0 < |(m:ℝ)| := abs_pos.mpr hm0R
  have hw : |(m:ℝ)| - r ≤ |x * Sn| := by
    have := abs_sub_abs_le_abs_sub (m:ℝ) (x * Sn)
    rw [abs_sub_comm] at this
    linarith
  have hwpos : 0 < |x * (Sn:ℝ)| := by linarith
  have hw0 : x * (Sn:ℝ) ≠ 0 := abs_pos.mp hwpos
  have hx0 : x ≠ 0 := by rintro rfl; simp at hw0
  have hrm : (rm:ℝ) = Sn * Sn - m * q := by linarith
  have hsplit : x⁻¹ * Sn - q
      = (Sn:ℝ) * Sn * ((m:ℝ) - x * Sn) / (x * Sn * m) + rm / m := by
    rw [hrm]; field_simp; ring
  have hT1 : |(Sn:ℝ) * Sn * ((m:ℝ) - x * Sn) / (x * Sn * m)|
      ≤ Sn * Sn * r / ((|(m:ℝ)| - r) * |(m:ℝ)|) := by
    have e1 : |(Sn:ℝ) * Sn * ((m:ℝ) - x * Sn)| = Sn * Sn * |x * Sn - m| := by
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < Sn * Sn), abs_sub_comm]
    have e2 : |x * (Sn:ℝ) * m| = |x * Sn| * |(m:ℝ)| := abs_mul _ _
    rw [abs_div, e1, e2]
    apply div_le_div₀ (by positivity) _ (mul_pos hMpos hMpos')
      (mul_le_mul_of_nonneg_right hw (abs_nonneg _))
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  have hT2 : |(rm:ℝ) / m| < 1 := by
    rw [abs_div, abs_of_nonneg hr0R]
    exact (div_lt_one hMpos').mpr hr1R
  have hK : (Sn:ℝ) * Sn * r / ((|(m:ℝ)| - r) * |(m:ℝ)|) < k + 1 := by
    rw [div_lt_iff₀ (mul_pos hMpos hMpos')]
    linarith
  rw [hsplit]
  have := abs_add_le ((Sn:ℝ) * Sn * ((m:ℝ) - x * Sn) / (x * Sn * m)) (rm / m)
  linarith
theorem mem_ofQ (q : ℚ) : mem (q : ℝ) (ofQ q) := by
  simp only [mem, ofQ]
  have hd : (0:ℤ) < (q.den:ℤ) := by exact_mod_cast q.pos
  have h1 := Int.mul_ediv_add_emod (q.num * Sc) (q.den:ℤ)
  have h2 := Int.emod_nonneg (q.num * Sc) hd.ne'
  have h3 := Int.emod_lt_of_pos (q.num * Sc) hd
  generalize q.num * Sc / (q.den:ℤ) = p at h1 ⊢
  generalize q.num * Sc % (q.den:ℤ) = rm at h1 h2 h3
  have h1R : (q.den:ℝ) * p + rm = q.num * Sn := by
    rw [← Sc_cast]; exact_mod_cast h1
  have hden : (0:ℝ) < q.den := by exact_mod_cast q.pos
  have h2R : (0:ℝ) ≤ rm := by exact_mod_cast h2
  have h3R : (rm:ℝ) < q.den := by exact_mod_cast h3
  have e : (q:ℝ) * Sn - p = rm / q.den := by
    rw [Rat.cast_def, eq_div_iff hden.ne']
    field_simp
    linarith
  rw [e, abs_of_nonneg (div_nonneg h2R hden.le), Nat.cast_one]
  exact (div_le_one hden).mpr h3R.le
theorem abs_le_mag (hx : mem x a) : |x| * (Sn : ℝ) ≤ a.mag := by
  simp only [mem, mag] at *
  rw [Nat.cast_add, natAbs_cast]
  have hS := S_pos
  have h1 : |x| * (Sn:ℝ) = |x * Sn| := by rw [abs_mul, abs_of_pos hS]
  have h2 := abs_add_le (a.m:ℝ) (x * Sn - a.m)
  rw [add_sub_cancel] at h2
  linarith
theorem pos_of (hx : mem x a) (h : pos a = true) : 0 < x := by
  simp only [mem] at hx
  have h' : (a.r : ℤ) < a.m := of_decide_eq_true h
  have h'' : (a.r : ℝ) < (a.m : ℝ) := by exact_mod_cast h'
  have hS := S_pos
  rw [abs_le] at hx
  have : 0 < x * Sn := by linarith [hx.1]
  nlinarith
theorem ne_zero_of (hx : mem x a) (h : nz a = true) : x ≠ 0 := by
  simp only [mem] at hx
  have h' : a.r < a.m.natAbs := of_decide_eq_true h
  have h'' := (Nat.cast_lt (α := ℝ)).mpr h'
  rw [natAbs_cast] at h''
  rintro rfl
  rw [zero_mul, zero_sub, abs_neg] at hx
  linarith
/-- Widening: a larger radius around the same midpoint. -/
theorem mem_of_le (hx : mem x a) (hm : a.m = b.m) (hr : a.r ≤ b.r) : mem x b := by
  simp only [mem] at *
  rw [← hm]
  exact hx.trans (by exact_mod_cast hr)

end DI
end Theory.Tiles
