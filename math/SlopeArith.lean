import math.DyadicInterval

/-!
# Interval and slope arithmetic over a box

A program written once over the class `Ar` runs on three types:
* `ℝ`, which is the mathematics;
* `EV n X`, a real function on `Fin n → ℝ` together with an interval enclosing its values on
  the box `X`;
* `ES n X`, the same together with interval slopes: for `x, y` in the box,
  `f x - f y = ∑ j, c j * (x j - y j)` with each `c j` in the `j`-th slope interval.

The intervals are computed by the Lean kernel (`decide +kernel`), and the proof that they
enclose the real function is carried along in the structure, so the real function of the
`EV` and `ES` results is, by definition, the program run on `ℝ`.
-/

namespace Theory.Tiles
open DI Finset

/-! ## The arithmetic class -/

class Ar (α : Type) extends Add α, Sub α, Mul α, Neg α where
  inv : α → α
  ofQ : ℚ → α

noncomputable instance : Ar ℝ where
  inv x := x⁻¹
  ofQ q := (q : ℝ)

/-! ## Values with a validity flag -/

structure IV where
  v : DI
  ok : Bool

namespace IV
def add (a b : IV) : IV := ⟨a.v.add b.v, a.ok && b.ok⟩
def sub (a b : IV) : IV := ⟨a.v.sub b.v, a.ok && b.ok⟩
def neg (a : IV) : IV := ⟨a.v.neg, a.ok⟩
def mul (a b : IV) : IV := ⟨a.v.mul b.v, a.ok && b.ok⟩
def inv (a : IV) : IV := ⟨a.v.inv, a.ok && a.v.nz⟩
def ofQ (q : ℚ) : IV := ⟨DI.ofQ q, true⟩
end IV

/-! ## Slope lists, padded with exact zeros -/

def addL : List DI → List DI → List DI
  | [], t => t
  | s, [] => s
  | a :: s, b :: t => a.add b :: addL s t

def subL : List DI → List DI → List DI
  | [], t => t.map DI.neg
  | s, [] => s
  | a :: s, b :: t => a.sub b :: subL s t

/-- `α * s + β * t` componentwise. -/
def lin (α β : DI) : List DI → List DI → List DI
  | [], t => t.map β.mul
  | s, [] => s.map α.mul
  | a :: s, b :: t => (α.mul a).add (β.mul b) :: lin α β s t

structure SO where
  v : DI
  s : List DI
  ok : Bool

namespace SO
def add (a b : SO) : SO := ⟨a.v.add b.v, addL a.s b.s, a.ok && b.ok⟩
def sub (a b : SO) : SO := ⟨a.v.sub b.v, subL a.s b.s, a.ok && b.ok⟩
def neg (a : SO) : SO := ⟨a.v.neg, a.s.map DI.neg, a.ok⟩
/-- `f x g x - f y g y = f x (g x - g y) + g y (f x - f y)`. -/
def mul (a b : SO) : SO := ⟨a.v.mul b.v, lin a.v b.v b.s a.s, a.ok && b.ok⟩
/-- `1/f x - 1/f y = -(f x - f y) / (f x f y)`. -/
def inv (a : SO) : SO :=
  let w := a.v.mul a.v
  let k := w.inv.neg
  ⟨a.v.inv, a.s.map k.mul, a.ok && a.v.nz && w.nz⟩
def ofQ (q : ℚ) : SO := ⟨DI.ofQ q, [], true⟩
end SO

/-! ## Lemmas on padded slope lists -/

theorem DI.mem_zero_iff {u : ℝ} : DI.mem u DI.zero ↔ u = 0 := by
  refine ⟨fun h => ?_, fun h => by subst h; exact DI.mem_zero⟩
  have hS : (0:ℝ) < (Sn:ℝ) := by rw [Sn_eq]; positivity
  simp only [DI.mem, DI.zero, Int.cast_zero, sub_zero, Nat.cast_zero] at h
  have h2 : u * (Sn:ℝ) = 0 := abs_nonpos_iff.mp h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact h3
  · exact absurd h3 hS.ne'

theorem mem_getD_nil {u : ℝ} {j : ℕ} (h : DI.mem u (([] : List DI).getD j DI.zero)) : u = 0 := by
  rw [List.getD_nil] at h
  exact DI.mem_zero_iff.mp h

theorem mem_getD_map {F : DI → DI} {φ : ℝ → ℝ} (hF : ∀ v d, DI.mem v d → DI.mem (φ v) (F d))
    (h0 : φ 0 = 0) :
    ∀ (l : List DI) (j : ℕ) {v : ℝ}, DI.mem v (l.getD j DI.zero) →
      DI.mem (φ v) ((l.map F).getD j DI.zero)
  | [], j, v, hv => by
      have := mem_getD_nil hv
      subst this
      rw [List.map_nil, List.getD_nil, h0]
      exact DI.mem_zero
  | a :: l, 0, v, hv => by
      rw [List.getD_cons_zero] at hv
      rw [List.map_cons, List.getD_cons_zero]
      exact hF _ _ hv
  | a :: l, j + 1, v, hv => by
      rw [List.getD_cons_succ] at hv
      rw [List.map_cons, List.getD_cons_succ]
      exact mem_getD_map hF h0 l j hv

theorem mem_getD_addL : ∀ (s t : List DI) (j : ℕ) {u v : ℝ},
    DI.mem u (s.getD j DI.zero) → DI.mem v (t.getD j DI.zero) →
      DI.mem (u + v) ((addL s t).getD j DI.zero)
  | [], t, j, u, v, hu, hv => by
      have := mem_getD_nil hu
      subst this
      rw [zero_add, show addL [] t = t from rfl]
      exact hv
  | a :: s, [], j, u, v, hu, hv => by
      have := mem_getD_nil hv
      subst this
      rw [add_zero, show addL (a :: s) [] = a :: s from rfl]
      exact hu
  | a :: s, b :: t, 0, u, v, hu, hv => by
      rw [List.getD_cons_zero] at hu hv
      rw [show addL (a :: s) (b :: t) = a.add b :: addL s t from rfl, List.getD_cons_zero]
      exact DI.mem_add hu hv
  | a :: s, b :: t, j + 1, u, v, hu, hv => by
      rw [List.getD_cons_succ] at hu hv
      rw [show addL (a :: s) (b :: t) = a.add b :: addL s t from rfl, List.getD_cons_succ]
      exact mem_getD_addL s t j hu hv

theorem mem_getD_subL : ∀ (s t : List DI) (j : ℕ) {u v : ℝ},
    DI.mem u (s.getD j DI.zero) → DI.mem v (t.getD j DI.zero) →
      DI.mem (u - v) ((subL s t).getD j DI.zero)
  | [], t, j, u, v, hu, hv => by
      have := mem_getD_nil hu
      subst this
      rw [zero_sub, show subL [] t = t.map DI.neg from rfl]
      exact mem_getD_map (φ := fun w => -w) (fun _ _ h => DI.mem_neg h) neg_zero t j hv
  | a :: s, [], j, u, v, hu, hv => by
      have := mem_getD_nil hv
      subst this
      rw [sub_zero, show subL (a :: s) [] = a :: s from rfl]
      exact hu
  | a :: s, b :: t, 0, u, v, hu, hv => by
      rw [List.getD_cons_zero] at hu hv
      rw [show subL (a :: s) (b :: t) = a.sub b :: subL s t from rfl, List.getD_cons_zero]
      exact DI.mem_sub hu hv
  | a :: s, b :: t, j + 1, u, v, hu, hv => by
      rw [List.getD_cons_succ] at hu hv
      rw [show subL (a :: s) (b :: t) = a.sub b :: subL s t from rfl, List.getD_cons_succ]
      exact mem_getD_subL s t j hu hv

theorem mem_getD_lin {α β : DI} {α' β' : ℝ} (hα : DI.mem α' α) (hβ : DI.mem β' β) :
    ∀ (s t : List DI) (j : ℕ) {u v : ℝ},
    DI.mem u (s.getD j DI.zero) → DI.mem v (t.getD j DI.zero) →
      DI.mem (α' * u + β' * v) ((lin α β s t).getD j DI.zero)
  | [], t, j, u, v, hu, hv => by
      have := mem_getD_nil hu
      subst this
      rw [mul_zero, zero_add, show lin α β [] t = t.map β.mul from rfl]
      exact mem_getD_map (φ := fun w => β' * w) (fun _ _ h => DI.mem_mul hβ h) (mul_zero _) t j hv
  | a :: s, [], j, u, v, hu, hv => by
      have := mem_getD_nil hv
      subst this
      rw [mul_zero, add_zero, show lin α β (a :: s) [] = (a :: s).map α.mul from rfl]
      exact mem_getD_map (φ := fun w => α' * w) (fun _ _ h => DI.mem_mul hα h) (mul_zero _)
        (a :: s) j hu
  | a :: s, b :: t, 0, u, v, hu, hv => by
      rw [List.getD_cons_zero] at hu hv
      rw [show lin α β (a :: s) (b :: t) = (α.mul a).add (β.mul b) :: lin α β s t from rfl,
        List.getD_cons_zero]
      exact DI.mem_add (DI.mem_mul hα hu) (DI.mem_mul hβ hv)
  | a :: s, b :: t, j + 1, u, v, hu, hv => by
      rw [List.getD_cons_succ] at hu hv
      rw [show lin α β (a :: s) (b :: t) = (α.mul a).add (β.mul b) :: lin α β s t from rfl,
        List.getD_cons_succ]
      exact mem_getD_lin hα hβ s t j hu hv

theorem getD_unit : ∀ (i j : ℕ),
    (List.replicate i DI.zero ++ [DI.one]).getD j DI.zero = if j = i then DI.one else DI.zero
  | 0, 0 => by simp
  | 0, j + 1 => by simp
  | i + 1, 0 => by simp [List.replicate_succ]
  | i + 1, j + 1 => by
      rw [List.replicate_succ, List.cons_append, List.getD_cons_succ, getD_unit i j]
      simp

/-! ## Boxes and enclosures -/

variable {n : ℕ}

/-- The box of points whose `j`-th coordinate lies in the `j`-th interval of `X`. -/
def Box (n : ℕ) (X : List DI) : Set (Fin n → ℝ) := {x | ∀ j : Fin n, mem (x j) (X.getD j zero)}

def EncV (n : ℕ) (X : List DI) (f : (Fin n → ℝ) → ℝ) (a : IV) : Prop :=
  a.ok = true → ∀ x ∈ Box n X, mem (f x) a.v

def EncS (n : ℕ) (X : List DI) (f : (Fin n → ℝ) → ℝ) (a : SO) : Prop :=
  a.ok = true → (∀ x ∈ Box n X, mem (f x) a.v) ∧
    ∀ x ∈ Box n X, ∀ y ∈ Box n X, ∃ c : Fin n → ℝ, (∀ j, mem (c j) (a.s.getD j zero)) ∧
      f x - f y = ∑ j, c j * (x j - y j)

section Sound
variable {X : List DI} {f g : (Fin n → ℝ) → ℝ} {a b : IV} {s t : SO}

theorem EncV.add (hf : EncV n X f a) (hg : EncV n X g b) :
    EncV n X (fun x => f x + g x) (a.add b) := by
  intro h x hx
  simp only [IV.add, Bool.and_eq_true] at h
  exact DI.mem_add (hf h.1 x hx) (hg h.2 x hx)
theorem EncV.sub (hf : EncV n X f a) (hg : EncV n X g b) :
    EncV n X (fun x => f x - g x) (a.sub b) := by
  intro h x hx
  simp only [IV.sub, Bool.and_eq_true] at h
  exact DI.mem_sub (hf h.1 x hx) (hg h.2 x hx)
theorem EncV.neg (hf : EncV n X f a) : EncV n X (fun x => -f x) a.neg := by
  intro h x hx
  exact DI.mem_neg (hf h x hx)
theorem EncV.mul (hf : EncV n X f a) (hg : EncV n X g b) :
    EncV n X (fun x => f x * g x) (a.mul b) := by
  intro h x hx
  simp only [IV.mul, Bool.and_eq_true] at h
  exact DI.mem_mul (hf h.1 x hx) (hg h.2 x hx)
theorem EncV.inv (hf : EncV n X f a) : EncV n X (fun x => (f x)⁻¹) a.inv := by
  intro h x hx
  simp only [IV.inv, Bool.and_eq_true] at h
  exact DI.mem_inv h.2 (hf h.1 x hx)
theorem EncV.ofQ (q : ℚ) : EncV n X (fun _ => (q : ℝ)) (IV.ofQ q) := by
  intro _ _ _
  exact DI.mem_ofQ q
theorem EncV.var (i : Fin n) : EncV n X (fun x => x i) ⟨X.getD i zero, true⟩ := by
  intro _ x hx
  exact hx i

theorem EncS.add (hf : EncS n X f s) (hg : EncS n X g t) :
    EncS n X (fun x => f x + g x) (s.add t) := by
  intro h
  simp only [SO.add, Bool.and_eq_true] at h
  obtain ⟨hf1, hf2⟩ := hf h.1
  obtain ⟨hg1, hg2⟩ := hg h.2
  refine ⟨fun x hx => DI.mem_add (hf1 x hx) (hg1 x hx), fun x hx y hy => ?_⟩
  obtain ⟨c, hc, hce⟩ := hf2 x hx y hy
  obtain ⟨d, hd, hde⟩ := hg2 x hx y hy
  refine ⟨fun j => c j + d j, fun j => mem_getD_addL s.s t.s j (hc j) (hd j), ?_⟩
  have e : ∑ j, (c j + d j) * (x j - y j)
      = ∑ j, c j * (x j - y j) + ∑ j, d j * (x j - y j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  show f x + g x - (f y + g y) = ∑ j, (c j + d j) * (x j - y j)
  rw [e, ← hce, ← hde]
  ring
theorem EncS.sub (hf : EncS n X f s) (hg : EncS n X g t) :
    EncS n X (fun x => f x - g x) (s.sub t) := by
  intro h
  simp only [SO.sub, Bool.and_eq_true] at h
  obtain ⟨hf1, hf2⟩ := hf h.1
  obtain ⟨hg1, hg2⟩ := hg h.2
  refine ⟨fun x hx => DI.mem_sub (hf1 x hx) (hg1 x hx), fun x hx y hy => ?_⟩
  obtain ⟨c, hc, hce⟩ := hf2 x hx y hy
  obtain ⟨d, hd, hde⟩ := hg2 x hx y hy
  refine ⟨fun j => c j - d j, fun j => mem_getD_subL s.s t.s j (hc j) (hd j), ?_⟩
  have e : ∑ j, (c j - d j) * (x j - y j)
      = ∑ j, c j * (x j - y j) - ∑ j, d j * (x j - y j) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  show f x - g x - (f y - g y) = ∑ j, (c j - d j) * (x j - y j)
  rw [e, ← hce, ← hde]
  ring
theorem EncS.neg (hf : EncS n X f s) : EncS n X (fun x => -f x) s.neg := by
  intro h
  obtain ⟨hf1, hf2⟩ := hf h
  refine ⟨fun x hx => DI.mem_neg (hf1 x hx), fun x hx y hy => ?_⟩
  obtain ⟨c, hc, hce⟩ := hf2 x hx y hy
  refine ⟨fun j => -c j, fun j => mem_getD_map (φ := fun w => -w) (F := DI.neg)
    (fun _ _ h => DI.mem_neg h) neg_zero s.s j (hc j), ?_⟩
  have e : ∑ j, -c j * (x j - y j) = -∑ j, c j * (x j - y j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  show -f x - -f y = ∑ j, -c j * (x j - y j)
  rw [e, ← hce]
  ring
theorem EncS.mul (hf : EncS n X f s) (hg : EncS n X g t) :
    EncS n X (fun x => f x * g x) (s.mul t) := by
  intro h
  simp only [SO.mul, Bool.and_eq_true] at h
  obtain ⟨hf1, hf2⟩ := hf h.1
  obtain ⟨hg1, hg2⟩ := hg h.2
  refine ⟨fun x hx => DI.mem_mul (hf1 x hx) (hg1 x hx), fun x hx y hy => ?_⟩
  obtain ⟨c, hc, hce⟩ := hf2 x hx y hy
  obtain ⟨d, hd, hde⟩ := hg2 x hx y hy
  refine ⟨fun j => f x * d j + g y * c j,
    fun j => mem_getD_lin (hf1 x hx) (hg1 y hy) t.s s.s j (hd j) (hc j), ?_⟩
  have e : ∑ j, (f x * d j + g y * c j) * (x j - y j)
      = f x * ∑ j, d j * (x j - y j) + g y * ∑ j, c j * (x j - y j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  show f x * g x - f y * g y = ∑ j, (f x * d j + g y * c j) * (x j - y j)
  rw [e, ← hce, ← hde]
  ring
theorem EncS.inv (hf : EncS n X f s) : EncS n X (fun x => (f x)⁻¹) s.inv := by
  intro h
  simp only [SO.inv, Bool.and_eq_true] at h
  obtain ⟨⟨h1, hnz⟩, hw⟩ := h
  obtain ⟨hf1, hf2⟩ := hf h1
  refine ⟨fun x hx => DI.mem_inv hnz (hf1 x hx), fun x hx y hy => ?_⟩
  obtain ⟨c, hc, hce⟩ := hf2 x hx y hy
  have hx0 : f x ≠ 0 := DI.ne_zero_of (hf1 x hx) hnz
  have hy0 : f y ≠ 0 := DI.ne_zero_of (hf1 y hy) hnz
  have hk : DI.mem (-(f x * f y)⁻¹) (s.v.mul s.v).inv.neg :=
    DI.mem_neg (DI.mem_inv hw (DI.mem_mul (hf1 x hx) (hf1 y hy)))
  refine ⟨fun j => -(f x * f y)⁻¹ * c j, fun j =>
    mem_getD_map (φ := fun w => -(f x * f y)⁻¹ * w) (F := (s.v.mul s.v).inv.neg.mul)
      (fun _ _ hv => DI.mem_mul hk hv) (mul_zero _) s.s j (hc j), ?_⟩
  have e : ∑ j, -(f x * f y)⁻¹ * c j * (x j - y j)
      = -(f x * f y)⁻¹ * ∑ j, c j * (x j - y j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  show (f x)⁻¹ - (f y)⁻¹ = ∑ j, -(f x * f y)⁻¹ * c j * (x j - y j)
  rw [e, ← hce]
  field_simp
  ring
theorem EncS.ofQ (q : ℚ) : EncS n X (fun _ => (q : ℝ)) (SO.ofQ q) := by
  intro _
  refine ⟨fun _ _ => DI.mem_ofQ q, fun x _ y _ => ⟨fun _ => 0, fun j => ?_, ?_⟩⟩
  · show DI.mem 0 (([] : List DI).getD j zero)
    rw [List.getD_nil]
    exact DI.mem_zero
  · simp
/-- The `i`-th coordinate: its slope list is the `i`-th unit vector. -/
theorem EncS.var (i : Fin n) :
    EncS n X (fun x => x i) ⟨X.getD i zero, List.replicate i zero ++ [one], true⟩ := by
  intro _
  refine ⟨fun x hx => hx i, fun x _ y _ => ⟨fun j => if j = i then 1 else 0, fun j => ?_, ?_⟩⟩
  · show DI.mem (if j = i then (1:ℝ) else 0) ((List.replicate i zero ++ [one]).getD j zero)
    rw [getD_unit]
    by_cases hj : j = i
    · subst hj
      simp only [if_true]
      exact DI.mem_one
    · have hj' : (j:ℕ) ≠ i := fun h => hj (Fin.ext h)
      simp only [hj, hj', if_false]
      exact DI.mem_zero
  · show x i - y i = ∑ j, (if j = i then (1:ℝ) else 0) * (x j - y j)
    simp

end Sound

/-! ## Proof-carrying values -/

structure EV (n : ℕ) (X : List DI) where
  f : (Fin n → ℝ) → ℝ
  a : IV
  h : EncV n X f a

structure ES (n : ℕ) (X : List DI) where
  f : (Fin n → ℝ) → ℝ
  a : SO
  h : EncS n X f a

variable {X : List DI}

noncomputable instance : Ar (EV n X) where
  add p q := ⟨fun x => p.f x + q.f x, p.a.add q.a, p.h.add q.h⟩
  sub p q := ⟨fun x => p.f x - q.f x, p.a.sub q.a, p.h.sub q.h⟩
  mul p q := ⟨fun x => p.f x * q.f x, p.a.mul q.a, p.h.mul q.h⟩
  neg p := ⟨fun x => -p.f x, p.a.neg, p.h.neg⟩
  inv p := ⟨fun x => (p.f x)⁻¹, p.a.inv, p.h.inv⟩
  ofQ q := ⟨fun _ => (q : ℝ), IV.ofQ q, EncV.ofQ q⟩

noncomputable instance : Ar (ES n X) where
  add p q := ⟨fun x => p.f x + q.f x, p.a.add q.a, p.h.add q.h⟩
  sub p q := ⟨fun x => p.f x - q.f x, p.a.sub q.a, p.h.sub q.h⟩
  mul p q := ⟨fun x => p.f x * q.f x, p.a.mul q.a, p.h.mul q.h⟩
  neg p := ⟨fun x => -p.f x, p.a.neg, p.h.neg⟩
  inv p := ⟨fun x => (p.f x)⁻¹, p.a.inv, p.h.inv⟩
  ofQ q := ⟨fun _ => (q : ℝ), SO.ofQ q, EncS.ofQ q⟩

noncomputable def EV.var (n : ℕ) (X : List DI) (i : Fin n) : EV n X := ⟨fun x => x i, _, EncV.var i⟩
noncomputable def ES.var (n : ℕ) (X : List DI) (i : Fin n) : ES n X := ⟨fun x => x i, _, EncS.var i⟩

end Theory.Tiles
