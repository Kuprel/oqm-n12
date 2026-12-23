import math.TilesSystem

/-!
# The separable decomposition at the threshold

At a zero of the system, the noisy Tiles state equals the sum of the twelve real product
projectors `v_k v_kᵀ`, entry by entry. The eleven decomposition equations give eleven orbit
representatives; the rest follows from the symmetries of both sides (the cyclic map `g`,
transposition, and partial transposition).
-/

namespace Theory.Tiles

/-! ## Factor coordinates

The basis index `i : Fin 9` is the pair `(hi i, lo i) = (i / 3, i % 3)`, and `rv` is the flip
`m ↦ 2 - m` of a factor index, so that `rev3 a m = a (rv m)`. -/

def hi (i : Fin 9) : Fin 3 := ⟨i.val / 3, by omega⟩
def lo (i : Fin 9) : Fin 3 := ⟨i.val % 3, by omega⟩
def rv (m : Fin 3) : Fin 3 := ⟨2 - m.val, by omega⟩

theorem rev3_apply (a : Fin 3 → ℝ) (m : Fin 3) : rev3 a m = a (rv m) := by
  fin_cases m <;> rfl

theorem rv_rv (m : Fin 3) : rv (rv m) = m := by
  fin_cases m <;> rfl

/-- `dsum` in factor coordinates: `∑_k v_k[(a1, a2)] v_k[(b1, b2)]`, the twelve terms in the
order of `fac`. -/
noncomputable def DD (x : Fin 29 → ℝ) (a1 a2 b1 b2 : Fin 3) : ℝ :=
  let t := fun a b : Fin 3 → ℝ => a a1 * b a2 * (a b1 * b b2)
  t (arep x 0) (brep x 0) + t (rev3 (brep x 0)) (arep x 0) +
    t (rev3 (arep x 0)) (rev3 (brep x 0)) + t (brep x 0) (rev3 (arep x 0)) +
    t (arep x 1) (brep x 1) + t (rev3 (brep x 1)) (arep x 1) +
    t (rev3 (arep x 1)) (rev3 (brep x 1)) + t (brep x 1) (rev3 (arep x 1)) +
    t (arep x 2) (brep x 2) + t (rev3 (brep x 2)) (arep x 2) +
    t (rev3 (arep x 2)) (rev3 (brep x 2)) + t (brep x 2) (rev3 (arep x 2))

theorem dsum_eq (x : Fin 29 → ℝ) (i j : Fin 9) :
    dsum x i j = DD x (hi i) (lo i) (hi j) (lo j) := rfl

/-- Transposition. -/
theorem DD_swap (x : Fin 29 → ℝ) (a1 a2 b1 b2 : Fin 3) :
    DD x b1 b2 a1 a2 = DD x a1 a2 b1 b2 := by
  simp only [DD]; ring

/-- Partial transposition: each term `a_{a1} b_{a2} a_{b1} b_{b2}` is unchanged by `a2 ↔ b2`. -/
theorem DD_pt (x : Fin 29 → ℝ) (a1 a2 b1 b2 : Fin 3) :
    DD x a1 b2 b1 a2 = DD x a1 a2 b1 b2 := by
  simp only [DD]; ring

/-- The map `g (a ⊗ b) = (R b) ⊗ a` permutes the four terms of each representative. -/
theorem DD_g (x : Fin 29 → ℝ) (a1 a2 b1 b2 : Fin 3) :
    DD x (rv a2) a1 (rv b2) b1 = DD x a1 a2 b1 b2 := by
  simp only [DD, rev3_apply, rv_rv]; ring

/-! ## The three symmetries on index pairs -/

/-- Transposition, partial transposition, and `g` on both indices. -/
inductive Gen
  | S
  | P
  | G

/-- `g` on basis indices: `3 i + j ↦ 3 (2 - j) + i`. -/
def gi (i : Fin 9) : Fin 9 := ⟨3 * (2 - i.val % 3) + i.val / 3, by omega⟩
/-- Partial transposition, first index: `(i / 3, j % 3)`. -/
def pa (i j : Fin 9) : Fin 9 := ⟨3 * (i.val / 3) + j.val % 3, by omega⟩

def act : Gen → Fin 9 × Fin 9 → Fin 9 × Fin 9
  | .S, p => (p.2, p.1)
  | .P, p => (pa p.1 p.2, pa p.2 p.1)
  | .G, p => (gi p.1, gi p.2)

/-- Apply a word of generators, first letter first. -/
def applyW : List Gen → Fin 9 × Fin 9 → Fin 9 × Fin 9
  | [], p => p
  | s :: w, p => applyW w (act s p)

theorem hi_pa : ∀ i j : Fin 9, hi (pa i j) = hi i := by decide
theorem lo_pa : ∀ i j : Fin 9, lo (pa i j) = lo j := by decide
theorem hi_gi : ∀ i : Fin 9, hi (gi i) = rv (lo i) := by decide
theorem lo_gi : ∀ i : Fin 9, lo (gi i) = hi i := by decide

theorem rt72_act (s : Gen) : ∀ i j : Fin 9, rt72 (act s (i, j)).1 (act s (i, j)).2 = rt72 i j := by
  cases s <;> decide

theorem diag_act (s : Gen) : ∀ i j : Fin 9, (act s (i, j)).1 = (act s (i, j)).2 ↔ i = j := by
  cases s <;> decide

theorem dsum_act (x : Fin 29 → ℝ) (s : Gen) (i j : Fin 9) :
    dsum x (act s (i, j)).1 (act s (i, j)).2 = dsum x i j := by
  cases s
  · show dsum x j i = dsum x i j
    rw [dsum_eq, dsum_eq]; exact DD_swap x _ _ _ _
  · show dsum x (pa i j) (pa j i) = dsum x i j
    rw [dsum_eq, dsum_eq, hi_pa, lo_pa, hi_pa, lo_pa]; exact DD_pt x _ _ _ _
  · show dsum x (gi i) (gi j) = dsum x i j
    rw [dsum_eq, dsum_eq, hi_gi, lo_gi, hi_gi, lo_gi]; exact DD_g x _ _ _ _

theorem rhoE_act (e : ℝ) (s : Gen) (i j : Fin 9) :
    rhoE e (act s (i, j)).1 (act s (i, j)).2 = rhoE e i j := by
  simp only [rhoE, rt72_act, diag_act]

/-- The residual of the decomposition equation at an index pair. -/
noncomputable def Res (x : Fin 29 → ℝ) (p : Fin 9 × Fin 9) : ℝ :=
  rhoE (x 0) p.1 p.2 - dsum x p.1 p.2

theorem res_act (x : Fin 29 → ℝ) (s : Gen) (p : Fin 9 × Fin 9) : Res x (act s p) = Res x p := by
  obtain ⟨i, j⟩ := p
  simp only [Res, rhoE_act, dsum_act]

theorem res_applyW (x : Fin 29 → ℝ) (w : List Gen) : ∀ p, Res x (applyW w p) = Res x p := by
  induction w with
  | nil => intro p; rfl
  | cons s w ih => intro p; exact (ih (act s p)).trans (res_act x s p)

/-! ## Every pair reaches one of the eleven representatives -/

/-- For the pair `(i, j)`, entry `9 i + j`: a word taking it into `orbs`. -/
def wList : List (List Gen) := [
    [], [], [], [], [], [], [.S, .G, .G, .G], [.G, .P, .G, .G], [],
    [.S], [], [.S, .G], [.P], [], [.P, .G], [.S, .G, .G, .G], [], [.P, .G],
    [.S], [.G], [.G], [.P], [.G], [.G], [.P], [.G], [.G],
    [.S], [.S, .P], [.S, .P], [.G, .G, .G], [.G, .G, .G], [.S, .G], [.S, .G, .G, .G], [.G, .P, .G, .G], [.S, .G, .G],
    [.S], [.S], [.S, .G], [.S, .G, .G, .G], [], [.S, .G], [.S, .G, .G, .G], [.S, .G, .G], [.S, .G, .G],
    [.S], [.G, .P], [.S, .G], [.G], [.G], [.G], [.G, .P, .G], [.G, .P, .G], [.S, .G, .G],
    [.G, .G, .G], [.G, .G, .G], [.S, .P], [.G, .G, .G], [.G, .G, .G], [.P, .G, .G], [.G, .G, .G], [.G, .G, .G], [.S, .G, .G],
    [.P, .G, .G, .G], [.S], [.S, .G], [.P, .G, .G, .G], [.G, .G], [.P, .G, .G], [.S, .G, .G, .G], [.G, .G], [.S, .G, .G],
    [.S], [.G, .P], [.S, .G], [.G, .G], [.G, .G], [.G, .G], [.G, .G], [.G, .G], [.G, .G]]

def wTab (i j : Fin 9) : List Gen := wList.getD (9 * i.val + j.val) []

theorem wTab_mem : ∀ i j : Fin 9, applyW (wTab i j) (i, j) ∈ orbs := by decide

/-- The first eleven equations of the system say `Res = 0` on `orbs`. -/
theorem res_orbs (x : Fin 29 → ℝ) (hsys : ∀ i : Fin 29, (sys x).getD i 0 = 0)
    (p : Fin 9 × Fin 9) (hp : p ∈ orbs) : Res x p = 0 := by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hp
  have hn' : n < 11 := hn
  have h := hsys ⟨n, by omega⟩
  simp only [sys] at h
  rw [List.getD_append _ _ _ _ (by simpa using hn), List.getD_eq_getElem _ _ (by simpa using hn),
    List.getElem_map] at h
  simpa only [Res, ar_sub_real] using h

theorem tiles_decomp (x : Fin 29 → ℝ) (hsys : ∀ i : Fin 29, (sys x).getD i 0 = 0) (i j : Fin 9) :
    rhoE (x 0) i j = dsum x i j := by
  have h := res_orbs x hsys _ (wTab_mem i j)
  rw [res_applyW] at h
  exact sub_eq_zero.mp h

end Theory.Tiles
