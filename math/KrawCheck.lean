import math.SlopeArith
import math.SlopeFixedPoint

/-!
# A kernel-checkable existence test

`krawCheck` takes slope enclosures of `F` on a box, value enclosures of `F` at the centre and
an integer matrix `Y` (an approximate inverse of the Jacobian, at scale `2^128`), and checks the
hypotheses of `exists_zero_of_slopes` in interval arithmetic.
-/

namespace Theory.Tiles
open DI

/-- `∑ k, a k * b k` in interval arithmetic. -/
def dotDI : List DI → List DI → DI
  | a :: s, b :: t => (a.mul b).add (dotDI s t)
  | _, _ => zero

/-- Bound for `∑ j, |(1 - Y S) i j|` (scaled by `2^128`), for row `Yi` of `Y`, with `cols` the
columns of the slope matrix; `j` counts the columns. -/
def rowBound (Yi : List DI) (i : ℕ) : ℕ → List (List DI) → ℕ
  | _, [] => 0
  | j, col :: cols => ((if i = j then one else zero).sub (dotDI Yi col)).mag + rowBound Yi i (j + 1) cols

/-- All rows of `Y` pass, starting from row index `i`. -/
def rowsOK (cols : List (List DI)) (fv : List DI) (n qN ηN : ℕ) : ℕ → List (List DI) → Bool
  | _, [] => true
  | i, Yi :: Ys => (Yi.length == n && decide (rowBound Yi i 0 cols ≤ qN) &&
      decide ((dotDI Yi fv).mag ≤ ηN)) && rowsOK cols fv n qN ηN (i + 1) Ys

def krawCheck (n : ℕ) (Y : List (List DI)) (S : List SO) (fc : List IV) (rN qN ηN : ℕ) : Bool :=
  let cols := (List.range n).map fun j => S.map fun r => r.s.getD j zero
  S.all (·.ok) && fc.all (·.ok) && S.length == n && fc.length == n && Y.length == n &&
    rowsOK cols (fc.map (·.v)) n qN ηN 0 Y && decide (qN < Sn) && decide (ηN * Sn + qN * rN ≤ rN * Sn)

/-- The box with centres `cm` (scaled) and common radius `rN` (scaled). -/
def boxOf (cm : List ℤ) (rN : ℕ) : List DI := cm.map fun m => ⟨m, rN⟩
/-! ## Soundness of the check -/

private lemma Sn_posR : (0:ℝ) < (Sn:ℝ) := by
  have : 0 < Sn := by rw [Sn_eq]; positivity
  exact_mod_cast this

/-- An interval `⟨m, R⟩` is the closed ball of radius `R / Sn` around `m / Sn`. -/
lemma mem_mk_iff (x : ℝ) (m : ℤ) (R : ℕ) :
    mem x ⟨m, R⟩ ↔ |x - (m:ℝ) / Sn| ≤ (R:ℝ) / Sn := by
  have hS := Sn_posR
  have e : x * (Sn:ℝ) - m = (x - (m:ℝ) / Sn) * Sn := by
    rw [sub_mul, div_mul_cancel₀ (m:ℝ) hS.ne']
  show |x * (Sn:ℝ) - m| ≤ R ↔ _
  rw [e, abs_mul, abs_of_pos hS, le_div_iff₀ hS]

/-- `Box n (boxOf cm R)` is the sup-norm ball of radius `R / Sn` around `cm / Sn`. -/
lemma mem_box_boxOf_iff {n : ℕ} (cm : List ℤ) (R : ℕ) (hcm : cm.length = n)
    (x : Fin n → ℝ) :
    x ∈ Box n (boxOf cm R) ↔ ∀ i : Fin n, |x i - ((cm.getD i 0 : ℤ) : ℝ) / Sn| ≤ (R:ℝ) / Sn := by
  have hget : ∀ i : Fin n, (boxOf cm R).getD i zero = ⟨cm.getD i 0, R⟩ := by
    intro i
    have hi : (i:ℕ) < cm.length := by rw [hcm]; exact i.isLt
    have hi' : (i:ℕ) < (boxOf cm R).length := by simpa [boxOf] using hi
    rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hi]
    simp [boxOf]
  simp only [Box, Set.mem_ofPred_eq, hget, mem_mk_iff]

lemma dotDI_cons (a b : DI) (s t : List DI) :
    dotDI (a :: s) (b :: t) = (a.mul b).add (dotDI s t) := rfl

lemma dotDI_nil_left (t : List DI) : dotDI [] t = zero := by cases t <;> rfl

lemma dotDI_nil_right (s : List DI) : dotDI s [] = zero := by cases s <;> rfl

/-- Soundness of `dotDI`. -/
theorem mem_dotDI : ∀ (as bs : List DI) (N : ℕ) (a b : Fin N → ℝ), as.length ≤ N →
    (∀ k : Fin N, mem (a k) (as.getD k zero)) → (∀ k : Fin N, mem (b k) (bs.getD k zero)) →
    mem (∑ k, a k * b k) (dotDI as bs)
  | [], bs, N, a, b, _, ha, _ => by
      have h0 : ∀ k, a k = 0 := fun k => mem_getD_nil (ha k)
      simp only [h0, zero_mul, Finset.sum_const_zero, dotDI_nil_left]
      exact mem_zero
  | x :: s, [], N, a, b, _, _, hb => by
      have h0 : ∀ k, b k = 0 := fun k => mem_getD_nil (hb k)
      simp only [h0, mul_zero, Finset.sum_const_zero, dotDI_nil_right]
      exact mem_zero
  | x :: s, y :: t, 0, a, b, hl, _, _ => by simp at hl
  | x :: s, y :: t, N + 1, a, b, hl, ha, hb => by
      rw [Fin.sum_univ_succ, dotDI_cons]
      have ha0 := ha 0
      have hb0 := hb 0
      rw [Fin.val_zero, List.getD_cons_zero] at ha0 hb0
      refine mem_add (mem_mul ha0 hb0)
        (mem_dotDI s t N (fun k => a k.succ) (fun k => b k.succ) ?_ ?_ ?_)
      · simpa using hl
      · intro k
        have hk := ha k.succ
        rwa [Fin.val_succ, List.getD_cons_succ] at hk
      · intro k
        have hk := hb k.succ
        rwa [Fin.val_succ, List.getD_cons_succ] at hk

lemma rowBound_cons (Yi : List DI) (i j : ℕ) (col : List DI) (cols : List (List DI)) :
    rowBound Yi i j (col :: cols) =
      ((if i = j then one else zero).sub (dotDI Yi col)).mag + rowBound Yi i (j + 1) cols := rfl

/-- Soundness of `rowBound`: it bounds `Sn` times the row sum of absolute values. -/
theorem rowBound_sound (Yi : List DI) (i : ℕ) :
    ∀ (cols : List (List DI)) (j0 N : ℕ) (e : Fin N → ℝ), cols.length = N →
    (∀ k : Fin N, mem (e k) ((if i = j0 + k then one else zero).sub (dotDI Yi (cols.getD k [])))) →
    (∑ k, |e k|) * (Sn:ℝ) ≤ rowBound Yi i j0 cols
  | [], j0, 0, e, _, _ => by simp [rowBound]
  | [], j0, N + 1, e, hN, _ => by simp at hN
  | col :: cols, j0, 0, e, hN, _ => by simp at hN
  | col :: cols, j0, N + 1, e, hN, he => by
      rw [Fin.sum_univ_succ, rowBound_cons, add_mul]
      push_cast
      have he0 := he 0
      rw [Fin.val_zero, Nat.add_zero j0, List.getD_cons_zero] at he0
      have h1 := abs_le_mag he0
      have h2 := rowBound_sound Yi i cols (j0 + 1) N (fun k => e k.succ) (by simpa using hN)
        (by
          intro k
          have hk := he k.succ
          rw [Fin.val_succ, List.getD_cons_succ, show j0 + ((k:ℕ) + 1) = j0 + 1 + k by omega]
            at hk
          exact hk)
      linarith

/-- What `rowsOK` checks, row by row. -/
theorem rowsOK_sound (cols : List (List DI)) (fv : List DI) (n qN ηN : ℕ) :
    ∀ (Ys : List (List DI)) (i0 : ℕ), rowsOK cols fv n qN ηN i0 Ys = true →
    ∀ k, k < Ys.length → (Ys.getD k []).length = n ∧
      rowBound (Ys.getD k []) (i0 + k) 0 cols ≤ qN ∧ (dotDI (Ys.getD k []) fv).mag ≤ ηN
  | [], _, _, k, hk => by simp at hk
  | Yi :: Ys, i0, h, k, hk => by
      have h' : ((Yi.length == n && decide (rowBound Yi i0 0 cols ≤ qN) &&
          decide ((dotDI Yi fv).mag ≤ ηN)) && rowsOK cols fv n qN ηN (i0 + 1) Ys) = true := h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h'
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
      cases k with
      | zero =>
        rw [List.getD_cons_zero, Nat.add_zero]
        exact ⟨h1, h2, h3⟩
      | succ k =>
        rw [List.getD_cons_succ, show i0 + (k + 1) = i0 + 1 + k by omega]
        exact rowsOK_sound cols fv n qN ηN Ys (i0 + 1) h4 k (by simpa using hk)


theorem krawCheck_sound {n : ℕ} (cm : List ℤ) (rN qN ηN : ℕ) (Ym : List (List ℤ))
    (F : (Fin n → ℝ) → Fin n → ℝ) (S : List SO) (fc : List IV)
    (hS : ∀ i : Fin n, EncS n (boxOf cm rN) (fun x => F x i) (S.getD i ⟨zero, [], false⟩))
    (hc : ∀ i : Fin n, EncV n (boxOf cm 0) (fun x => F x i) (fc.getD i ⟨zero, false⟩))
    (hcm : cm.length = n)
    (h : krawCheck n (Ym.map (List.map fun m => ⟨m, 0⟩)) S fc rN qN ηN = true) :
    ∃ x : Fin n → ℝ, x ∈ Box n (boxOf cm rN) ∧ F x = 0 := by
  classical
  have hS0 : (0:ℝ) < Sn := Sn_posR
  have h' := h
  unfold krawCheck at h'
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h'
  obtain ⟨⟨⟨⟨⟨⟨⟨hSok, hfok⟩, hSlen⟩, hflen⟩, hYlen⟩, hrows⟩, hqS⟩, hfitN⟩ := h'
  set Y : List (List DI) := Ym.map (List.map fun m => (⟨m, 0⟩ : DI)) with hY
  set cols : List (List DI) := (List.range n).map fun j => S.map fun r => r.s.getD j zero
    with hcolsdef
  set fv : List DI := fc.map (·.v) with hfv
  -- the real data
  set c : Fin n → ℝ := fun i => ((cm.getD i 0 : ℤ) : ℝ) / Sn with hc_def
  set Ymat : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i k => (((Ym.getD i []).getD k 0 : ℤ) : ℝ) / Sn with hYmat_def
  have hbox : ∀ x : Fin n → ℝ, x ∈ Box n (boxOf cm rN) ↔ ∀ i, |x i - c i| ≤ (rN:ℝ) / Sn :=
    fun x => mem_box_boxOf_iff cm rN hcm x
  have hcbox : c ∈ Box n (boxOf cm 0) := by
    rw [mem_box_boxOf_iff cm 0 hcm c]
    intro i
    simp [hc_def]
  -- flags and lookups
  have hSok' : ∀ i : Fin n, (S.getD i ⟨zero, [], false⟩).ok = true := by
    intro i
    have hi : (i:ℕ) < S.length := by rw [hSlen]; exact i.isLt
    rw [List.getD_eq_getElem _ _ hi]
    exact hSok _ (List.getElem_mem hi)
  have hfok' : ∀ i : Fin n, (fc.getD i ⟨zero, false⟩).ok = true := by
    intro i
    have hi : (i:ℕ) < fc.length := by rw [hflen]; exact i.isLt
    rw [List.getD_eq_getElem _ _ hi]
    exact hfok _ (List.getElem_mem hi)
  have hcolget : ∀ j k : Fin n,
      (S.map fun r => r.s.getD j zero).getD k zero = (S.getD k ⟨zero, [], false⟩).s.getD j zero := by
    intro j k
    have hk : (k:ℕ) < S.length := by rw [hSlen]; exact k.isLt
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ hk,
      List.getElem_map]
  have hcols : ∀ j : Fin n, cols.getD j [] = S.map fun r => r.s.getD (j:ℕ) zero := by
    intro j
    rw [hcolsdef, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
  have hfvget : ∀ k : Fin n, fv.getD k zero = (fc.getD k ⟨zero, false⟩).v := by
    intro k
    have hk : (k:ℕ) < fc.length := by rw [hflen]; exact k.isLt
    rw [hfv, List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ hk,
      List.getElem_map]
  have hYentry : ∀ i k : Fin n, DI.mem (Ymat i k) ((Y.getD i []).getD k zero) := by
    intro i k
    rw [hY, show (Ym.map (List.map fun m => (⟨m, 0⟩ : DI))).getD i [] =
        (Ym.getD i []).map (fun m => (⟨m, 0⟩ : DI)) from List.getD_map Ym [] _,
      show ((Ym.getD i []).map (fun m => (⟨m, 0⟩ : DI))).getD k zero =
        ⟨(Ym.getD i []).getD k 0, 0⟩ from List.getD_map _ (0:ℤ) _,
      mem_mk_iff]
    simp [hYmat_def]
  have hrow : ∀ i : Fin n, (Y.getD i []).length = n ∧ rowBound (Y.getD i []) i 0 cols ≤ qN ∧
      (dotDI (Y.getD i []) fv).mag ≤ ηN := by
    intro i
    have hi : (i:ℕ) < Y.length := by
      have := i.isLt
      simp only [hY, List.length_map] at hYlen ⊢
      omega
    have := rowsOK_sound cols fv n qN ηN Y 0 hrows i hi
    simpa only [Nat.zero_add] using this
  -- the scalar conditions
  have hq : (qN:ℝ) / Sn < 1 := by
    rw [div_lt_one hS0]; exact_mod_cast hqS
  have hr : (0:ℝ) ≤ (rN:ℝ) / Sn := by positivity
  have hfit : (ηN:ℝ) / Sn + (qN:ℝ) / Sn * ((rN:ℝ) / Sn) ≤ (rN:ℝ) / Sn := by
    have h1 : (ηN:ℝ) * Sn + qN * rN ≤ rN * Sn := by exact_mod_cast hfitN
    have e1 : (ηN:ℝ) / Sn + (qN:ℝ) / Sn * ((rN:ℝ) / Sn)
        = ((ηN:ℝ) * Sn + qN * rN) / (Sn * Sn) := by
      field_simp
    have e2 : (rN:ℝ) / Sn = ((rN:ℝ) * Sn) / (Sn * Sn) := by
      field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  -- the residual at the centre
  have heta : ∀ i, |(Ymat.mulVec (F c)) i| ≤ (ηN:ℝ) / Sn := by
    intro i
    obtain ⟨hlen, -, hmag⟩ := hrow i
    have hm : DI.mem ((Ymat.mulVec (F c)) i) (dotDI (Y.getD i []) fv) := by
      show DI.mem (∑ k, Ymat i k * F c k) _
      refine mem_dotDI _ _ n _ _ hlen.le (fun k => hYentry i k) (fun k => ?_)
      rw [hfvget k]
      exact hc k (hfok' k) c hcbox
    rw [le_div_iff₀ hS0]
    exact (DI.abs_le_mag hm).trans (by exact_mod_cast hmag)
  -- slopes on the box
  have hslope : ∀ x y : Fin n → ℝ, (∀ i, |x i - c i| ≤ (rN:ℝ) / Sn) →
      (∀ i, |y i - c i| ≤ (rN:ℝ) / Sn) →
      ∃ Sm : Matrix (Fin n) (Fin n) ℝ, F x - F y = Sm.mulVec (x - y) ∧
        ∀ i, ∑ j, |(1 - Ymat * Sm) i j| ≤ (qN:ℝ) / Sn := by
    intro x y hx hy
    have hxB : x ∈ Box n (boxOf cm rN) := (hbox x).2 hx
    have hyB : y ∈ Box n (boxOf cm rN) := (hbox y).2 hy
    have hex : ∀ i : Fin n, ∃ d : Fin n → ℝ,
        (∀ j, DI.mem (d j) ((S.getD i ⟨zero, [], false⟩).s.getD j zero)) ∧
          F x i - F y i = ∑ j, d j * (x j - y j) :=
      fun i => (hS i (hSok' i)).2 x hxB y hyB
    choose D hDmem hDeq using hex
    refine ⟨Matrix.of D, ?_, ?_⟩
    · funext i
      rw [Pi.sub_apply, hDeq i]
      simp [Matrix.mulVec, dotProduct]
    · intro i
      obtain ⟨hlen, hrb, -⟩ := hrow i
      rw [le_div_iff₀ hS0]
      refine le_trans (rowBound_sound (Y.getD i []) i cols 0 n
        (fun j => (1 - Ymat * Matrix.of D) i j) (by rw [hcolsdef]; simp) (fun j => ?_))
        (by exact_mod_cast hrb)
      rw [hcols j, Nat.zero_add, Matrix.sub_apply, Matrix.mul_apply]
      refine DI.mem_sub ?_ (mem_dotDI _ _ n _ _ hlen.le (fun k => hYentry i k) (fun k => ?_))
      · by_cases hij : i = j
        · subst hij
          rw [Matrix.one_apply_eq, if_pos rfl]
          exact DI.mem_one
        · have hij' : (i:ℕ) ≠ j := fun h => hij (Fin.ext h)
          rw [Matrix.one_apply_ne hij, if_neg hij']
          exact DI.mem_zero
      · rw [hcolget j k, Matrix.of_apply]
        exact hDmem k j
  obtain ⟨x, hx, hFx⟩ := exists_zero_of_slopes F c ((rN:ℝ) / Sn) ((qN:ℝ) / Sn) ((ηN:ℝ) / Sn)
    Ymat hq hr heta hfit hslope
  exact ⟨x, (hbox x).2 hx, hFx⟩

end Theory.Tiles
