import math.TilesSystem
import math.TilesData

/-!
# The kernel check of the noisy Tiles system

The kernel evaluates the system in slope arithmetic on a box of radius `≈ 3·10⁻³⁰` and in
interval arithmetic at its centre (`tiles_kraw`), and the side quantities on the box
(`tiles_side`). `tiles_root` turns this into an exact zero of the real system in the box.
-/

namespace Theory.Tiles

open Lean Elab Tactic Meta in
/-- Close `a = b` with `Eq.refl a`, leaving the definitional check to the kernel. Used where the
two sides agree by unfolding the same program at two types, which the elaborator's own check
would unfold much more slowly. -/
elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let some (_, l, _) := (← whnfR (← g.getType)).eq? | throwError "kernel_rfl: not an equation"
  g.assign (← mkEqRefl l)

def tilesX : List DI := boxOf tilesCm tilesRN
def tilesXc : List DI := boxOf tilesCm 0

noncomputable def resS : List (ES 29 tilesX) := sys (ES.var 29 tilesX)
noncomputable def resC : List (EV 29 tilesXc) := sys (EV.var 29 tilesXc)
noncomputable def resSide : List (EV 29 tilesX) := side (EV.var 29 tilesX)

/-- Signs needed on the box: `ok` everywhere, `+` positive, `0` nonzero. -/
def sideSpec : List Bool :=
  [true, true, false, false, false, false, false, false, false, false, false, true, true,
   true, true, false, false, false, false]

def sideOK (l : List IV) : Bool :=
  (List.range 19).all fun i => (l.getD i ⟨DI.zero, false⟩).ok &&
    (if sideSpec.getD i false then (l.getD i ⟨DI.zero, false⟩).v.pos
     else (l.getD i ⟨DI.zero, false⟩).v.nz)

set_option maxRecDepth 100000 in
theorem tiles_kraw : krawCheck 29 (tilesYm.map (List.map fun m => ⟨m, 0⟩)) (resS.map (·.a))
    (resC.map (·.a)) tilesRN tilesQN tilesEN = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem tiles_side : sideOK (resSide.map (·.a)) = true := by decide +kernel

/-! ## From the check to an exact zero -/

noncomputable def dfS : ES 29 tilesX := ⟨fun _ => 0, ⟨DI.zero, [], false⟩, fun h => absurd h (by decide)⟩
noncomputable def dfC : EV 29 tilesXc := ⟨fun _ => 0, ⟨DI.zero, false⟩, fun h => absurd h (by decide)⟩
noncomputable def dfV : EV 29 tilesX := ⟨fun _ => 0, ⟨DI.zero, false⟩, fun h => absurd h (by decide)⟩

/-- The real functions carried by the interval results are the system on `ℝ`. -/
theorem resS_f : ∀ i : Fin 29, (resS.getD i dfS).f = fun x => (sys (α := ℝ) x).getD i 0 := by
  intro i; fin_cases i <;> kernel_rfl
theorem resC_f : ∀ i : Fin 29, (resC.getD i dfC).f = fun x => (sys (α := ℝ) x).getD i 0 := by
  intro i; fin_cases i <;> kernel_rfl
theorem resSide_f : ∀ i : Fin 19, (resSide.getD i dfV).f = fun x => (side (α := ℝ) x).getD i 0 := by
  intro i; fin_cases i <;> kernel_rfl

set_option maxRecDepth 100000 in
/-- **An exact zero.** The real system has a zero in the box. -/
theorem tiles_root : ∃ x : Fin 29 → ℝ, x ∈ Box 29 tilesX ∧ ∀ i : Fin 29, (sys x).getD i 0 = 0 := by
  have hS : ∀ i : Fin 29, EncS 29 (boxOf tilesCm tilesRN) (fun x => (sys (α := ℝ) x).getD i 0)
      ((resS.map (·.a)).getD i ⟨DI.zero, [], false⟩) := fun i => by
    have e : (resS.map (·.a)).getD i ⟨DI.zero, [], false⟩ = (resS.getD i dfS).a :=
      List.getD_map (l := resS) dfS (fun r : ES 29 tilesX => r.a)
    rw [e, ← resS_f i]
    exact (resS.getD i dfS).h
  have hc : ∀ i : Fin 29, EncV 29 (boxOf tilesCm 0) (fun x => (sys (α := ℝ) x).getD i 0)
      ((resC.map (·.a)).getD i ⟨DI.zero, false⟩) := fun i => by
    have e : (resC.map (·.a)).getD i ⟨DI.zero, false⟩ = (resC.getD i dfC).a :=
      List.getD_map (l := resC) dfC (fun r : EV 29 tilesXc => r.a)
    rw [e, ← resC_f i]
    exact (resC.getD i dfC).h
  have hlen : tilesCm.length = 29 := by decide +kernel
  have h := krawCheck_sound (n := 29) tilesCm tilesRN tilesQN tilesEN tilesYm
    (fun x i => (sys (α := ℝ) x).getD i 0) (resS.map (·.a)) (resC.map (·.a)) hS hc hlen
  obtain ⟨x, hx, hF⟩ := h tiles_kraw
  exact ⟨x, hx, fun i => congrFun hF i⟩

/-- The side quantities have the signs recorded in `sideSpec` on the whole box. -/
theorem tiles_side_sign {x : Fin 29 → ℝ} (hx : x ∈ Box 29 tilesX) (i : Fin 19) :
    (sideSpec.getD i false = true → 0 < (side x).getD i 0) ∧ (side x).getD i 0 ≠ 0 := by
  have h := List.all_eq_true.1 tiles_side i (List.mem_range.2 i.2)
  have e : (resSide.map (·.a)).getD i ⟨DI.zero, false⟩ = (resSide.getD i dfV).a :=
    List.getD_map (l := resSide) dfV (fun r : EV 29 tilesX => r.a)
  rw [e] at h
  have henc := (resSide.getD i dfV).h
  rw [resSide_f i] at henc
  simp only [Bool.and_eq_true] at h
  obtain ⟨hok, hs⟩ := h
  have hm := henc hok x hx
  by_cases hsp : sideSpec.getD i false = true
  · rw [if_pos hsp] at hs
    exact ⟨fun _ => DI.pos_of hm hs, (DI.pos_of hm hs).ne'⟩
  · rw [if_neg hsp] at hs
    exact ⟨fun h' => absurd h' hsp, DI.ne_zero_of hm hs⟩

end Theory.Tiles
