import math.EntangledAlgebra
import math.EntangledCore

/-!
# An entangled composition, part 4: the numbers

The maximal minors of the pencil satisfy the assumptions of `core`: `minor_far`, `minor_pts`,
`minor_six`. `witness` is a nonzero value of the composition.
-/

namespace Theory.BellSigns.Entangled
open Finset Matrix

/-- Expansion of a determinant along the first row, in a form that evaluates quickly. -/
def lap : (n : ℕ) → (Fin n → Fin n → ℤ) → ℤ
  | 0, _ => 1
  | n+1, N => ∑ j : Fin (n+1), (-1)^(j:ℕ) * N 0 j * lap n fun a b => N a.succ (j.succAbove b)

theorem lap_eq (n : ℕ) (N : Matrix (Fin n) (Fin n) ℤ) : N.det = lap n N := by
  induction n with
  | zero => exact Matrix.det_fin_zero
  | succ n ih =>
    change N.det = ∑ j : Fin (n+1), (-1)^(j:ℕ) * N 0 j * lap n fun a b => N a.succ (j.succAbove b)
    rw [Matrix.det_succ_row_zero]
    exact sum_congr rfl fun j _ => by rw [ih]; rfl

/-- The pencil written out. -/
def entry (x y z : ℤ) : Fin 6 → Fin 5 → ℤ
  | 0, 0 => x+z | 0, 4 => z | 1, 1 => y+z | 1, 4 => z | 2, 2 => x+y+3*z | 2, 4 => z
  | 3, 3 => x-y+2*z | 3, 4 => z
  | 4, 0 => 132*z | 4, 2 => 2960*z | 4, 3 => 2637*z | 4, 4 => x
  | 5, 1 => 318*z | 5, 2 => 2960*z | 5, 3 => -2637*z | 5, 4 => y
  | _, _ => 0

theorem at_entry (x : Fin 3 → ℤ) (r : Fin 6) (s : Fin 5) :
    at_ x r s = entry (x 0) (x 1) (x 2) r s := by
  fin_cases r <;> fin_cases s <;> simp [at_,pen,entry,Fin.sum_univ_succ] <;> ring

theorem minor_lap (x : Fin 3 → ℤ) (s : Fin 6) :
    minor x s = lap 5 fun a b => entry (x 0) (x 1) (x 2) (s.succAbove a) b := by
  rw [minor,lap_eq]
  congr 1
  funext a b
  exact at_entry _ _ _

theorem minor_far : ∀ j s, minor (far j) s = 0 := by
  simp only [minor_lap]
  decide +kernel

theorem minor_pts : ∀ x ∈ pts, ∀ s, (7001:ℤ) ∣ minor ![(x.1:ℤ),x.2.1,x.2.2] s := by
  simp only [minor_lap]
  decide +kernel

/-- Inverse mod 7001 of the matrix of minors at the six points. -/
def inverse : Matrix (Fin 6) (Fin 6) ℤ := !![1596,4273,5296,2080,1754,4998;
  1884,1842,5528,1850,723,808;
  2966,1232,1124,4439,6978,1813;
  4741,3206,5707,4843,3876,6136;
  1325,6151,5334,5606,5679,4166;
  3890,1929,1452,1397,3969,2007]

theorem minor_six : ∀ i s,
    (7001:ℤ) ∣ ∑ j, inverse i j * minor (six j) s - if i = s then 1 else 0 := by
  simp only [minor_lap]
  decide +kernel

/-- A nonzero value: rows 0, 2 at `(1,0,0)` and rows 0, 1, 3 at `(-1,-1,-1)`. -/
theorem witness :
    ∑ a, ∑ b, mon2 ![1,0,0] a * mon3 ![-1,-1,-1] b * tie (![0,2],![0,1,3]) (a,b) ≠ 0 := by
  rw [tie_eval,lap_eq]
  simp only [at_entry]
  decide +kernel

end Theory.BellSigns.Entangled
