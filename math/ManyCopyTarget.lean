import math.Separable

/-!
# The N12 question as a Lean proposition

This file holds the U9 definitions of `math/UnsolvedTargets.lean` in Kuprel/quantum,
copied verbatim (lines 36–37, 39–43 and 65–81 at commit
ff8df458233ffb72dec33da116b09931d6970bda) under the same namespace and `open` lines.
The other targets of that file are left out, so the package needs only the modules
the N12 proofs use.
-/

open Theory Filter Set
open scoped Topology ComplexOrder
noncomputable section
namespace UnsolvedTargets

abbrev Mat (ι : Type) := Matrix ι ι ℂ
def density {ι : Type} [Fintype ι] (ρ : Mat ι) := ρ.PosSemidef ∧ ρ.trace = 1

-- x,y index settings, a,b index outcomes. The weights cannot depend on x or y.
def localTable {X Y A B : ℕ} (p : Fin X → Fin Y → Fin A → Fin B → ℝ) : Prop :=
  ∃ n : ℕ, ∃ w : Fin n → ℝ, ∃ f : Fin n → Fin X → Fin A, ∃ g : Fin n → Fin Y → Fin B,
    (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
    ∀ x y a b, p x y a b = ∑ i, if f i x = a ∧ g i y = b then w i else 0

-- U9. Build the copy state by regrouping the tensor factors by laboratory.
abbrev Copies (m n k : ℕ) := (Fin k → Fin m) × (Fin k → Fin n)
def copies {m n : ℕ} (ρ : Mat (Fin m × Fin n)) (k : ℕ) : Mat (Copies m n k) :=
  Matrix.of fun i j => ∏ r, ρ (i.1 r, i.2 r) (j.1 r, j.2 r)

def povm {ι : Type} [Fintype ι] [DecidableEq ι] {a : ℕ} (E : Fin a → Mat ι) : Prop :=
  (∀ i, (E i).PosSemidef) ∧ ∑ i, E i = 1

open scoped Kronecker in
-- U9 many-copy-nonlocality
def manyCopyNonlocality : Prop :=
  ∀ m n : ℕ, ∀ ρ : Mat (Fin m × Fin n), density ρ → ¬Locc.Separable ρ →
    ∃ k X Y A B : ℕ, 0 < k ∧ 0 < X ∧ 0 < Y ∧
      ∃ E : Fin X → Fin A → Mat (Fin k → Fin m),
      ∃ F : Fin Y → Fin B → Mat (Fin k → Fin n),
        (∀ x, povm (E x)) ∧ (∀ y, povm (F y)) ∧
        ¬localTable (fun x y a b => ((copies ρ k * (E x a ⊗ₖ F y b)).trace).re)

end UnsolvedTargets
