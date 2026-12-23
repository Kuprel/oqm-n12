import math.BellManyCopies
import math.BellLocalTables

/-!
# Games that some copies of a state win with certainty

`Wins ρ`: finitely many copies of `ρ` win a finite game with certainty that no classical strategy
always wins. `W x y a b` says that the answers `a`, `b` to the questions `x`, `y` lose.

* `Wins.near`: every matrix close to such a `ρ` has a table that is not local (`Conclusion`);
* `block_game`: a sufficient condition in terms of one block of copies. Alice and Bob each name one
  of `2L-1` blocks and an answer in it, and lose if they name the same.

The game and its use for states with product vectors in the kernel are due to Huff (2026). The
measurements in `reply` and the proofs here are written for this package.
-/

namespace Theory.BellSigns.Perfect
open Finset Matrix UnsolvedTargets
open scoped Kronecker ComplexOrder MatrixOrder Topology ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false

/-- Finitely many copies win a finite game with certainty that no classical strategy always wins. -/
def Wins {m n : ℕ} (ρ : Mat (Fin m × Fin n)) : Prop :=
  ∃ k X Y A B : ℕ, 0 < k ∧ 0 < X ∧ 0 < Y ∧
    ∃ E : Fin X → Fin A → Mat (Fin k → Fin m), ∃ F : Fin Y → Fin B → Mat (Fin k → Fin n),
      (∀ x, povm (E x)) ∧ (∀ y, povm (F y)) ∧ ∃ W : Fin X → Fin Y → Fin A → Fin B → Prop,
        (∀ (f : Fin X → Fin A) (g : Fin Y → Fin B), ∃ x y, W x y (f x) (g y)) ∧
        ∀ x y a b, W x y a b → (copies ρ k * (E x a ⊗ₖ F y b)).trace = 0

/-- A classical table loses with total probability at least one. -/
theorem local_loss {X Y A B : ℕ} {p : Fin X → Fin Y → Fin A → Fin B → ℝ} (h : localTable p)
    (W : Fin X → Fin Y → Fin A → Fin B → Prop) [∀ x y a b, Decidable (W x y a b)]
    (hW : ∀ (f : Fin X → Fin A) (g : Fin Y → Fin B), ∃ x y, W x y (f x) (g y)) :
    1 ≤ ∑ x, ∑ y, ∑ a, ∑ b, if W x y a b then p x y a b else 0 := by
  obtain ⟨N,w,f,g,hw,hs,hp⟩ := h
  have e (x y) : (∑ a, ∑ b, if W x y a b then p x y a b else 0) =
      ∑ i, if W x y (f i x) (g i y) then w i else 0 := by
    have q (a b) : (if W x y a b then p x y a b else 0) =
        ∑ i, if f i x = a ∧ g i y = b then (if W x y a b then w i else 0) else 0 := by
      rw [hp]; split_ifs <;> simp
    simp only [q]
    simp_rw [sum_comm (t := (univ : Finset (Fin N)))]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single (f i x),sum_eq_single (g i y)] <;> simp +contextual [eq_comm]
  simp only [e]
  simp_rw [sum_comm (t := (univ : Finset (Fin N)))]
  rw [← hs]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨x,y,hxy⟩ := hW (f i) (g i)
  have pos (x y) : 0 ≤ if W x y (f i x) (g i y) then w i else 0 := by split_ifs <;> simp [hw]
  calc w i = if W x y (f i x) (g i y) then w i else 0 := by rw [if_pos hxy]
    _ ≤ ∑ y, if W x y (f i x) (g i y) then w i else 0 :=
      single_le_sum (fun y _ => pos x y) (mem_univ y)
    _ ≤ _ := single_le_sum (f := fun x => ∑ y, if W x y (f i x) (g i y) then w i else 0)
      (fun x _ => sum_nonneg fun y _ => pos x y) (mem_univ x)

/-- Winning with certainty survives small changes of the state as nonlocality. -/
theorem Wins.near {m n : ℕ} {ρ : Mat (Fin m × Fin n)} (h : Wins ρ) :
    ∀ᶠ σ in 𝓝 ρ, Conclusion σ := by
  classical
  obtain ⟨k,X,Y,A,B,hk,hX,hY,E,F,hE,hF,W,hW,h0⟩ := h
  let loss (σ : Mat (Fin m × Fin n)) : ℝ := ∑ x, ∑ y, ∑ a, ∑ b,
    if W x y a b then ((copies σ k * (E x a ⊗ₖ F y b)).trace).re else 0
  have hc : Continuous loss := by
    refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
      continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
    split_ifs
    · refine Complex.continuous_re.comp (Continuous.matrix_trace (Continuous.matrix_mul ?_
        continuous_const))
      refine continuous_matrix fun i j => ?_
      simp only [copies,Matrix.of_apply]
      exact continuous_finsetProd _ fun r _ => continuous_id.matrix_elem _ _
    · exact continuous_const
  have l0 : loss ρ < 1 := by
    have : loss ρ = 0 := sum_eq_zero fun x _ => sum_eq_zero fun y _ => sum_eq_zero fun a _ =>
      sum_eq_zero fun b _ => by
        split_ifs with q
        · rw [h0 x y a b q,Complex.zero_re]
        · rfl
    rw [this]; exact one_pos
  filter_upwards [hc.continuousAt.eventually_lt continuousAt_const l0] with σ hσ
  exact ⟨k,X,Y,A,B,hk,hX,hY,E,F,hE,hF,fun hl => absurd hσ (not_lt.mpr (local_loss hl W hW))⟩

/-! ## Product operators on many blocks -/

variable {I J T Q Q' : Type} [Fintype I] [Fintype J] [Fintype T] [Fintype Q] [Fintype Q']
variable [DecidableEq I] [DecidableEq J] {N : ℕ}

/-- Tensor product of one matrix per block. -/
def tens (M : Fin N → Matrix I I ℂ) : Matrix (Fin N → I) (Fin N → I) ℂ :=
  fun x y => ∏ r, M r (x r) (y r)

theorem tens_one : tens (fun _ : Fin N => (1 : Matrix I I ℂ)) = 1 := by
  ext x y
  by_cases h : x = y
  · subst h; simp [tens]
  · obtain ⟨r,hr⟩ := Function.ne_iff.mp h
    rw [Matrix.one_apply_ne h]
    exact prod_eq_zero (mem_univ r) (Matrix.one_apply_ne hr)

theorem tens_psd {M : Fin N → Matrix I I ℂ} (h : ∀ r, (M r).PosSemidef) :
    (tens M).PosSemidef := by
  choose A hA using fun r => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (h r).nonneg
  have e : tens M = (tens A)ᴴ * tens A := by
    ext x y
    simp only [tens,Matrix.mul_apply,conjTranspose_apply,star_prod,← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun r z => star (A r z (x r)) * A r z (y r))]
    refine prod_congr rfl fun r _ => ?_
    rw [hA r]; rfl
  rw [e]
  exact posSemidef_conjTranspose_mul_self _

/-- The tensor product is additive in each block. -/
theorem tens_sum [DecidableEq T] (M : Fin N → Matrix I I ℂ) (l : Fin N) (z : T → Matrix I I ℂ) :
    ∑ w, tens (Function.update M l (z w)) = tens (Function.update M l (∑ w, z w)) := by
  ext x y
  simp only [Matrix.sum_apply,tens]
  have e (K : Matrix I I ℂ) : ∏ r, Function.update M l K r (x r) (y r) =
      K (x l) (y l) * ∏ r ∈ univ.erase l, M r (x r) (y r) := by
    rw [← mul_prod_erase _ _ (mem_univ l),Function.update_self]
    exact congrArg _ (prod_congr rfl fun r hr => by rw [Function.update_of_ne (ne_of_mem_erase hr)])
  simp only [e,Matrix.sum_apply,sum_mul]

theorem tens_trace (R : Matrix (I × J) (I × J) ℂ) (M : Fin N → Matrix I I ℂ)
    (K : Fin N → Matrix J J ℂ) :
    (pile N R * (tens M ⊗ₖ tens K)).trace = ∏ r, (R * (M r ⊗ₖ K r)).trace := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,pile_apply,kroneckerMap_apply,tens,
    ← prod_mul_distrib]
  rw [Fintype.prod_sum,← (join I J N).sum_comp]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_sum,← (join I J N).sum_comp]
  rfl

/-- Resolution of the identity over the sets of blocks. -/
theorem tens_split (C D : Fin N → Matrix I I ℂ) (h : ∀ r, C r + D r = 1) :
    ∑ t : Finset (Fin N), tens (fun r => if r ∈ t then C r else D r) = 1 := by
  rw [← tens_one]
  ext x y
  simp only [Matrix.sum_apply,tens]
  have := Finset.prod_add (fun r => C r (x r) (y r)) (fun r => D r (x r) (y r)) univ
  simp only [← Matrix.add_apply,h] at this
  rw [this,powerset_univ]
  refine sum_congr rfl fun t _ => ?_
  rw [← prod_mul_prod_compl t,← compl_eq_univ_sdiff]
  congr 1
  · exact prod_congr rfl fun r hr => by rw [if_pos hr]
  · exact prod_congr rfl fun r hr => by rw [if_neg (mem_compl.mp hr)]

/-! ## One answer per question, placed in one of the blocks -/

/-- The operator of the answer `a.2` in block `a.1`, when the blocks in `s` are in use. The sum
runs over sets `t` of blocks with a chosen element `lead t`. -/
def spread (lead : Finset (Fin N) → Fin N) (C D : Fin N → Matrix I I ℂ)
    (z y : Fin N → T → Matrix I I ℂ) (s : Finset (Fin N)) (a : Fin N × T) :
    Matrix (Fin N → I) (Fin N → I) ℂ :=
  if a.1 ∈ s then ∑ t : Finset (Fin N), if t.Nonempty ∧ lead t = a.1 then
    tens (Function.update (fun r => if r ∈ t then C r else D r) a.1
      (if t = {a.1} then z a.1 a.2 else y a.1 a.2)) else 0
  else 0

theorem spread_sum {lead : Finset (Fin N) → Fin N} (hl : ∀ t, t.Nonempty → lead t ∈ t)
    {C D : Fin N → Matrix I I ℂ} (h : ∀ r, C r + D r = 1) {z y : Fin N → T → Matrix I I ℂ}
    {s : Finset (Fin N)} (hs : s.Nonempty) (h0 : ∀ r ∉ s, C r = 0)
    (hz : ∀ r ∈ s, ∑ w, z r w = C r + (s.card:ℝ)⁻¹ • D r) (hy : ∀ r ∈ s, ∑ w, y r w = C r) :
    ∑ a, spread lead C D z y s a = 1 := by
  classical
  let V (t : Finset (Fin N)) := tens fun r => if r ∈ t then C r else D r
  have up (t : Finset (Fin N)) (l) (hlt : l ∈ t) :
      tens (Function.update (fun r => if r ∈ t then C r else D r) l (C l)) = V t := by
    congr 1
    exact Function.update_eq_self_iff.mpr (by simp [hlt])
  have key (l : Fin N) : ∑ w, spread lead C D z y s (l,w) =
      (∑ t, if t.Nonempty ∧ lead t = l then V t else 0) +
        if l ∈ s then (s.card:ℝ)⁻¹ • V ∅ else 0 := by
    by_cases hls : l ∈ s
    · have e (t : Finset (Fin N)) : (∑ w, if t.Nonempty ∧ lead t = l then
          tens (Function.update (fun r => if r ∈ t then C r else D r) l
            (if t = {l} then z l w else y l w)) else 0) =
          (if t.Nonempty ∧ lead t = l then V t else 0) +
            if t = {l} then (s.card:ℝ)⁻¹ • V ∅ else 0 := by
        by_cases ht : t = {l}
        · have c : t.Nonempty ∧ lead t = l := by
            subst ht
            exact ⟨singleton_nonempty l,by simpa using hl {l} (singleton_nonempty l)⟩
          simp only [if_pos c,if_pos ht]
          rw [tens_sum,hz l hls,← up t l (by simp [ht])]
          ext a b
          have p (K : Matrix I I ℂ) (t : Finset (Fin N)) : tens (Function.update
              (fun r => if r ∈ t then C r else D r) l K) a b = K (a l) (b l) *
                ∏ r ∈ univ.erase l, (if r ∈ t then C r else D r) (a r) (b r) := by
            rw [tens,← mul_prod_erase _ _ (mem_univ l),Function.update_self]
            exact congrArg _ (prod_congr rfl fun r hr => by
              rw [Function.update_of_ne (ne_of_mem_erase hr)])
          have q : V ∅ a b = D l (a l) (b l) *
              ∏ r ∈ univ.erase l, (if r ∈ t then C r else D r) (a r) (b r) := by
            simp only [V,tens]
            rw [← mul_prod_erase _ _ (mem_univ l)]
            simp only [notMem_empty,if_false]
            exact congrArg _ (prod_congr rfl fun r hr => by
              rw [if_neg (by simp [ht,ne_of_mem_erase hr])])
          rw [Matrix.add_apply,p,p,Matrix.smul_apply,q,Matrix.add_apply,Matrix.smul_apply,
            Complex.real_smul,Complex.real_smul]
          ring
        · simp only [if_neg ht,add_zero]
          by_cases c : t.Nonempty ∧ lead t = l
          · simp only [if_pos c]
            rw [tens_sum,hy l hls,up t l (c.2 ▸ hl t c.1)]
          · simp [if_neg c]
      simp only [spread,if_pos hls]
      rw [sum_comm]
      simp only [e,sum_add_distrib]
      simp
    · simp only [spread,if_neg hls,sum_const_zero,add_zero]
      refine (sum_eq_zero fun t _ => ?_).symm
      split_ifs with c
      · have hlt : l ∈ t := c.2 ▸ hl t c.1
        rw [← up t l hlt,h0 l hls]
        ext a b
        exact prod_eq_zero (mem_univ l) (by simp)
      · rfl
  rw [Fintype.sum_prod_type]
  simp only [key,sum_add_distrib]
  rw [sum_comm,← tens_split C D h,← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin N))),
    ← add_sum_erase (a := (∅ : Finset (Fin N))) (s := univ) (f := fun t => tens fun r =>
      if r ∈ t then C r else D r) (mem_univ _)]
  have a0 : ∑ l, (if (∅ : Finset (Fin N)).Nonempty ∧ lead ∅ = l then V ∅ else 0) = 0 := by simp
  have a1 : ∑ l, (if l ∈ s then (s.card:ℝ)⁻¹ • V ∅ else 0) = V ∅ := by
    rw [sum_ite_mem,univ_inter,sum_const,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
      mul_inv_cancel₀ (by exact_mod_cast hs.card_pos.ne'),one_smul]
  rw [a0,a1,zero_add,add_comm]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  have : t.Nonempty := nonempty_iff_ne_empty.mpr (ne_of_mem_erase ht)
  simp [this,V]

theorem spread_psd (lead : Finset (Fin N) → Fin N) {C D : Fin N → Matrix I I ℂ}
    (hC : ∀ r, (C r).PosSemidef) (hD : ∀ r, (D r).PosSemidef) {z y : Fin N → T → Matrix I I ℂ}
    (hz : ∀ r w, (z r w).PosSemidef) (hy : ∀ r w, (y r w).PosSemidef) (s : Finset (Fin N))
    (a : Fin N × T) : (spread lead C D z y s a).PosSemidef := by
  unfold spread
  split_ifs
  · refine posSemidef_sum _ fun t _ => ?_
    split_ifs with c e
    all_goals first
      | exact PosSemidef.zero
      | (refine tens_psd fun r => ?_
         by_cases h : r = a.1
         · subst h; rw [Function.update_self]; first | exact hz _ _ | exact hy _ _
         · rw [Function.update_of_ne h]; split_ifs <;> first | exact hC r | exact hD r)
  · exact PosSemidef.zero

theorem kron_sum {ι κ : Type} [Fintype ι] [Fintype κ] (A : ι → Matrix I I ℂ)
    (B : κ → Matrix J J ℂ) : (∑ i, A i) ⊗ₖ (∑ j, B j) = ∑ i, ∑ j, A i ⊗ₖ B j := by
  ext x y
  simp [Matrix.sum_apply,sum_mul_sum]

/-- Two equal answers never occur if they never occur within one block. -/
theorem spread_kill (R : Matrix (I × J) (I × J) ℂ) (lead lead' : Finset (Fin N) → Fin N)
    {C D : Fin N → Matrix I I ℂ} {C' D' : Fin N → Matrix J J ℂ}
    {z y : Fin N → T → Matrix I I ℂ} {z' y' : Fin N → T → Matrix J J ℂ} (s s' : Finset (Fin N))
    (a : Fin N × T)
    (h : ∀ K K', K = z a.1 a.2 ∨ K = y a.1 a.2 → K' = z' a.1 a.2 ∨ K' = y' a.1 a.2 →
      (R * (K ⊗ₖ K')).trace = 0) :
    (pile N R * (spread lead C D z y s a ⊗ₖ spread lead' C' D' z' y' s' a)).trace = 0 := by
  unfold spread
  split_ifs
  · rw [kron_sum]
    simp only [Matrix.mul_sum,Matrix.trace_sum]
    refine sum_eq_zero fun t _ => sum_eq_zero fun t' _ => ?_
    split_ifs <;> first
      | simp
      | (rw [tens_trace]
         refine prod_eq_zero (mem_univ a.1) ?_
         rw [Function.update_self,Function.update_self]
         exact h _ _ (by simp) (by simp))
  all_goals simp

/-! ## The game on many blocks -/

open scoped Matrix.Norms.L2Operator in
theorem psd_bound {P : Matrix I I ℂ} (h : P.PosSemidef) :
    ∃ c : ℝ, ∀ L ≥ c, (L • (1 : Matrix I I ℂ) - P).PosSemidef := by
  refine ⟨‖P‖,fun L hL => Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr ?_)⟩
  refine (IsSelfAdjoint.le_algebraMap_norm_self (a := P) h.isHermitian).trans ?_
  rw [Algebra.algebraMap_eq_smul_one]
  exact smul_le_smul_of_nonneg_right hL zero_le_one

/-- A question: `L` of the blocks and one of the settings `Q` for each block. -/
abbrev Ask (N L : ℕ) (Q : Type) := {s : Finset (Fin N) // s.card = L} × (Fin N → Q)

/-- The measurement for a question. Its answers are a block and an element of `T`. -/
def reply (lead : Finset (Fin N) → Fin N) (L : ℕ) (e : Q → T → Bool → Matrix I I ℂ)
    (x : Ask N L Q) : Fin N × T → Matrix (Fin N → I) (Fin N → I) ℂ :=
  spread lead (fun r => if r ∈ x.1.1 then ((L:ℝ)-1)⁻¹ • ∑ w, e (x.2 r) w false else 0)
    (fun r => if r ∈ x.1.1 then ((L:ℝ)-1)⁻¹ • ((L:ℝ) • (1 : Matrix I I ℂ) -
      ∑ w, e (x.2 r) w true) else 1)
    (fun r w => (L:ℝ)⁻¹ • e (x.2 r) w true) (fun r w => ((L:ℝ)-1)⁻¹ • e (x.2 r) w false) x.1.1

theorem reply_ok {lead : Finset (Fin N) → Fin N} (hl : ∀ t, t.Nonempty → lead t ∈ t) {L : ℕ}
    (hL : 2 ≤ L) {e : Q → T → Bool → Matrix I I ℂ} (hp : ∀ q w i, (e q w i).PosSemidef)
    (hs : ∀ q, ∑ w, e q w true - ∑ w, e q w false = 1)
    (hb : ∀ q, ((L:ℝ) • (1 : Matrix I I ℂ) - ∑ w, e q w true).PosSemidef) (x : Ask N L Q) :
    Measurement (reply lead L e x) := by
  have L2 : (2:ℝ) ≤ L := by exact_mod_cast hL
  have l0 : (0:ℝ) ≤ (L:ℝ)⁻¹ := by positivity
  have l1 : (0:ℝ) ≤ ((L:ℝ)-1)⁻¹ := inv_nonneg.mpr (by linarith)
  have n0 : (L:ℂ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  have n1 : (L:ℂ) - 1 ≠ 0 := by
    have : (L:ℝ) - 1 ≠ 0 := by linarith
    exact_mod_cast this
  constructor
  · refine spread_psd lead (fun r => ?_) (fun r => ?_) (fun r w => (hp _ _ _).smul l0)
      (fun r w => (hp _ _ _).smul l1) _
    · split_ifs
      · exact (posSemidef_sum _ fun w _ => hp _ _ _).smul l1
      · exact PosSemidef.zero
    · split_ifs
      · exact (hb _).smul l1
      · exact PosSemidef.one
  · have eP (q) : ∑ w, e q w true = 1 + ∑ w, e q w false := by rw [← hs q]; abel
    refine spread_sum hl (fun r => ?_) (card_pos.mp (by rw [x.1.2]; omega)) (fun r hr => if_neg hr)
      (fun r hr => ?_) (fun r hr => ?_)
    · split_ifs
      · rw [eP]
        ext i j
        simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,Complex.real_smul]
        push_cast
        field_simp
        ring
      · exact zero_add _
    · simp only [if_pos hr,x.1.2,← smul_sum]
      rw [eP]
      ext i j
      simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,Complex.real_smul]
      push_cast
      field_simp
      ring
    · simp only [if_pos hr,← smul_sum]

/-- Answers that a question does not allow have the operator zero. -/
theorem reply_zero (lead : Finset (Fin N) → Fin N) (L : ℕ) (e : Q → T → Bool → Matrix I I ℂ)
    (x : Ask N L Q) (a : Fin N × T) (h : a.1 ∉ x.1.1 ∨ ∀ i, e (x.2 a.1) a.2 i = 0) :
    reply lead L e x a = 0 := by
  unfold reply spread
  split_ifs with c
  · refine sum_eq_zero fun t _ => ?_
    have z := h.resolve_left (not_not.mpr c)
    split_ifs
    all_goals first
      | rfl
      | (ext i j
         refine prod_eq_zero (mem_univ a.1) ?_
         rw [Function.update_self]; simp [z])
  · rfl

/-- A finite game that `S` wins with certainty and no classical strategy always wins. -/
def Certain (S : Matrix (I × J) (I × J) ℂ) : Prop :=
  ∃ (X Y A B : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype A) (_ : Fintype B),
    Nonempty X ∧ Nonempty Y ∧ ∃ E : X → A → Matrix I I ℂ, ∃ F : Y → B → Matrix J J ℂ,
      (∀ x, Measurement (E x)) ∧ (∀ y, Measurement (F y)) ∧ ∃ W : X → Y → A → B → Prop,
        (∀ (f : X → A) (g : Y → B), ∃ x y, W x y (f x) (g y)) ∧
        ∀ x y a b, W x y a b → (S * (E x a ⊗ₖ F y b)).trace = 0

/-- Alice and Bob each name a block and an element of `T`, and lose if they name the same. -/
theorem block_game {R : Matrix (I × J) (I × J) ℂ} {e : Q → T → Bool → Matrix I I ℂ}
    {e' : Q' → T → Bool → Matrix J J ℂ} (hp : ∀ q w i, (e q w i).PosSemidef)
    (hp' : ∀ q w i, (e' q w i).PosSemidef) (hs : ∀ q, ∑ w, e q w true - ∑ w, e q w false = 1)
    (hs' : ∀ q, ∑ w, e' q w true - ∑ w, e' q w false = 1)
    (h0 : ∀ q q' w i j, (R * (e q w i ⊗ₖ e' q' w j)).trace = 0)
    (hc : ∀ χ : T → Bool, (∃ q, ∀ w, χ w = true → ∀ i, e q w i = 0) ∨
      ∃ q, ∀ w, χ w = false → ∀ i, e' q w i = 0) [Nonempty Q] [Nonempty Q'] :
    ∃ N, 0 < N ∧ Certain (pile N R) := by
  classical
  obtain ⟨L,hL,hb,hb'⟩ : ∃ L : ℕ, 2 ≤ L ∧
      (∀ q, ((L:ℝ) • (1 : Matrix I I ℂ) - ∑ w, e q w true).PosSemidef) ∧
      (∀ q, ((L:ℝ) • (1 : Matrix J J ℂ) - ∑ w, e' q w true).PosSemidef) := by
    choose c hc using fun q => psd_bound (posSemidef_sum univ fun w _ => hp q w true)
    choose c' hc' using fun q => psd_bound (posSemidef_sum univ fun w _ => hp' q w true)
    have b (q : Q) : |c q| ≤ ∑ q, |c q| := single_le_sum (f := fun q => |c q|) (fun q _ => abs_nonneg _) (mem_univ q)
    have b' (q : Q') : |c' q| ≤ ∑ q, |c' q| := single_le_sum (f := fun q => |c' q|) (fun q _ => abs_nonneg _) (mem_univ q)
    obtain ⟨L,hL⟩ := exists_nat_ge (2 + ∑ q, |c q| + ∑ q, |c' q|)
    have p : 0 ≤ ∑ q, |c q| := sum_nonneg fun _ _ => abs_nonneg _
    have p' : 0 ≤ ∑ q, |c' q| := sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨L,by exact_mod_cast (show (2:ℝ) ≤ L by linarith),fun q => hc q _ ?_,fun q => hc' q _ ?_⟩
    · have := le_abs_self (c q); have := b q; linarith
    · have := le_abs_self (c' q); have := b' q; linarith
  have : NeZero (2*L-1) := ⟨by omega⟩
  let lead (t : Finset (Fin (2*L-1))) : Fin (2*L-1) := if h : t.Nonempty then h.choose else 0
  have hl : ∀ t, t.Nonempty → lead t ∈ t := fun t h => by
    simp only [lead,dif_pos h]; exact h.choose_spec
  obtain ⟨s0,-,hs0⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (2*L-1)))) (n := L)
    (by simp; omega)
  have q0 := Classical.arbitrary Q
  have q0' := Classical.arbitrary Q'
  refine ⟨2*L-1,by omega,Ask (2*L-1) L Q,Ask (2*L-1) L Q',Fin (2*L-1) × T,Fin (2*L-1) × T,
    inferInstance,inferInstance,inferInstance,inferInstance,⟨⟨s0,hs0⟩,fun _ => q0⟩,
    ⟨⟨s0,hs0⟩,fun _ => q0'⟩,reply lead L e,reply lead L e',reply_ok hl hL hp hs hb,
    reply_ok hl hL hp' hs' hb',fun x y a b => a = b ∨
      (a.1 ∉ x.1.1 ∨ ∀ i, e (x.2 a.1) a.2 i = 0) ∨ (b.1 ∉ y.1.1 ∨ ∀ i, e' (y.2 b.1) b.2 i = 0),
    fun f g => ?_,fun x y a b h => ?_⟩
  · -- colour the answers of `f`; one of the two sides has `L` blocks against her
    let χ (l : Fin (2*L-1)) (w : T) : Bool := decide (∃ x, f x = (l,w))
    let K : Finset (Fin (2*L-1)) := univ.filter fun l => ∃ q, ∀ w, χ l w = true → ∀ i, e q w i = 0
    by_cases c : L ≤ K.card
    · obtain ⟨s,hsK,hs⟩ := exists_subset_card_eq c
      have d (l : Fin (2*L-1)) : ∃ q, l ∈ K → ∀ w, χ l w = true → ∀ i, e q w i = 0 := by
        by_cases h : l ∈ K
        · obtain ⟨q,hq⟩ := (mem_filter.mp h).2
          exact ⟨q,fun _ => hq⟩
        · exact ⟨q0,fun h' => absurd h' h⟩
      choose q hq using d
      let x : Ask (2*L-1) L Q := (⟨s,hs⟩,q)
      refine ⟨x,(⟨s0,hs0⟩,fun _ => q0'),.inr (.inl ?_)⟩
      by_cases m : (f x).1 ∈ s
      · exact .inr (hq _ (hsK m) _ (by simp only [χ,decide_eq_true_eq]; exact ⟨x,rfl⟩))
      · exact .inl m
    · have c' : L ≤ Kᶜ.card := by rw [card_compl,Fintype.card_fin]; omega
      obtain ⟨s,hsK,hs⟩ := exists_subset_card_eq c'
      have d (l : Fin (2*L-1)) : ∃ q, l ∈ Kᶜ → ∀ w, χ l w = false → ∀ i, e' q w i = 0 := by
        by_cases h : l ∈ Kᶜ
        · obtain ⟨q,hq⟩ := (hc (χ l)).resolve_left fun p => mem_compl.mp h (by simpa [K] using p)
          exact ⟨q,fun _ => hq⟩
        · exact ⟨q0',fun h' => absurd h' h⟩
      choose q hq using d
      let y : Ask (2*L-1) L Q' := (⟨s,hs⟩,q)
      by_cases m : (g y).1 ∈ s
      · cases z : χ (g y).1 (g y).2
        · exact ⟨(⟨s0,hs0⟩,fun _ => q0),y,.inr (.inr (.inr (hq _ (hsK m) _ z)))⟩
        · obtain ⟨x,hx⟩ := of_decide_eq_true z
          exact ⟨x,y,.inl hx⟩
      · exact ⟨(⟨s0,hs0⟩,fun _ => q0),y,.inr (.inr (.inl m))⟩
  · rcases h with rfl | h | h
    · refine spread_kill R lead lead _ _ a fun K K' hK hK' => ?_
      rcases hK with rfl | rfl <;> rcases hK' with rfl | rfl <;>
        simp [Matrix.smul_kronecker,Matrix.kronecker_smul,h0]
    · rw [reply_zero lead L e x a h]; simp
    · rw [reply_zero lead L e' y b h]; simp

end
end Theory.BellSigns.Perfect
