import math.PerfectGame

/-!
# Huff's criterion

`wins_of_kernel`: if the kernel of a state contains product vectors `u j ⊗ v j`, and no nonzero
product vector is orthogonal to all of them, then finitely many copies of the state win a finite
game with certainty that no classical strategy always wins (Huff 2026, Corollary 16).

* `Frame g h`: two families of vectors with `∑ |g w⟩⟨h w| = 1`;
* `Sys L M`: for every colouring of the index set with two colours, Alice has a frame in the first
  colour or Bob has one in the second. `base` gives such a system on one copy, `Sys.pair` joins
  two of them on two copies;
* `system_game`: on four copies the frames can be chosen so that all pairs of vectors with the same
  index are in the kernel, which is what the game of `PerfectGame` needs;
* `entangled_of_kernel`: a state as in the criterion is not separable.
-/

namespace Theory.BellSigns.Perfect
open Finset Matrix UnsolvedTargets
open scoped Kronecker ComplexOrder MatrixOrder Topology ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false

variable {I J I' J' S T : Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J'] [Fintype S]
variable [Fintype T] [DecidableEq I] [DecidableEq J] [DecidableEq I'] [DecidableEq J']

/-! ## Frames -/

/-- Two families of vectors with `∑ |g w⟩⟨h w| = 1`. -/
def Frame (g h : T → I → ℂ) : Prop := ∑ w, vecMulVec (g w) (star (h w)) = 1

theorem Frame.swap {g h : T → I → ℂ} (f : Frame g h) : Frame h g := by
  have := congrArg conjTranspose f
  rw [conjTranspose_one,conjTranspose_sum] at this
  rw [Frame,← this]
  refine sum_congr rfl fun w _ => ?_
  ext x y
  simp [vecMulVec_apply,mul_comm]

/-- Product vector. -/
def ten (x : I → ℂ) (y : J → ℂ) : I × J → ℂ := fun p => x p.1 * y p.2

/-- A frame, followed by a frame that may depend on the first result. -/
theorem Frame.glue {g h : S → I → ℂ} (f : Frame g h) {g' h' : S → T → I' → ℂ}
    (f' : ∀ a, (g a = 0 ∧ h a = 0) ∨ Frame (g' a) (h' a)) :
    Frame (fun p : S × T => ten (g p.1) (g' p.1 p.2)) (fun p => ten (h p.1) (h' p.1 p.2)) := by
  rw [Frame]
  ext x y
  have e (a : S) : ∑ b, g a x.1 * g' a b x.2 * (star (h a y.1) * star (h' a b y.2)) =
      g a x.1 * star (h a y.1) * (1 : Matrix I' I' ℂ) x.2 y.2 := by
    rcases f' a with ⟨p,q⟩ | p
    · simp [p,q]
    · rw [← p]
      simp only [Matrix.sum_apply,vecMulVec_apply,mul_sum,Pi.star_apply]
      exact sum_congr rfl fun _ _ => by ring
  have e' := congrFun (congrFun f x.1) y.1
  simp only [Matrix.sum_apply,vecMulVec_apply,Pi.star_apply] at e' ⊢
  have m (a : S) (b : T) : g a x.1 * g' a b x.2 * star (h a y.1 * h' a b y.2) =
      g a x.1 * g' a b x.2 * (star (h a y.1) * star (h' a b y.2)) := by rw [star_mul']
  simp only [ten,Fintype.sum_prod_type,m,e,← sum_mul,e']
  rcases x with ⟨x,x'⟩; rcases y with ⟨y,y'⟩
  by_cases p : x = y <;> by_cases q : x' = y' <;> simp [Matrix.one_apply,p,q]

/-- Vectors that only zero is orthogonal to are half of a frame. -/
theorem frame_of_span (u : T → I → ℂ) (P : T → Prop) [DecidablePred P]
    (h : ∀ a : I → ℂ, (∀ j, P j → a ⬝ᵥ u j = 0) → a = 0) :
    ∃ g k : T → I → ℂ, Frame g k ∧ (∀ j, ¬ P j → g j = 0 ∧ k j = 0) ∧ ∀ j, ∃ c : ℂ, g j = c • u j := by
  let U : Matrix I T ℂ := Matrix.of fun x j => if P j then u j x else 0
  have hU : Function.Injective U.vecMul := by
    change Function.Injective (Matrix.vecMulLinear U)
    rw [injective_iff_map_eq_zero]
    intro a ha
    refine h a fun j hj => ?_
    have := congrFun ha j
    simpa [Matrix.vecMul,U,hj] using this
  have hA := (Matrix.PosDef.mul_conjTranspose_self U hU)
  let C : Matrix T I ℂ := Uᴴ * (U * Uᴴ)⁻¹
  have hC : U * C = 1 := by
    rw [← Matrix.mul_assoc]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit)
  refine ⟨fun j x => U x j,fun j x => star (C j x),?_,fun j hj => ⟨?_,?_⟩,fun j => ?_⟩
  · rw [Frame,← hC]
    ext x y
    simp [Matrix.sum_apply,vecMulVec_apply,Matrix.mul_apply]
  · ext x; simp [U,hj]
  · ext x
    simp [C,Matrix.mul_apply,U,hj]
  · by_cases hj : P j
    · exact ⟨1,by ext x; simp [U,hj]⟩
    · exact ⟨0,by ext x; simp [U,hj]⟩

/-! ## Systems: in every colouring one side has a frame of its colour -/

/-- `L w g h` lists the pairs of vectors Alice may use at `w`, and `M` those of Bob. For every
colouring, Alice has a frame that avoids the colour `true` or Bob one that avoids `false`. -/
def Sys (L : T → (I → ℂ) → (I → ℂ) → Prop) (M : T → (J → ℂ) → (J → ℂ) → Prop) : Prop :=
  (∀ w, L w 0 0) ∧ (∀ w, M w 0 0) ∧ ∀ χ : T → Bool,
    (∃ g h, Frame g h ∧ (∀ w, χ w = true → g w = 0 ∧ h w = 0) ∧ ∀ w, L w (g w) (h w)) ∨
    (∃ g h, Frame g h ∧ (∀ w, χ w = false → g w = 0 ∧ h w = 0) ∧ ∀ w, M w (g w) (h w))

variable {L : T → (I → ℂ) → (I → ℂ) → Prop} {M : T → (J → ℂ) → (J → ℂ) → Prop}

theorem Sys.swapL (h : Sys L M) : Sys (fun w a b => L w b a) M := by
  refine ⟨h.1,h.2.1,fun χ => (h.2.2 χ).imp_left ?_⟩
  rintro ⟨a,b,f,z,l⟩
  exact ⟨b,a,f.swap,fun w hw => (z w hw).symm,l⟩

theorem Sys.swapR (h : Sys L M) : Sys L (fun w a b => M w b a) := by
  refine ⟨h.1,h.2.1,fun χ => (h.2.2 χ).imp_right ?_⟩
  rintro ⟨a,b,f,z,l⟩
  exact ⟨b,a,f.swap,fun w hw => (z w hw).symm,l⟩

/-- Pairs for two systems side by side. -/
def both (L : S → (I → ℂ) → (I → ℂ) → Prop) (L' : T → (I' → ℂ) → (I' → ℂ) → Prop) (p : S × T)
    (g h : I × I' → ℂ) : Prop :=
  ∃ a b a' b', L p.1 a b ∧ L' p.2 a' b' ∧ g = ten a a' ∧ h = ten b b'

@[simp] theorem ten_zero (x : I → ℂ) : ten x (0 : J → ℂ) = 0 := by ext p; simp [ten]
@[simp] theorem zero_ten (y : J → ℂ) : ten (0 : I → ℂ) y = 0 := by ext p; simp [ten]

/-- One half of the product lemma. -/
theorem glue_side {L : S → (I → ℂ) → (I → ℂ) → Prop} {L' : T → (I' → ℂ) → (I' → ℂ) → Prop}
    (h0 : ∀ w, L' w 0 0) {P : S → Prop} {A : S × T → Prop}
    (h : ∃ g h, Frame g h ∧ (∀ w, ¬ P w → g w = 0 ∧ h w = 0) ∧ ∀ w, L w (g w) (h w))
    (h' : ∀ a, P a → ∃ g h, Frame g h ∧ (∀ w, A (a,w) → g w = 0 ∧ h w = 0) ∧
      ∀ w, L' w (g w) (h w)) :
    ∃ g h, Frame g h ∧ (∀ w, A w → g w = 0 ∧ h w = 0) ∧ ∀ w, both L L' w (g w) (h w) := by
  classical
  obtain ⟨g,k,f,z,l⟩ := h
  have (a : S) : ∃ g' k' : T → I' → ℂ, ((g a = 0 ∧ k a = 0) ∨ Frame g' k') ∧
      (∀ w, A (a,w) → g' w = 0 ∧ k' w = 0) ∧ ∀ w, L' w (g' w) (k' w) := by
    by_cases p : P a
    · obtain ⟨g',k',f',z',l'⟩ := h' a p
      exact ⟨g',k',.inr f',z',l'⟩
    · exact ⟨0,0,.inl (z a p),fun _ _ => ⟨rfl,rfl⟩,h0⟩
  choose g' k' f' z' l' using this
  refine ⟨_,_,f.glue f',fun w hw => ?_,fun w => ⟨_,_,_,_,l w.1,l' w.1 w.2,rfl,rfl⟩⟩
  obtain ⟨p,q⟩ := z' w.1 w.2 hw
  constructor <;> simp [p,q]

/-- Two systems side by side form a system. -/
theorem Sys.pair {L : S → (I → ℂ) → (I → ℂ) → Prop} {M : S → (J → ℂ) → (J → ℂ) → Prop}
    {L' : T → (I' → ℂ) → (I' → ℂ) → Prop} {M' : T → (J' → ℂ) → (J' → ℂ) → Prop}
    (h : Sys L M) (h' : Sys L' M') : Sys (both L L') (both M M') := by
  classical
  refine ⟨fun w => ⟨0,0,0,0,h.1 _,h'.1 _,by simp,by simp⟩,
    fun w => ⟨0,0,0,0,h.2.1 _,h'.2.1 _,by simp,by simp⟩,fun χ => ?_⟩
  let P (a : S) : Prop := ∃ g h, Frame g h ∧ (∀ w, χ (a,w) = true → g w = 0 ∧ h w = 0) ∧
    ∀ w, L' w (g w) (h w)
  rcases h.2.2 (fun a => !decide (P a)) with c | c
  · exact .inl (glue_side h'.1 (P := P) (by simpa using c) fun a p => p)
  · refine .inr (glue_side h'.2.1 (P := fun a => ¬ P a) (by simpa using c) fun a p => ?_)
    exact (h'.2.2 fun w => χ (a,w)).resolve_left p

/-- Vectors with no nonzero product vector orthogonal to all of them form a system. -/
theorem base (u : T → I → ℂ) (v : T → J → ℂ)
    (h : ∀ a b, (∀ j, (a ⬝ᵥ u j) * (b ⬝ᵥ v j) = 0) → a = 0 ∨ b = 0) :
    Sys (fun j g _ => ∃ c : ℂ, g = c • u j) (fun j g _ => ∃ c : ℂ, g = c • v j) := by
  classical
  refine ⟨fun w => ⟨0,by simp⟩,fun w => ⟨0,by simp⟩,fun χ => ?_⟩
  by_cases p : ∀ a : I → ℂ, (∀ j, χ j = false → a ⬝ᵥ u j = 0) → a = 0
  · obtain ⟨g,k,f,z,l⟩ := frame_of_span u (fun j => χ j = false) p
    exact .inl ⟨g,k,f,fun w hw => z w (by simp [hw]),l⟩
  · push Not at p
    obtain ⟨a,ha,a0⟩ := p
    obtain ⟨g,k,f,z,l⟩ := frame_of_span v (fun j => χ j = true) fun b hb =>
      (h a b fun j => by cases c : χ j <;> simp [ha,hb,c]).resolve_left a0
    exact .inr ⟨g,k,f,fun w hw => z w (by simp [hw]),l⟩

/-! ## Kernels -/

/-- Two copies side by side, sorted by laboratory. -/
def dbl (R : Matrix (I × J) (I × J) ℂ) (R' : Matrix (I' × J') (I' × J') ℂ) :
    Matrix ((I × I') × (J × J')) ((I × I') × (J × J')) ℂ :=
  fun p q => R (p.1.1,p.2.1) (q.1.1,q.2.1) * R' (p.1.2,p.2.2) (q.1.2,q.2.2)

theorem dbl_ten (R : Matrix (I × J) (I × J) ℂ) (R' : Matrix (I' × J') (I' × J') ℂ)
    (x : I → ℂ) (x' : I' → ℂ) (y : J → ℂ) (y' : J' → ℂ)
    (h : R *ᵥ ten x y = 0 ∨ R' *ᵥ ten x' y' = 0) : dbl R R' *ᵥ ten (ten x x') (ten y y') = 0 := by
  ext p
  have e : (dbl R R' *ᵥ ten (ten x x') (ten y y')) p =
      (R *ᵥ ten x y) (p.1.1,p.2.1) * (R' *ᵥ ten x' y') (p.1.2,p.2.2) := by
    simp only [Matrix.mulVec,dotProduct]
    rw [sum_mul_sum,← Fintype.sum_prod_type',← (Equiv.prodProdProdComm I I' J J').sum_comp]
    refine sum_congr rfl fun q _ => ?_
    simp only [dbl,ten,Equiv.prodProdProdComm_apply]
    ring
  rw [e]
  rcases h with h | h <;> simp [h]

theorem kill_trace (R : Matrix (I × J) (I × J) ℂ) (x : I → ℂ) (y : J → ℂ)
    (h : R *ᵥ ten x y = 0) :
    (R * (vecMulVec x (star x) ⊗ₖ vecMulVec y (star y))).trace = 0 := by
  have e : vecMulVec x (star x) ⊗ₖ vecMulVec y (star y) =
      vecMulVec (ten x y) (star (ten x y)) := by
    ext p q
    simp [vecMulVec_apply,ten]; ring
  rw [e,Matrix.mul_vecMulVec,h]
  simp

/-! ## From a system to a game -/

section
variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T] [DecidableEq I] [DecidableEq J]

/-- The two rank-one operators of a pair of vectors: a quarter of the square of `g ± h`. -/
def pm (g h : I → ℂ) (i : Bool) : Matrix I I ℂ :=
  (4:ℝ)⁻¹ • vecMulVec (g + (if i then (1:ℂ) else -1) • h) (star (g + (if i then (1:ℂ) else -1) • h))

theorem pm_psd (g h : I → ℂ) (i : Bool) : (pm g h i).PosSemidef :=
  (posSemidef_vecMulVec_self_star _).smul (by norm_num : (0:ℝ) ≤ 4⁻¹)

theorem Frame.pm {g h : T → I → ℂ} (f : Frame g h) :
    ∑ w, pm (g w) (h w) true - ∑ w, pm (g w) (h w) false = 1 := by
  have e : (1 : Matrix I I ℂ) = (2:ℂ)⁻¹ • ((1 : Matrix I I ℂ) + 1) := by
    rw [← two_smul ℂ (1 : Matrix I I ℂ),smul_smul]; norm_num
  rw [e]
  nth_rewrite 1 [← f]
  rw [← f.swap]
  ext x y
  simp only [Perfect.pm,Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply,Matrix.add_apply,
    ← sum_sub_distrib,← sum_add_distrib,smul_eq_mul,mul_sum,vecMulVec_apply,Pi.add_apply,
    Pi.star_apply,Pi.smul_apply,Complex.real_smul,star_add,star_mul']
  refine sum_congr rfl fun w _ => ?_
  simp
  ring

/-- A system whose vectors all give product vectors in the kernel yields a perfect game. -/
theorem system_game {R : Matrix (I × J) (I × J) ℂ} {L : T → (I → ℂ) → (I → ℂ) → Prop}
    {M : T → (J → ℂ) → (J → ℂ) → Prop} (hS : Sys L M)
    (h0 : ∀ w g h g' h', L w g h → M w g' h' → R *ᵥ ten g g' = 0 ∧ R *ᵥ ten g h' = 0 ∧
      R *ᵥ ten h g' = 0 ∧ R *ᵥ ten h h' = 0) [Nonempty I] [Nonempty J] :
    ∃ N, 0 < N ∧ Certain (pile N R) := by
  classical
  obtain ⟨-,-,hS⟩ := hS
  let Q := {χ : T → Bool // ∃ g h, Frame g h ∧ (∀ w, χ w = true → g w = 0 ∧ h w = 0) ∧
    ∀ w, L w (g w) (h w)}
  let Q' := {χ : T → Bool // ∃ g h, Frame g h ∧ (∀ w, χ w = false → g w = 0 ∧ h w = 0) ∧
    ∀ w, M w (g w) (h w)}
  choose g h f z l using fun q : Q => q.2
  choose g' h' f' z' l' using fun q : Q' => q.2
  have no {K : Type} [Fintype K] [DecidableEq K] [Nonempty K] {g h : T → K → ℂ}
      (f : Frame g h) (z : ∀ w, g w = 0 ∧ h w = 0) : False := by
    have := f.symm.trans (sum_eq_zero fun w _ => by rw [(z w).1]; ext; simp [vecMulVec_apply])
    exact one_ne_zero this
  have : Nonempty Q := by
    rcases hS fun _ => false with p | ⟨a,b,f,z,-⟩
    · exact ⟨⟨_,p⟩⟩
    · exact (no f fun w => z w rfl).elim
  have : Nonempty Q' := by
    rcases hS fun _ => true with ⟨a,b,f,z,-⟩ | p
    · exact (no f fun w => z w rfl).elim
    · exact ⟨⟨_,p⟩⟩
  refine block_game (e := fun q w i => pm (g q w) (h q w) i)
    (e' := fun q w i => pm (g' q w) (h' q w) i) (fun _ _ _ => pm_psd _ _ _)
    (fun _ _ _ => pm_psd _ _ _) (fun q => (f q).pm) (fun q => (f' q).pm)
    (fun q q' w i j => ?_) fun χ => ?_
  · obtain ⟨a,b,c,d⟩ := h0 w _ _ _ _ (l q w) (l' q' w)
    have k (s t : ℂ) : R *ᵥ ten (g q w + s • h q w) (g' q' w + t • h' q' w) = 0 := by
      have e : ten (g q w + s • h q w) (g' q' w + t • h' q' w) = ten (g q w) (g' q' w) +
          t • ten (g q w) (h' q' w) + s • ten (h q w) (g' q' w) +
          (s*t) • ten (h q w) (h' q' w) := by
        ext p; simp [ten]; ring
      rw [e]
      simp only [Matrix.mulVec_add,Matrix.mulVec_smul,a,b,c,d,smul_zero,add_zero]
    rw [pm,pm,Matrix.smul_kronecker,Matrix.kronecker_smul,Matrix.mul_smul,Matrix.mul_smul,
      Matrix.trace_smul,Matrix.trace_smul,kill_trace R _ _ (k _ _)]
    simp
  · refine (hS χ).imp (fun p => ⟨⟨χ,p⟩,fun w hw i => ?_⟩) fun p => ⟨⟨χ,p⟩,fun w hw i => ?_⟩
    · obtain ⟨a,b⟩ := z ⟨χ,p⟩ w hw
      simp [pm,a,b]
    · obtain ⟨a,b⟩ := z' ⟨χ,p⟩ w hw
      simp [pm,a,b]

/-- Rename the systems of a perfect game to copies of a state. -/
theorem Certain.wins {m n k : ℕ} {ρ : Mat (Fin m × Fin n)} (hk : 0 < k)
    {S : Matrix (I × J) (I × J) ℂ} (i : I ≃ (Fin k → Fin m)) (j : J ≃ (Fin k → Fin n))
    (hS : S = (copies ρ k).submatrix (i.prodCongr j) (i.prodCongr j)) (h : Certain S) : Wins ρ := by
  classical
  obtain ⟨X,Y,A,B,_,_,_,_,hX,hY,E,F,hE,hF,W,hW,h0⟩ := h
  let x := Fintype.equivFin X
  let y := Fintype.equivFin Y
  let a := Fintype.equivFin A
  let b := Fintype.equivFin B
  have ok {K V C : Type} [Fintype K] [DecidableEq K] [Fintype V] [DecidableEq V] [Fintype C]
      (r : K ≃ V) (c : C ≃ Fin (Fintype.card C)) {G : C → Matrix K K ℂ} (h : Measurement G) :
      povm fun l => (G (c.symm l)).submatrix r.symm r.symm := by
    refine ⟨fun l => (h.1 _).submatrix _,?_⟩
    rw [c.symm.sum_comp (fun l => (G l).submatrix r.symm r.symm)]
    have := congrArg (fun M : Matrix K K ℂ => M.submatrix r.symm r.symm) h.2
    simp only [Matrix.submatrix_one_equiv] at this
    rw [← this]
    ext u v; simp [Matrix.sum_apply]
  refine ⟨k,_,_,_,_,hk,Fintype.card_pos,Fintype.card_pos,
    fun s t => (E (x.symm s) (a.symm t)).submatrix i.symm i.symm,
    fun s t => (F (y.symm s) (b.symm t)).submatrix j.symm j.symm,
    fun s => ok i a (hE _),fun s => ok j b (hF _),
    fun s s' t t' => W (x.symm s) (y.symm s') (a.symm t) (b.symm t'),fun f g => ?_,
    fun s s' t t' w => ?_⟩
  · obtain ⟨p,q,h⟩ := hW (fun p => a.symm (f (x p))) fun q => b.symm (g (y q))
    exact ⟨x p,y q,by simpa using h⟩
  · have tr (M : Mat (Copies m n k)) :
        M.trace = (M.submatrix (i.prodCongr j) (i.prodCongr j)).trace := by
      simp only [Matrix.trace,Matrix.diag,Matrix.submatrix_apply]
      exact ((i.prodCongr j).sum_comp fun p => M p p).symm
    rw [← h0 _ _ _ _ w,hS,tr]
    rw [← Matrix.submatrix_mul_equiv _ _ _ (i.prodCongr j) _]
    congr 2
    ext p q; simp

/-- Four systems as a function. -/
def quad (A : Type) : (A × A) × (A × A) ≃ (Fin 4 → A) where
  toFun p := ![p.1.1,p.1.2,p.2.1,p.2.2]
  invFun f := ((f 0,f 1),(f 2,f 3))
  left_inv p := rfl
  right_inv f := by ext i; fin_cases i <;> rfl

def regroup (A : Type) (N : ℕ) : (Fin N → (A × A) × (A × A)) ≃ (Fin (N*4) → A) :=
  (Equiv.piCongrRight fun _ => quad A).trans
    ((Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl A)))

/-- **Huff's criterion.** If the kernel of a state contains product vectors `u j ⊗ v j`, and no
nonzero product vector is orthogonal to all of them, then finitely many copies win a finite game
with certainty that no classical strategy always wins. -/
theorem wins_of_kernel {m n : ℕ} {ρ : Mat (Fin m × Fin n)} (hρ : density ρ) (u : T → Fin m → ℂ)
    (v : T → Fin n → ℂ) (h0 : ∀ j, ρ *ᵥ (fun x => u j x.1 * v j x.2) = 0)
    (h : ∀ a b, (∀ j, (a ⬝ᵥ u j) * (b ⬝ᵥ v j) = 0) → a = 0 ∨ b = 0) : Wins ρ := by
  classical
  have hn : Nonempty (Fin m × Fin n) := by
    by_contra h
    let _ := not_nonempty_iff.mp h
    exact one_ne_zero (hρ.2.symm.trans (by simp [trace]))
  have : Nonempty (Fin m) := ⟨hn.some.1⟩
  have : Nonempty (Fin n) := ⟨hn.some.2⟩
  have s := base u v h
  have k (j : T) (c d : ℂ) : ρ *ᵥ ten (c • u j) (d • v j) = 0 := by
    have : ten (c • u j) (d • v j) = (c*d) • (fun x : Fin m × Fin n => u j x.1 * v j x.2) := by
      ext p; simp [ten]; ring
    rw [this,Matrix.mulVec_smul,h0,smul_zero]
  obtain ⟨N,hN,hP⟩ := system_game (R := dbl (dbl ρ ρ) (dbl ρ ρ))
    ((s.pair s.swapR).pair (s.swapL.pair s.swapL.swapR)) (by
      rintro ⟨⟨a,b⟩,c,d⟩ g h g' h' ⟨_,_,_,_,⟨g1,h1,g2,h2,⟨x1,rfl⟩,⟨x2,rfl⟩,rfl,rfl⟩,
        ⟨g3,h3,g4,h4,⟨x3,rfl⟩,⟨x4,rfl⟩,rfl,rfl⟩,rfl,rfl⟩ ⟨_,_,_,_,
        ⟨_,_,_,_,⟨y1,rfl⟩,⟨y2,rfl⟩,rfl,rfl⟩,⟨_,_,_,_,⟨y3,rfl⟩,⟨y4,rfl⟩,rfl,rfl⟩,rfl,rfl⟩
      refine ⟨?_,?_,?_,?_⟩
      · exact dbl_ten _ _ _ _ _ _ (.inl (dbl_ten _ _ _ _ _ _ (.inl (k _ _ _))))
      · exact dbl_ten _ _ _ _ _ _ (.inl (dbl_ten _ _ _ _ _ _ (.inr (k _ _ _))))
      · exact dbl_ten _ _ _ _ _ _ (.inr (dbl_ten _ _ _ _ _ _ (.inl (k _ _ _))))
      · exact dbl_ten _ _ _ _ _ _ (.inr (dbl_ten _ _ _ _ _ _ (.inr (k _ _ _)))))
  refine hP.wins (k := N*4) (by omega) (regroup _ N) (regroup _ N) ?_
  ext x y
  simp only [pile_apply,copies,Matrix.submatrix_apply,Matrix.of_apply]
  rw [← finProdFinEquiv.prod_comp,Fintype.prod_prod_type]
  refine prod_congr rfl fun r _ => ?_
  have g (A : Type) (x : Fin N → (A × A) × (A × A)) (i : Fin 4) :
      regroup A N x (finProdFinEquiv (r,i)) = quad A (x r) i := by simp [regroup]
  simp only [Equiv.prodCongr_apply,Prod.map_fst,Prod.map_snd,g]
  rw [Fin.prod_univ_four,mul_assoc]
  rfl

/-- A separable state has no such family of product vectors in its kernel. -/
theorem entangled_of_kernel {m n : ℕ} {T : Type} {ρ : Mat (Fin m × Fin n)} (hρ : density ρ)
    (u : T → Fin m → ℂ) (v : T → Fin n → ℂ) (h0 : ∀ j, ρ *ᵥ (fun x => u j x.1 * v j x.2) = 0)
    (h : ∀ a b, (∀ j, (a ⬝ᵥ u j) * (b ⬝ᵥ v j) = 0) → a = 0 ∨ b = 0) : ¬ Locc.Separable ρ := by
  classical
  rintro ⟨κ,_,P,Q,hP,hQ,e⟩
  have pos (k) : (P k ⊗ₖ Q k).PosSemidef := (hP k).kronecker (hQ k)
  have zero (k) (j : T) (p : Fin m) (q : Fin n) : (P k p ⬝ᵥ u j) * (Q k q ⬝ᵥ v j) = 0 := by
    let w : Fin m × Fin n → ℂ := fun x => u j x.1 * v j x.2
    have s : ∑ i, star w ⬝ᵥ ((P i ⊗ₖ Q i) *ᵥ w) = 0 := by
      rw [← dotProduct_sum,← Matrix.sum_mulVec,← e,h0 j,dotProduct_zero]
    have z := (sum_eq_zero_iff_of_nonneg fun i _ => (pos i).dotProduct_mulVec_nonneg w).mp s k
      (mem_univ k)
    have := congrFun ((pos k).dotProduct_mulVec_zero_iff w |>.mp z) (p,q)
    refine Eq.trans ?_ this
    simp only [Matrix.mulVec,dotProduct,sum_mul_sum,Fintype.sum_prod_type,kroneckerMap_apply,w]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have all (k) : P k ⊗ₖ Q k = 0 := by
    ext ⟨p,q⟩ ⟨p',q'⟩
    rcases h (P k p) (Q k q) (fun j => zero k j p q) with a | a <;>
      simp [kroneckerMap_apply,a]
  have : ρ = 0 := e.trans (sum_eq_zero fun k _ => all k)
  exact one_ne_zero (hρ.2.symm.trans (by simp [this]))

end

end
end Theory.BellSigns.Perfect
