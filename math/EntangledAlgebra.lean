import math.Composition
import math.EntangledCheck

/-!
# An entangled composition, part 3: the two operators

`pen` is a `6 × 5` matrix of integer linear forms in three variables with positive integer row
weights `wt`, chosen so that its weighted Gram matrix is symmetric in the variables (`pen_sym`).
`opX` is built from two copies of `pen` through the monomials of degree two, `opY` from three copies
through the monomials of degree three and the Levi-Civita symbol.

* `opX_ppt`, `opY_ppt`: both are PPT, being equal to their partial transposes;
* `link_gram`: `link opX opY` is a positive combination of squares of integer vectors `tie`;
* `tie_eval`, `tie_minor`: at a point of the plane these vectors are combinations of the six
  maximal minors of `pen`.
-/

namespace Theory.BellSigns.Entangled
open Finset Matrix Theory.BellSigns.Composition
open scoped BigOperators ComplexConjugate Kronecker ComplexOrder MatrixOrder

/-- The pencil: `M(x) = x₀ pen 0 + x₁ pen 1 + x₂ pen 2`. -/
def pen : Fin 3 → Matrix (Fin 6) (Fin 5) ℤ := ![
  !![1,0,0,0,0; 0,0,0,0,0; 0,0,1,0,0; 0,0,0,1,0; 0,0,0,0,1; 0,0,0,0,0],
  !![0,0,0,0,0; 0,1,0,0,0; 0,0,1,0,0; 0,0,0,-1,0; 0,0,0,0,0; 0,0,0,0,1],
  !![1,0,0,0,1; 0,1,0,0,1; 0,0,3,0,1; 0,0,0,2,1; 132,0,2960,2637,0; 0,318,2960,-2637,0]]
def wt : Fin 6 → ℕ := ![132,318,2960,2637,1,1]

theorem pen_sym : ∀ i j s t, ∑ r, (wt r:ℤ) * pen i r s * pen j r t =
    ∑ r, (wt r:ℤ) * pen j r s * pen i r t := by decide +kernel

variable {k n : ℕ}
def wts (r : Fin k → Fin 6) : ℕ := ∏ t, wt (r t)
def part (τ : (Fin k → Fin 3) → Fin n) (r : Fin k → Fin 6) (a : Fin n) (s : Fin k → Fin 5) : ℤ :=
  ∑ i, if τ i = a then ∏ t, pen (i t) (r t) (s t) else 0

theorem part_pair (τ : (Fin k → Fin 3) → Fin n) (a b : Fin n) (s s' : Fin k → Fin 5) :
    ∑ r, (wts r:ℤ) * part τ r a s * part τ r b s' =
    ∑ i, ∑ j, if τ i = a ∧ τ j = b then
      ∏ t, ∑ r, (wt r:ℤ) * pen (i t) r (s t) * pen (j t) r (s' t) else 0 := by
  have e (i j : Fin k → Fin 3) : ∏ t, ∑ r, (wt r:ℤ) * pen (i t) r (s t) * pen (j t) r (s' t) =
      ∑ r : Fin k → Fin 6,
        (wts r:ℤ) * (∏ t, pen (i t) (r t) (s t)) * ∏ t, pen (j t) (r t) (s' t) := by
    rw [Finset.prod_univ_sum]
    simp [wts,Finset.prod_mul_distrib,Fintype.piFinset_univ]
  simp only [e,part,mul_sum,sum_mul]
  rw [sum_comm]
  conv_lhs => enter [2,j]; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : τ i = a <;> by_cases h' : τ j = b <;> simp [h,h']

theorem part_sym (τ : (Fin k → Fin 3) → Fin n) (a b : Fin n) (s s' : Fin k → Fin 5) :
    ∑ r, (wts r:ℤ) * part τ r a s * part τ r b s' =
    ∑ r, (wts r:ℤ) * part τ r b s * part τ r a s' := by
  rw [part_pair,part_pair,sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [and_comm (a := τ j = a)]
  split_ifs
  · exact prod_congr rfl fun t _ => pen_sym _ _ _ _
  · rfl

theorem part_eval (τ : (Fin k → Fin 3) → Fin n) (x : Fin 3 → ℤ) (μ : Fin n → ℤ)
    (h : ∀ i, μ (τ i) = ∏ t, x (i t)) (r : Fin k → Fin 6) (s : Fin k → Fin 5) :
    ∑ a, μ a * part τ r a s = ∏ t, ∑ i, x i * pen i (r t) (s t) := by
  rw [Finset.prod_univ_sum]
  simp only [part,mul_sum,Fintype.piFinset_univ]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp [h,Finset.prod_mul_distrib]

/-- Positive integer combination of squares, as a complex matrix. -/
noncomputable def gram {ρ ν : Type} [Fintype ρ] (w : ρ → ℕ) (K : ρ → ν → ℤ) : Matrix ν ν ℂ :=
  fun x y => ((∑ r, (w r:ℤ) * K r x * K r y : ℤ) : ℂ)

theorem gram_psd {ρ ν : Type} [Fintype ρ] [Fintype ν] (w : ρ → ℕ) (K : ρ → ν → ℤ) :
    (gram w K).PosSemidef := by
  have e : gram w K = ∑ r, (w r:ℂ) •
      Matrix.vecMulVec (fun x => (K r x:ℂ)) (star fun x => (K r x:ℂ)) := by
    ext x y
    simp [gram,Matrix.sum_apply,Matrix.vecMulVec_apply,mul_assoc]
  rw [e]
  exact Matrix.posSemidef_sum _ fun r _ =>
    (Matrix.posSemidef_vecMulVec_self_star _).smul (by exact_mod_cast Nat.zero_le _)

/-- Expansion of a determinant over all words of column indices. -/
theorem det_words {R : Type} [CommRing R] {n : ℕ} (N : Matrix (Fin n) (Fin n) R) :
    ∑ s : Fin n → Fin n, (Matrix.of fun t u => if s t = u then (1:R) else 0).det * ∏ t, N t (s t) =
      N.det := by
  let D := (Matrix.detRowAlternating (R := R) (n := Fin n)).toMultilinearMap
  have e : (fun t => ∑ u, N t u • (fun v => if u = v then (1:R) else 0)) = N := by
    funext t v
    rw [Finset.sum_apply,sum_eq_single v]
    · simp
    · intro u _ h; simp [h]
    · simp
  have h : N.det = ∑ s : Fin n → Fin n,
      D (fun t => N t (s t) • fun v => if s t = v then (1:R) else 0) := by
    rw [← D.map_sum (fun t u => N t u • fun v => if u = v then (1:R) else 0)]
    exact congrArg D e.symm
  rw [h]
  refine sum_congr rfl fun s _ => ?_
  rw [D.map_smul_univ,smul_eq_mul,mul_comm]
  rfl

/-- Sign of a word in five letters: zero unless it is a permutation. -/
def lev (s : Fin 5 → Fin 5) : ℤ := (Matrix.of fun t u => if s t = u then (1:ℤ) else 0).det

theorem lev_sum (N : Matrix (Fin 5) (Fin 5) ℤ) : ∑ s, lev s * ∏ t, N t (s t) = N.det :=
  det_words N

def typ2 (i : Fin 2 → Fin 3) : Fin 6 := !![0,1,2;1,3,4;2,4,5] (i 0) (i 1)
def typ3 (i : Fin 3 → Fin 3) : Fin 10 :=
  (![!![0,1,2;1,3,4;2,4,5],!![1,3,4;3,6,7;4,7,8],!![2,4,5;4,7,8;5,8,9]] (i 0)) (i 1) (i 2)

abbrev Mid := Fin 2 → Fin 5
def left (r : Fin 2 → Fin 6) (x : Fin 6 × Mid) : ℤ := part typ2 r x.1 x.2
def right (r : Fin 3 → Fin 6) (x : Fin 10 × Mid) : ℤ :=
  ∑ g, lev (Fin.append x.2 g) * part typ3 r x.1 g
noncomputable def opX : Matrix (Fin 6 × Mid) (Fin 6 × Mid) ℂ := gram wts left
noncomputable def opY : Matrix (Fin 10 × Mid) (Fin 10 × Mid) ℂ := gram wts right

theorem opX_ppt : PPT opX := by
  refine ⟨gram_psd _ _,?_⟩
  have : turn opX = opX := by
    ext x y
    simp only [turn,opX,gram,left]
    exact congrArg _ (part_sym typ2 _ _ _ _)
  rw [this]; exact gram_psd _ _

theorem opY_ppt : PPT opY := by
  refine ⟨gram_psd _ _,?_⟩
  have key (a b : Fin 10) (e f : Mid) : ∑ r, (wts r:ℤ) * right r (a,e) * right r (b,f) =
      ∑ g, ∑ h, lev (Fin.append e g) * lev (Fin.append f h) *
        ∑ r, (wts r:ℤ) * part typ3 r a g * part typ3 r b h := by
    simp only [right,mul_sum,sum_mul]
    rw [sum_comm]
    conv_lhs => enter [2,h]; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun g _ => sum_congr rfl fun h _ => sum_congr rfl fun r _ => ?_
    ring
  have : turn opY = opY := by
    ext x y
    simp only [turn,opY,gram]
    refine congrArg _ ?_
    rw [key,key]
    exact sum_congr rfl fun g _ => sum_congr rfl fun h _ => by rw [part_sym typ3]
  rw [this]; exact gram_psd _ _

def tie (r : (Fin 2 → Fin 6) × (Fin 3 → Fin 6)) (x : Fin 6 × Fin 10) : ℤ :=
  ∑ e, left r.1 (x.1,e) * right r.2 (x.2,e)

theorem link_gram : link opX opY = gram (fun r : (Fin 2 → Fin 6) × (Fin 3 → Fin 6) =>
    wts r.1 * wts r.2) tie := by
  ext x y
  let F (p : Mid × Mid) (q : (Fin 2 → Fin 6) × (Fin 3 → Fin 6)) : ℤ :=
    ((wts q.1:ℤ) * left q.1 (x.1,p.1) * left q.1 (y.1,p.2)) *
      ((wts q.2:ℤ) * right q.2 (x.2,p.1) * right q.2 (y.2,p.2))
  have l : link opX opY x y = ((∑ p, ∑ q, F p q : ℤ) : ℂ) := by
    simp only [link,opX,opY,gram,← Int.cast_mul,← Int.cast_sum]
    refine congrArg _ ?_
    simp only [F,Fintype.sum_prod_type,sum_mul_sum]
  have r : gram (fun r : (Fin 2 → Fin 6) × (Fin 3 → Fin 6) => wts r.1 * wts r.2) tie x y =
      ((∑ q, ∑ p, F p q : ℤ) : ℂ) := by
    refine congrArg _ (sum_congr rfl fun q _ => ?_)
    simp only [F,tie,Fintype.sum_prod_type]
    rw [mul_assoc,sum_mul_sum,mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun f _ => ?_
    push_cast; ring
  rw [l,r,sum_comm]

/-! ## Evaluation at two points -/

/-- Value of the pencil. -/
def at_ (x : Fin 3 → ℤ) : Matrix (Fin 6) (Fin 5) ℤ := Matrix.of fun r s => ∑ i, x i * pen i r s

theorem mon2_typ (x : Fin 3 → ℤ) (i : Fin 2 → Fin 3) : mon2 x (typ2 i) = ∏ t, x (i t) := by
  rw [Fin.prod_univ_two]
  have key : ∀ u v : Fin 3, mon2 x (!![(0:Fin 6),1,2;1,3,4;2,4,5] u v) = x u * x v := by
    intro u v
    fin_cases u <;> fin_cases v <;> first | rfl | exact mul_comm _ _
  exact key _ _

theorem mon3_typ (x : Fin 3 → ℤ) (i : Fin 3 → Fin 3) : mon3 x (typ3 i) = ∏ t, x (i t) := by
  rw [Fin.prod_univ_three]
  have key : ∀ u v w : Fin 3, mon3 x ((![!![(0:Fin 10),1,2;1,3,4;2,4,5],!![1,3,4;3,6,7;4,7,8],
      !![2,4,5;4,7,8;5,8,9]] u) v w) = x u * x v * x w := by
    intro u v w
    fin_cases u <;> fin_cases v <;> fin_cases w <;> first
      | rfl
      | (simp [mon3,-mul_eq_mul_left_iff,-mul_eq_mul_right_iff]; done)
      | (simp [mon3,-mul_eq_mul_left_iff,-mul_eq_mul_right_iff]; ring)
  exact key _ _ _

theorem tie_eval (x y : Fin 3 → ℤ) (r : (Fin 2 → Fin 6) × (Fin 3 → Fin 6)) :
    ∑ a, ∑ b, mon2 x a * mon3 y b * tie r (a,b) =
      (Matrix.of fun t s => at_ (Fin.append (fun _ : Fin 2 => x) (fun _ : Fin 3 => y) t)
        (Fin.append r.1 r.2 t) s).det := by
  have s1 : ∑ a, ∑ b, mon2 x a * mon3 y b * tie r (a,b) =
      ∑ e, ∑ g, lev (Fin.append e g) * ((∑ a, mon2 x a * part typ2 r.1 a e) *
        ∑ b, mon3 y b * part typ3 r.2 b g) := by
    let f (a : Fin 6) (b : Fin 10) (e : Mid) (g : Fin 3 → Fin 5) : ℤ :=
      mon2 x a * mon3 y b * (part typ2 r.1 a e * (lev (Fin.append e g) * part typ3 r.2 b g))
    have c : ∑ a, ∑ b, ∑ e, ∑ g, f a b e g = ∑ e, ∑ g, ∑ a, ∑ b, f a b e g := by
      have := sum_comm (s := univ) (t := univ) (f := fun (p : Fin 6 × Fin 10)
        (q : Mid × (Fin 3 → Fin 5)) => f p.1 p.2 q.1 q.2)
      simpa only [Fintype.sum_prod_type] using this
    refine Eq.trans ?_ (c.trans ?_)
    · simp only [f,tie,left,right,mul_sum]
    · refine sum_congr rfl fun e _ => sum_congr rfl fun g _ => ?_
      rw [sum_mul_sum,mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      simp only [f]; ring
  rw [s1,← lev_sum]
  simp only [part_eval typ2 x _ (mon2_typ x),part_eval typ3 y _ (mon3_typ y)]
  rw [← (Fin.appendEquiv 2 3).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => sum_congr rfl fun g _ => ?_
  have := Fin.prod_univ_add (fun t : Fin (2+3) =>
    at_ (Fin.append (fun _ : Fin 2 => x) (fun _ : Fin 3 => y) t) (Fin.append r.1 r.2 t)
      (Fin.append e g t))
  refine congrArg _ (Eq.trans ?_ this.symm)
  simp [at_]

/-- Maximal minor of the pencil without row `s`. -/
def minor (x : Fin 3 → ℤ) (s : Fin 6) : ℤ := ((at_ x).submatrix s.succAbove id).det

/-- A determinant of five chosen rows is a fixed combination of the maximal minors. -/
theorem rows_minor (r : Fin 5 → Fin 6) : ∃ c : Fin 6 → ℤ, ∀ N : Matrix (Fin 6) (Fin 5) ℤ,
    (N.submatrix r id).det = ∑ s, c s * (N.submatrix s.succAbove id).det := by
  classical
  by_cases h : Function.Injective r
  · obtain ⟨s,hs⟩ : ∃ s, ∀ t, r t ≠ s := by
      by_contra q
      push Not at q
      have := Fintype.card_le_of_surjective r q
      simp at this
    choose q hq using fun t => Fin.exists_succAbove_eq (hs t)
    have iq : Function.Injective q := fun t u e => h (by rw [← hq t,← hq u,e])
    let σ := Equiv.ofBijective q (Finite.injective_iff_bijective.mp iq)
    refine ⟨Pi.single s (Equiv.Perm.sign σ : ℤ),fun N => ?_⟩
    have e : N.submatrix r id = (N.submatrix s.succAbove id).submatrix σ id := by
      ext t u
      simp [σ,hq t]
    rw [e,Matrix.det_permute,sum_eq_single s] <;> simp +contextual
  · refine ⟨0,fun N => ?_⟩
    simp only [Function.Injective] at h
    push Not at h
    obtain ⟨t,u,e,ne⟩ := h
    rw [Matrix.det_zero_of_row_eq ne (by ext v; simp [e])]
    simp

theorem tie_minor : ∃ c : (Fin 2 → Fin 6) × (Fin 3 → Fin 6) → Fin 6 → ℤ, ∀ r x,
    ∑ a, ∑ b, mon2 x a * mon3 x b * tie r (a,b) = ∑ s, c r s * minor x s := by
  choose c hc using rows_minor
  refine ⟨fun r => c (Fin.append r.1 r.2),fun r x => ?_⟩
  rw [tie_eval]
  have e : (Fin.append (fun _ : Fin 2 => x) (fun _ : Fin 3 => x)) = fun _ => x := by
    ext t; refine Fin.addCases (fun i => ?_) (fun i => ?_) t <;> simp
  rw [e]
  exact hc _ (at_ x)

end Theory.BellSigns.Entangled
