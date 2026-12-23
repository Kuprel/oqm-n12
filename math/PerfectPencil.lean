import math.EntangledAlgebra

/-!
# A pencil with fifteen kernel points

`pen` is a `6 × 5` matrix of linear forms in three variables with coefficients in `ℤ[i]` and
positive integer row weights `wg`. Its weighted Gram matrix is symmetric in the variables
(`pen_sym`), so the construction of `EntangledAlgebra` gives two operators `opX`, `opY` that are
equal to their partial transposes (`opX_ppt`, `opY_ppt`).

`link_kernel`: where the pencil has a kernel vector, `link opX opY` has the product vector of the
monomials of degree two and three in its kernel.
-/

namespace Theory.BellSigns.Perfect
open Finset Matrix Theory.BellSigns.Composition Entangled
open scoped BigOperators ComplexConjugate Kronecker ComplexOrder MatrixOrder
noncomputable section

/-! ## The pencil -/

/-- The pencil over the Gaussian integers: `M(x) = x₀ penz 0 + x₁ penz 1 + x₂ penz 2`. -/
def penz : Fin 3 → Matrix (Fin 6) (Fin 5) GaussianInt := ![
  !![0,1,0,0,0; 0,0,0,0,1; 0,0,1,0,0; 0,0,0,1,0; 6,0,0,0,0; 0,0,0,0,0],
  !![1,0,1,0,0; 1,0,0,1,0; 0,1,0,1,0; 0,0,1,0,1; 0,1,0,0,1; 0,⟨-4,3⟩,0,0,5],
  !![⟨0,1⟩,0,⟨0,-1⟩,0,0; ⟨0,-1⟩,0,0,⟨0,1⟩,0; 0,⟨0,1⟩,0,⟨0,-1⟩,0; 0,0,⟨0,1⟩,0,⟨0,-1⟩;
    0,⟨0,-1⟩,0,0,⟨0,1⟩; 0,⟨3,4⟩,0,0,⟨0,5⟩]]
/-- Row weights. -/
def wg : Fin 6 → ℕ := ![30,30,30,30,5,1]

theorem penz_sym : ∀ i j s t, ∑ r, (wg r : GaussianInt) * star (penz i r s) * penz j r t =
    ∑ r, (wg r : GaussianInt) * star (penz j r s) * penz i r t := by decide +kernel

def pen (i : Fin 3) (r : Fin 6) (s : Fin 5) : ℂ := GaussianInt.toComplex (penz i r s)

theorem pen_sym (i j : Fin 3) (s t : Fin 5) : ∑ r, (wg r : ℂ) * star (pen i r s) * pen j r t =
    ∑ r, (wg r : ℂ) * star (pen j r s) * pen i r t := by
  have := congrArg GaussianInt.toComplex (penz_sym i j s t)
  simp only [map_sum,map_mul,map_natCast,GaussianInt.toComplex_star] at this
  exact this

variable {k n : ℕ}
def wgs (r : Fin k → Fin 6) : ℕ := ∏ t, wg (r t)
def part (τ : (Fin k → Fin 3) → Fin n) (r : Fin k → Fin 6) (a : Fin n) (s : Fin k → Fin 5) : ℂ :=
  ∑ i, if τ i = a then ∏ t, pen (i t) (r t) (s t) else 0

theorem part_pair (τ : (Fin k → Fin 3) → Fin n) (a b : Fin n) (s s' : Fin k → Fin 5) :
    ∑ r, (wgs r:ℂ) * star (part τ r a s) * part τ r b s' =
    ∑ i, ∑ j, if τ i = a ∧ τ j = b then
      ∏ t, ∑ r, (wg r:ℂ) * star (pen (i t) r (s t)) * pen (j t) r (s' t) else 0 := by
  have e (i j : Fin k → Fin 3) :
      ∏ t, ∑ r, (wg r:ℂ) * star (pen (i t) r (s t)) * pen (j t) r (s' t) =
      ∑ r : Fin k → Fin 6,
        (wgs r:ℂ) * star (∏ t, pen (i t) (r t) (s t)) * ∏ t, pen (j t) (r t) (s' t) := by
    rw [Finset.prod_univ_sum]
    simp [wgs,Finset.prod_mul_distrib,Fintype.piFinset_univ]
  simp only [e,part,star_sum,mul_sum,sum_mul]
  rw [sum_comm]
  conv_lhs => enter [2,j]; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : τ i = a <;> by_cases h' : τ j = b <;> simp [h,h']

theorem part_sym (τ : (Fin k → Fin 3) → Fin n) (a b : Fin n) (s s' : Fin k → Fin 5) :
    ∑ r, (wgs r:ℂ) * star (part τ r a s) * part τ r b s' =
    ∑ r, (wgs r:ℂ) * star (part τ r b s) * part τ r a s' := by
  rw [part_pair,part_pair,sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [and_comm (a := τ j = a)]
  split_ifs
  · exact prod_congr rfl fun t _ => pen_sym _ _ _ _
  · rfl

theorem part_eval (τ : (Fin k → Fin 3) → Fin n) (x : Fin 3 → ℂ) (μ : Fin n → ℂ)
    (h : ∀ i, μ (τ i) = ∏ t, x (i t)) (r : Fin k → Fin 6) (s : Fin k → Fin 5) :
    ∑ a, μ a * part τ r a s = ∏ t, ∑ i, x i * pen i (r t) (s t) := by
  rw [Finset.prod_univ_sum]
  simp only [part,mul_sum,Fintype.piFinset_univ]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp [h,Finset.prod_mul_distrib]

/-! ## The two operators and their join -/

/-- Nonnegative combination of squares of row vectors. -/
def gram {ρ ν : Type} [Fintype ρ] (w : ρ → ℕ) (K : ρ → ν → ℂ) : Matrix ν ν ℂ :=
  fun x y => ∑ r, (w r:ℂ) * star (K r x) * K r y

theorem gram_psd {ρ ν : Type} [Fintype ρ] [Fintype ν] (w : ρ → ℕ) (K : ρ → ν → ℂ) :
    (gram w K).PosSemidef := by
  have e : gram w K = ∑ r, (w r:ℂ) • vecMulVec (star (K r)) (star (star (K r))) := by
    ext x y
    simp [gram,Matrix.sum_apply,vecMulVec_apply,mul_assoc]
  rw [e]
  exact posSemidef_sum _ fun r _ =>
    (posSemidef_vecMulVec_self_star _).smul (by exact_mod_cast Nat.zero_le _)

/-- A vector that every row annihilates is in the kernel. -/
theorem gram_kernel {ρ ν : Type} [Fintype ρ] [Fintype ν] (w : ρ → ℕ) (K : ρ → ν → ℂ) (v : ν → ℂ)
    (h : ∀ r, ∑ y, K r y * v y = 0) : gram w K *ᵥ v = 0 := by
  ext x
  simp only [Matrix.mulVec,dotProduct,gram,sum_mul,Pi.zero_apply]
  rw [sum_comm]
  refine sum_eq_zero fun r _ => ?_
  simp only [mul_assoc,← mul_sum]
  rw [h r]; ring

def left (r : Fin 2 → Fin 6) (x : Fin 6 × Mid) : ℂ := part typ2 r x.1 x.2
def right (r : Fin 3 → Fin 6) (x : Fin 10 × Mid) : ℂ :=
  ∑ g, (lev (Fin.append x.2 g) : ℂ) * part typ3 r x.1 g
def opX : Matrix (Fin 6 × Mid) (Fin 6 × Mid) ℂ := gram wgs left
def opY : Matrix (Fin 10 × Mid) (Fin 10 × Mid) ℂ := gram wgs right

theorem opX_ppt : PPT opX := by
  refine ⟨gram_psd _ _,?_⟩
  have : turn opX = opX := by
    ext x y
    exact part_sym typ2 _ _ _ _
  rw [this]; exact gram_psd _ _

theorem opY_ppt : PPT opY := by
  refine ⟨gram_psd _ _,?_⟩
  have key (a b : Fin 10) (e f : Mid) : ∑ r, (wgs r:ℂ) * star (right r (a,e)) * right r (b,f) =
      ∑ g, ∑ h, (lev (Fin.append e g) : ℂ) * lev (Fin.append f h) *
        ∑ r, (wgs r:ℂ) * star (part typ3 r a g) * part typ3 r b h := by
    simp only [right,star_sum,star_mul',mul_sum,sum_mul]
    rw [sum_comm]
    conv_lhs => enter [2,h]; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun g _ => sum_congr rfl fun h _ => sum_congr rfl fun r _ => ?_
    have : star ((lev (Fin.append e g) : ℤ) : ℂ) = lev (Fin.append e g) := by simp
    rw [this]; ring
  have : turn opY = opY := by
    ext x y
    simp only [turn,opY,gram]
    rw [key,key]
    exact sum_congr rfl fun g _ => sum_congr rfl fun h _ => by rw [part_sym typ3]
  rw [this]; exact gram_psd _ _

def tie (r : (Fin 2 → Fin 6) × (Fin 3 → Fin 6)) (x : Fin 6 × Fin 10) : ℂ :=
  ∑ e, left r.1 (x.1,e) * right r.2 (x.2,e)

theorem link_gram : link opX opY = gram (fun r : (Fin 2 → Fin 6) × (Fin 3 → Fin 6) =>
    wgs r.1 * wgs r.2) tie := by
  ext x y
  let F (p : Mid × Mid) (q : (Fin 2 → Fin 6) × (Fin 3 → Fin 6)) : ℂ :=
    ((wgs q.1:ℂ) * star (left q.1 (x.1,p.1)) * left q.1 (y.1,p.2)) *
      ((wgs q.2:ℂ) * star (right q.2 (x.2,p.1)) * right q.2 (y.2,p.2))
  have l : link opX opY x y = ∑ p, ∑ q, F p q := by
    simp only [link,opX,opY,gram,F,Fintype.sum_prod_type,sum_mul_sum]
  have r : gram (fun r : (Fin 2 → Fin 6) × (Fin 3 → Fin 6) => wgs r.1 * wgs r.2) tie x y =
      ∑ q, ∑ p, F p q := by
    refine sum_congr rfl fun q _ => ?_
    simp only [F,tie,Fintype.sum_prod_type,star_sum,star_mul']
    rw [mul_assoc,sum_mul_sum,mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun f _ => ?_
    push_cast; ring
  rw [l,r,sum_comm]

/-! ## Values of the join at two points -/

/-- Value of the pencil. -/
def at_ (x : Fin 3 → ℂ) : Matrix (Fin 6) (Fin 5) ℂ := Matrix.of fun r s => ∑ i, x i * pen i r s

theorem mon2_typ (x : Fin 3 → ℂ) (i : Fin 2 → Fin 3) : mon2 x (typ2 i) = ∏ t, x (i t) := by
  rw [Fin.prod_univ_two]
  have key : ∀ u v : Fin 3, mon2 x (!![(0:Fin 6),1,2;1,3,4;2,4,5] u v) = x u * x v := by
    intro u v
    fin_cases u <;> fin_cases v <;> first | rfl | exact mul_comm _ _
  exact key _ _

theorem mon3_typ (x : Fin 3 → ℂ) (i : Fin 3 → Fin 3) : mon3 x (typ3 i) = ∏ t, x (i t) := by
  rw [Fin.prod_univ_three]
  have key : ∀ u v w : Fin 3, mon3 x ((![!![(0:Fin 10),1,2;1,3,4;2,4,5],!![1,3,4;3,6,7;4,7,8],
      !![2,4,5;4,7,8;5,8,9]] u) v w) = x u * x v * x w := by
    intro u v w
    fin_cases u <;> fin_cases v <;> fin_cases w <;> first
      | rfl
      | (simp [mon3,-mul_eq_mul_left_iff,-mul_eq_mul_right_iff]; done)
      | (simp [mon3,-mul_eq_mul_left_iff,-mul_eq_mul_right_iff]; ring)
  exact key _ _ _

theorem lev_sum (N : Matrix (Fin 5) (Fin 5) ℂ) : ∑ s, (lev s : ℂ) * ∏ t, N t (s t) = N.det := by
  have e (s : Fin 5 → Fin 5) : (lev s : ℂ) =
      (Matrix.of fun t u => if s t = u then (1:ℂ) else 0).det := by
    rw [lev,Int.cast_det]
    congr 1
    ext t u; simp [Matrix.map_apply,apply_ite]
  simp only [e]
  exact det_words N

theorem tie_eval (x y : Fin 3 → ℂ) (r : (Fin 2 → Fin 6) × (Fin 3 → Fin 6)) :
    ∑ a, ∑ b, mon2 x a * mon3 y b * tie r (a,b) =
      (Matrix.of fun t s => at_ (Fin.append (fun _ : Fin 2 => x) (fun _ : Fin 3 => y) t)
        (Fin.append r.1 r.2 t) s).det := by
  have s1 : ∑ a, ∑ b, mon2 x a * mon3 y b * tie r (a,b) =
      ∑ e, ∑ g, (lev (Fin.append e g) : ℂ) * ((∑ a, mon2 x a * part typ2 r.1 a e) *
        ∑ b, mon3 y b * part typ3 r.2 b g) := by
    let f (a : Fin 6) (b : Fin 10) (e : Mid) (g : Fin 3 → Fin 5) : ℂ :=
      mon2 x a * mon3 y b * (part typ2 r.1 a e * ((lev (Fin.append e g) : ℂ) * part typ3 r.2 b g))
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

/-- Where the pencil has a kernel, the join has a product vector in its kernel. -/
theorem link_kernel {x : Fin 3 → ℂ} {z : Fin 5 → ℂ} (hz : z ≠ 0) (h : at_ x *ᵥ z = 0) :
    link opX opY *ᵥ (fun p => mon2 x p.1 * mon3 x p.2) = 0 := by
  rw [link_gram]
  refine gram_kernel _ _ _ fun r => ?_
  have e := tie_eval x x r
  rw [show (Fin.append (fun _ : Fin 2 => x) (fun _ : Fin 3 => x)) = fun _ => x by
    ext t; refine Fin.addCases (fun i => ?_) (fun i => ?_) t <;> simp] at e
  rw [Matrix.exists_mulVec_eq_zero_iff.mp ⟨z,hz,?_⟩] at e
  · rw [← e,Fintype.sum_prod_type]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => mul_comm _ _
  · ext t
    exact congrFun h (Fin.append r.1 r.2 t)

end
end Theory.BellSigns.Perfect
