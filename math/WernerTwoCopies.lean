import math.DistillationGain

/-!
# Two copies of a Werner state: a sharp bound for filtered realignment

Section 9 of the note: the sharp two-copy bound for Werner states, and the one-copy threshold
as the case of a trivial second copy.

Notation. `a i k` is the column of Alice's filter at `|i⟩|k⟩` (first copy, second copy), and
`b` is the same for Bob. `twoCopy a b α β` is the realigned filtered operator of
`(1 - αF₁)(1 - βF₂)`. A trace norm never appears: `‖M‖₁ ≤ t` is stated as
`‖pairing T M‖ ≤ t` for every contraction `T`, the form used by `Gain`.
For `P = A†A`, `∑ h, mass (flat a h)` is `tr P` and `size (corr (flat a) (flat a))` is the
Hilbert-Schmidt norm of `P`.

Main results:
* `singlet_bound`: a singlet on one copy and the identity on the other;
* `two_copy_gap`, `two_copy_gap_same`: the two-copy bound, with its margin;
* `two_copy_sharp`: the margin is attained;
* `werner_not_gainAt`: `Gain` fails on one and two copies of a Werner state with `α ≤ 1/2`;
* `werner_gainAt_one_iff`: on one copy the threshold is exactly `1/2`;
* `werner_not_distillableAt`: these states are not two-copy distillable;
* `entangled_without_gain`: they are entangled for `α > 1/d`.
-/

namespace Theory.BellSigns.TwoCopy
open Finset Matrix UnsolvedTargets
open scoped BigOperators ComplexConjugate Kronecker ComplexOrder MatrixOrder

noncomputable section Sectors

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

/-! ## Inner products of two-replica vectors -/

def ip (x y : I → ℂ) : ℂ := ∑ p, conj (x p) * y p

theorem ip_self (x : I → ℂ) : ip x x = (mass x : ℂ) := by
  simp only [ip,mass,Complex.ofReal_sum,Complex.ofReal_pow,← Complex.conj_mul']

theorem ip_conj (x y : I → ℂ) : conj (ip x y) = ip y x := by
  simp only [ip,map_sum,map_mul,Complex.conj_conj]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem ip_add_left (x y z : I → ℂ) : ip (x+y) z = ip x z + ip y z := by
  simp only [ip,Pi.add_apply,map_add,add_mul,sum_add_distrib]

theorem ip_add_right (x y z : I → ℂ) : ip x (y+z) = ip x y + ip x z := by
  simp only [ip,Pi.add_apply,mul_add,sum_add_distrib]

theorem ip_sub_left (x y z : I → ℂ) : ip (x-y) z = ip x z - ip y z := by
  simp only [ip,Pi.sub_apply,map_sub,sub_mul,sum_sub_distrib]

theorem ip_sub_right (x y z : I → ℂ) : ip x (y-z) = ip x y - ip x z := by
  simp only [ip,Pi.sub_apply,mul_sub,sum_sub_distrib]

def tens (x : I → ℂ) (y : J → ℂ) (p : I × J) : ℂ := x p.1 * y p.2

theorem ip_tens (x z : I → ℂ) (y w : J → ℂ) :
    ip (tens x y) (tens z w) = ip x z * ip y w := by
  simp only [ip,tens,map_mul,Fintype.sum_prod_type,sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def corr (a b : L → I → ℂ) (p : I × I) : ℂ := ∑ k, a k p.1 * conj (b k p.2)

theorem mass_corr (a b : L → I → ℂ) :
    (mass (corr a b) : ℂ) = ∑ k, ∑ l, ip (a k) (a l) * ip (b l) (b k) := by
  rw [← ip_self]
  simp only [ip,corr,Fintype.sum_prod_type,map_sum,map_mul,Complex.conj_conj,sum_mul_sum]
  simp only [sum_comm (s := (univ : Finset I)) (t := (univ : Finset L))]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem mass_corr_symm (a b : L → I → ℂ) : mass (corr a b) = mass (corr b a) := by
  apply Complex.ofReal_injective
  rw [mass_corr,mass_corr,sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

/-! ## The two sectors of the antisymmetric square -/

/-- Antisymmetric in the second register. -/
def wedge (a b : L → I → ℂ) (k l : L) : I × I → ℂ := tens (a k) (b l) - tens (a l) (b k)

/-- Antisymmetric in the first register, symmetric in the second. -/
def swing (a b : L → I → ℂ) (k l : L) : I × I → ℂ :=
  tens (a k) (b l) - tens (b k) (a l) + tens (a l) (b k) - tens (b l) (a k)

/-- Weight of the antisymmetric square of a filter on `Λ² ⊗ S²`. -/
def weight (a b : L → I → ℂ) : ℝ := (1/8) * ∑ k, ∑ l, mass (swing a b k l)

theorem weight_nonneg (a b : L → I → ℂ) : 0 ≤ weight a b := by
  unfold weight
  exact mul_nonneg (by norm_num) (sum_nonneg fun k _ => sum_nonneg fun l _ => mass_nonneg _)

theorem corr_diag (a : L → I → ℂ) :
    mass (corr a a) + (1/2) * ∑ k, ∑ l, mass (wedge a a k l) = (∑ k, mass (a k))^2 := by
  apply Complex.ofReal_injective
  push_cast
  rw [mass_corr]
  simp only [← ip_self,wedge,ip_sub_left,ip_sub_right,ip_tens]
  rw [mul_sum,← sum_add_distrib,sq,sum_mul_sum]
  simp only [mul_sum]
  simp only [← sum_add_distrib]
  have h (f g : L → L → ℂ) (h : ∀ k l, f k l + f l k = g k l + g l k) :
      ∑ k, ∑ l, f k l = ∑ k, ∑ l, g k l := by
    have e (f : L → L → ℂ) : 2 * ∑ k, ∑ l, f k l = ∑ k, ∑ l, (f k l + f l k) := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun k l => f l k)]
      ring
    have := (e f).trans ((sum_congr rfl fun k _ => sum_congr rfl fun l _ => h k l).trans (e g).symm)
    exact mul_left_cancel₀ two_ne_zero this
  exact h _ _ fun k l => by ring

theorem corr_cross (a b : L → I → ℂ) (h : ∑ k, ip (a k) (b k) = 0) :
    mass (corr a b) + (1/8) * ∑ k, ∑ l, mass (wedge a b k l + wedge b a k l) = weight a b := by
  have h' : ∑ k, ip (b k) (a k) = 0 := by
    simpa only [map_sum,ip_conj,map_zero] using congrArg conj h
  have z : ∑ k, ∑ l, ip (a k) (b k) * ip (b l) (a l) = 0 := by
    rw [← sum_mul_sum,h,zero_mul]
  have z' : ∑ k, ∑ l, ip (b k) (a k) * ip (a l) (b l) = 0 := by
    rw [← sum_mul_sum,h',zero_mul]
  have s : ∑ k, ∑ l, ip (a k) (a l) * ip (b l) (b k)
      = ∑ k, ∑ l, ip (a l) (a k) * ip (b k) (b l) := sum_comm
  apply Complex.ofReal_injective
  unfold weight
  push_cast
  rw [mass_corr]
  simp only [← ip_self,wedge,swing,ip_sub_left,ip_sub_right,ip_add_left,ip_add_right,ip_tens]
  rw [← sub_eq_zero]
  have e : (∑ k, ∑ l, ip (a k) (a l) * ip (b l) (b k)) =
      (1/2) * ∑ k, ∑ l, (ip (a k) (a l) * ip (b l) (b k) + ip (a l) (a k) * ip (b k) (b l))
      - (1/2) * ∑ k, ∑ l, ip (a k) (b k) * ip (b l) (a l)
      - (1/2) * ∑ k, ∑ l, ip (b k) (a k) * ip (a l) (b l) := by
    simp only [z,z',sum_add_distrib]
    rw [← s]
    ring
  rw [e]
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_eq_zero fun k _ => sum_eq_zero fun l _ => by ring

end Sectors

noncomputable section Lemma

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

theorem ip_smul_left (c : ℂ) (x y : I → ℂ) : ip (c•x) y = conj c * ip x y := by
  simp only [ip,Pi.smul_apply,smul_eq_mul,map_mul,mul_sum,mul_assoc]

theorem ip_smul_right (c : ℂ) (x y : I → ℂ) : ip x (c•y) = c * ip x y := by
  simp only [ip,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem zero_of_ip_self {x : I → ℂ} (h : ip x x = 0) : x = 0 := by
  rw [ip_self,Complex.ofReal_eq_zero] at h
  funext i
  have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖x i‖).mp h i (mem_univ i)
  simpa using this

/-- A binary quadratic form over `ℂ` has a nontrivial zero. -/
theorem quadratic_zero (r s t : ℂ) : ∃ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧ r*x^2 + s*x*y + t*y^2 = 0 := by
  by_cases h : r = 0
  · exact ⟨1,0,Or.inl one_ne_zero,by simp [h]⟩
  · obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (s^2 - 4*r*t) (n := 2) (by norm_num)
    refine ⟨(-s+d)/(2*r),1,Or.inr one_ne_zero,?_⟩
    field_simp
    linear_combination hd

/-- Two positive forms on `ℂ²`, given by Gram matrices, are diagonal in a common basis. -/
theorem common_basis {S R : Type} [Fintype S] [Fintype R] (a a' : S → ℂ) (b b' : R → ℂ) :
    ∃ x y z w : ℂ, x*w - y*z ≠ 0 ∧ ip (x•a + y•a') (z•a + w•a') = 0 ∧
      ip (x•b + y•b') (z•b + w•b') = 0 := by
  obtain ⟨X,Y,hXY,hq⟩ := quadratic_zero (ip a a * ip b b' - ip a a' * ip b b)
    (ip a a * ip b' b' + ip a' a * ip b b' - ip a a' * ip b' b - ip a' a' * ip b b)
    (ip a' a * ip b' b' - ip a' a' * ip b' b)
  let x := conj X
  let y := conj Y
  let u := x•a + y•a'
  let v := x•b + y•b'
  have par : ip u a * ip v b' - ip u a' * ip v b = 0 := by
    simp only [u,v,x,y,ip_add_left,ip_smul_left,Complex.conj_conj]
    linear_combination hq
  have eu (z w : ℂ) : ip u (z•a + w•a') = z * ip u a + w * ip u a' := by
    simp only [ip_add_right,ip_smul_right]
  have ev (z w : ℂ) : ip v (z•b + w•b') = z * ip v b + w * ip v b' := by
    simp only [ip_add_right,ip_smul_right]
  by_cases hv : v = 0
  · by_cases hu : u = 0
    · refine ⟨x,y,-Y,X,?_,?_,?_⟩
      · intro h
        have : ((‖X‖^2 + ‖Y‖^2 : ℝ) : ℂ) = 0 := by
          push_cast
          rw [← Complex.conj_mul',← Complex.conj_mul']
          linear_combination h
        have h0 : ‖X‖^2 + ‖Y‖^2 = 0 := by exact_mod_cast this
        have h1 : ‖X‖ = 0 := by nlinarith [sq_nonneg ‖X‖,sq_nonneg ‖Y‖]
        have h2 : ‖Y‖ = 0 := by nlinarith [sq_nonneg ‖X‖,sq_nonneg ‖Y‖]
        rcases hXY with h | h
        · exact h (norm_eq_zero.mp h1)
        · exact h (norm_eq_zero.mp h2)
      · change ip u _ = 0
        simp [hu,ip]
      · change ip v _ = 0
        simp [hv,ip]
    · refine ⟨x,y,ip u a',-ip u a,?_,?_,?_⟩
      · intro h
        apply hu
        apply zero_of_ip_self
        rw [show ip u u = x * ip u a + y * ip u a' from eu x y]
        linear_combination -h
      · change ip u _ = 0
        rw [eu]; ring
      · change ip v _ = 0
        simp [hv,ip]
  · refine ⟨x,y,ip v b',-ip v b,?_,?_,?_⟩
    · intro h
      apply hv
      apply zero_of_ip_self
      rw [show ip v v = x * ip v b + y * ip v b' from ev x y]
      linear_combination -h
    · change ip u _ = 0
      rw [eu]; linear_combination par
    · change ip v _ = 0
      rw [ev]; ring

/-- Weight on `Λ²` of the second register, both first-register indices equal. -/
def twin (a : L → I → ℂ) : ℝ := (1/2) * ∑ k, ∑ l, mass (wedge a a k l)

/-- Weight on the symmetric off-diagonal vector of the first register times `Λ²`. -/
def tie (a b : L → I → ℂ) : ℝ := (1/8) * ∑ k, ∑ l, mass (wedge a b k l + wedge b a k l)

theorem twin_nonneg (a : L → I → ℂ) : 0 ≤ twin a :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mass_nonneg _)

theorem tie_nonneg (a b : L → I → ℂ) : 0 ≤ tie a b :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mass_nonneg _)

/-- The filtered singlet on the first copy, times the basis vector `k,l` on the second. -/
def singlet (a a' : L → I → ℂ) (b b' : L → J → ℂ) (k l : L) (p : I) (q : J) : ℂ :=
  a k p * b' l q - a' k p * b l q

/-- `S²J ⊗ |w⟩⟨w|` between the two filters, `w` the antisymmetric vector of `k,l`. -/
def bridge (a a' : L → I → ℂ) (b b' : L → J → ℂ) (k l : L) (p : I × I) (q : J × J) : ℂ :=
  (1/2) * (wedge a a k l p * wedge b' b' k l q + wedge a' a' k l p * wedge b b k l q
    - (1/2) * ((wedge a a' k l + wedge a' a k l) p * (wedge b b' k l + wedge b' b k l) q))

theorem sqrt_pair {p q x y u v : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : x + u = p) (h' : y + v = q) :
    √x*√y + √u*√v ≤ √p*√q := by
  rw [← Real.sqrt_mul hp]
  apply Real.le_sqrt_of_sq_le
  subst h h'
  have h1 := Real.sq_sqrt hx
  have h2 := Real.sq_sqrt hy
  have h3 := Real.sq_sqrt hu
  have h4 := Real.sq_sqrt hv
  nlinarith [sq_nonneg (√x*√v - √u*√y)]

theorem singlet_mass (a a' : L → I → ℂ) (b b' : L → J → ℂ) (h : ∑ k, ip (a k) (a' k) = 0) :
    ∑ k, ∑ l, ∑ p, ∑ q, ‖singlet a a' b b' k l p q‖^2 =
      (∑ k, mass (a k)) * (∑ l, mass (b' l)) + (∑ k, mass (a' k)) * (∑ l, mass (b l)) := by
  have h' : ∑ k, ip (a' k) (a k) = 0 := by
    simpa only [map_sum,ip_conj,map_zero] using congrArg conj h
  have e (k l : L) : ((∑ p, ∑ q, ‖singlet a a' b b' k l p q‖^2 : ℝ) : ℂ) =
      ip (a k) (a k) * ip (b' l) (b' l) + ip (a' k) (a' k) * ip (b l) (b l)
      - ip (a k) (a' k) * ip (b' l) (b l) - ip (a' k) (a k) * ip (b l) (b' l) := by
    have : ∑ p, ∑ q, ‖singlet a a' b b' k l p q‖^2 =
        mass (tens (a k) (b' l) - tens (a' k) (b l)) := by
      simp only [mass,Fintype.sum_prod_type,Pi.sub_apply,tens,singlet]
    rw [this,← ip_self]
    simp only [ip_sub_left,ip_sub_right,ip_tens]
    ring
  have s : ((∑ k, ∑ l, ∑ p, ∑ q, ‖singlet a a' b b' k l p q‖^2 : ℝ) : ℂ) =
      ∑ k, ∑ l, ((∑ p, ∑ q, ‖singlet a a' b b' k l p q‖^2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact sum_congr rfl fun _ _ => Complex.ofReal_sum _ _
  apply Complex.ofReal_injective
  rw [s]
  simp only [e]
  simp only [sum_add_distrib,sum_sub_distrib,← sum_mul_sum,h,h',zero_mul,sub_zero]
  simp only [ip_self]
  push_cast
  rfl

omit [Fintype I] [Fintype J] in
theorem singlet_ray (a a' : L → I → ℂ) (b b' : L → J → ℂ) :
    (fun p q => ∑ k, ∑ l, singlet a a' b b' k l p.1 q.1 * conj (singlet a a' b b' k l p.2 q.2)) =
    fun p q => ∑ i : Fin 4, (![corr a a,corr a' a',-corr a a',-corr a' a] i p) *
      (![corr b' b',corr b b,corr b' b,corr b b'] i q) := by
  funext p q
  simp only [Fin.sum_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
    corr,Pi.neg_apply,neg_mul,sum_mul_sum,singlet,map_sub,map_mul]
  simp only [← sum_add_distrib,← sum_neg_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- `singlet_bound` when both marginal forms are diagonal. -/
theorem singlet_bound_diag (a a' : L → I → ℂ) (b b' : L → J → ℂ)
    (ha : ∑ k, ip (a k) (a' k) = 0) (hb : ∑ k, ip (b k) (b' k) = 0)
    {T : I × I → J × J → ℂ} (hT : Contractive T)
    {V : L → L → I × I → J × J → ℂ} (hV : ∀ k l, Contractive (V k l)) :
    ‖pairing T (fun p q => ∑ k, ∑ l,
        singlet a a' b b' k l p.1 q.1 * conj (singlet a a' b b' k l p.2 q.2))‖
      + ∑ k, ∑ l, ‖pairing (V k l) (bridge a a' b b' k l)‖ ≤
    ∑ k, ∑ l, ∑ p, ∑ q, ‖singlet a a' b b' k l p q‖^2
      + 2 * (√(weight a a') * √(weight b b')) := by
  have mneg (x : I × I → ℂ) : size (-x) = size x := by simp [size,mass]
  have first : ‖pairing T (fun p q => ∑ k, ∑ l,
        singlet a a' b b' k l p.1 q.1 * conj (singlet a a' b b' k l p.2 q.2))‖ ≤
      size (corr a a) * size (corr b' b') + size (corr a' a') * size (corr b b)
        + 2 * (size (corr a a') * size (corr b b')) := by
    have sa : size (corr a' a) = size (corr a a') := by simp only [size,mass_corr_symm a' a]
    have sb : size (corr b' b) = size (corr b b') := by simp only [size,mass_corr_symm b' b]
    have ps (M : Fin 4 → I × I → J × J → ℂ) :
        pairing T (fun i j => ∑ s, M s i j) = ∑ s, pairing T (M s) := by
      simp only [pairing,mul_sum]
      rw [sum_comm (s := (univ : Finset (Fin 4)))]
      exact sum_congr rfl fun _ _ => sum_comm
    rw [singlet_ray,ps]
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum fun i _ => hT.bilinear _ _).trans ?_
    simp only [Fin.sum_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,mneg]
    rw [sa,sb]
    linarith
  have cs (f : L → L → I × I → ℂ) (g : L → L → J × J → ℂ) :
      ∑ k, ∑ l, size (f k l) * size (g k l) ≤
        √(∑ k, ∑ l, mass (f k l)) * √(∑ k, ∑ l, mass (g k l)) := by
    have := Real.sum_sqrt_mul_sqrt_le (univ : Finset (L × L))
      (f := fun x => mass (f x.1 x.2)) (g := fun x => mass (g x.1 x.2))
      (fun _ => mass_nonneg _) (fun _ => mass_nonneg _)
    simpa only [Fintype.sum_prod_type,size] using this
  have second : ∑ k, ∑ l, ‖pairing (V k l) (bridge a a' b b' k l)‖ ≤
      √(twin a) * √(twin b') + √(twin a') * √(twin b) + 2 * (√(tie a a') * √(tie b b')) := by
    have one (k l : L) : ‖pairing (V k l) (bridge a a' b b' k l)‖ ≤
        (1/2) * (size (wedge a a k l) * size (wedge b' b' k l))
        + (1/2) * (size (wedge a' a' k l) * size (wedge b b k l))
        + (1/4) * (size (wedge a a' k l + wedge a' a k l) *
            size (wedge b b' k l + wedge b' b k l)) := by
      have e : pairing (V k l) (bridge a a' b b' k l) =
          (1/2) * pairing (V k l) (fun p q => wedge a a k l p * wedge b' b' k l q)
          + (1/2) * pairing (V k l) (fun p q => wedge a' a' k l p * wedge b b k l q)
          - (1/4) * pairing (V k l) (fun p q => (wedge a a' k l + wedge a' a k l) p *
            (wedge b b' k l + wedge b' b k l) q) := by
        simp only [pairing,bridge,mul_sum,← sum_add_distrib,← sum_sub_distrib]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      have h1 := (hV k l).bilinear (wedge a a k l) (wedge b' b' k l)
      have h2 := (hV k l).bilinear (wedge a' a' k l) (wedge b b k l)
      have h3 := (hV k l).bilinear (wedge a a' k l + wedge a' a k l) (wedge b b' k l + wedge b' b k l)
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      refine add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_
      · rw [norm_mul,show ‖(1/2:ℂ)‖ = 1/2 by norm_num]
        exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      · rw [norm_mul,show ‖(1/2:ℂ)‖ = 1/2 by norm_num]
        exact mul_le_mul_of_nonneg_left h2 (by norm_num)
      · rw [norm_mul,show ‖(1/4:ℂ)‖ = 1/4 by norm_num]
        exact mul_le_mul_of_nonneg_left h3 (by norm_num)
    refine (sum_le_sum fun k _ => sum_le_sum fun l _ => one k l).trans ?_
    simp only [sum_add_distrib,← mul_sum]
    have c1 := cs (fun k l => wedge a a k l) (fun k l => wedge b' b' k l)
    have c2 := cs (fun k l => wedge a' a' k l) (fun k l => wedge b b k l)
    have c3 := cs (fun k l => wedge a a' k l + wedge a' a k l) (fun k l => wedge b b' k l + wedge b' b k l)
    have half (x y : ℝ) (hx : 0 ≤ x) : √((1/2)*x) * √((1/2)*y) = (1/2) * (√x*√y) := by
      rw [Real.sqrt_mul (by norm_num),Real.sqrt_mul (by norm_num)]
      have : √(1/2:ℝ) * √(1/2) = 1/2 := Real.mul_self_sqrt (by norm_num)
      linear_combination (√x*√y) * this
    have eighth (x y : ℝ) (hx : 0 ≤ x) : √((1/8)*x) * √((1/8)*y) = (1/8) * (√x*√y) := by
      rw [Real.sqrt_mul (by norm_num),Real.sqrt_mul (by norm_num)]
      have : √(1/8:ℝ) * √(1/8) = 1/8 := Real.mul_self_sqrt (by norm_num)
      linear_combination (√x*√y) * this
    unfold twin tie
    rw [half _ _ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mass_nonneg _),
      half _ _ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mass_nonneg _),
      eighth _ _ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mass_nonneg _)]
    linarith
  have sm {A : Type} [Fintype A] (x : L → A → ℂ) : 0 ≤ ∑ k, mass (x k) :=
    sum_nonneg fun _ _ => mass_nonneg _
  have p1 := sqrt_pair (sq_nonneg _) (sq_nonneg _) (mass_nonneg _) (mass_nonneg _) (twin_nonneg a)
    (twin_nonneg b') (corr_diag a) (corr_diag b')
  have p2 := sqrt_pair (sq_nonneg _) (sq_nonneg _) (mass_nonneg _) (mass_nonneg _) (twin_nonneg a')
    (twin_nonneg b) (corr_diag a') (corr_diag b)
  have p3 := sqrt_pair (weight_nonneg _ _) (weight_nonneg _ _) (mass_nonneg _) (mass_nonneg _)
    (tie_nonneg a a') (tie_nonneg b b') (corr_cross a a' ha) (corr_cross b b' hb)
  rw [Real.sqrt_sq (sm a),Real.sqrt_sq (sm b')] at p1
  rw [Real.sqrt_sq (sm a'),Real.sqrt_sq (sm b)] at p2
  rw [singlet_mass a a' b b' ha]
  unfold size at first
  linarith

theorem mass_smul (c : ℂ) (x : I → ℂ) : mass (c•x) = ‖c‖^2 * mass x := by
  simp only [mass,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,mul_sum]

/-- The bound for a singlet on one copy and the identity on the other. -/
theorem singlet_bound (a a' : L → I → ℂ) (b b' : L → J → ℂ)
    {T : I × I → J × J → ℂ} (hT : Contractive T)
    {V : L → L → I × I → J × J → ℂ} (hV : ∀ k l, Contractive (V k l)) :
    ‖pairing T (fun p q => ∑ k, ∑ l,
        singlet a a' b b' k l p.1 q.1 * conj (singlet a a' b b' k l p.2 q.2))‖
      + ∑ k, ∑ l, ‖pairing (V k l) (bridge a a' b b' k l)‖ ≤
    ∑ k, ∑ l, ∑ p, ∑ q, ‖singlet a a' b b' k l p q‖^2
      + 2 * (√(weight a a') * √(weight b b')) := by
  obtain ⟨x,y,z,w,hd,h1,h2⟩ := common_basis (fun s : L × I => a s.1 s.2) (fun s => a' s.1 s.2)
    (fun s : L × J => b s.1 s.2) (fun s => b' s.1 s.2)
  let d := x*w - y*z
  let a1 : L → I → ℂ := fun k => x•a k + y•a' k
  let a2 : L → I → ℂ := fun k => z•a k + w•a' k
  let b1 : L → J → ℂ := fun k => x•b k + y•b' k
  let b2 : L → J → ℂ := fun k => z•b k + w•b' k
  have ha : ∑ k, ip (a1 k) (a2 k) = 0 := by
    rw [ip,Fintype.sum_prod_type] at h1
    exact h1
  have hb : ∑ k, ip (b1 k) (b2 k) = 0 := by
    rw [ip,Fintype.sum_prod_type] at h2
    exact h2
  have es (k l : L) (p : I) (q : J) : singlet a1 a2 b1 b2 k l p q = d * singlet a a' b b' k l p q := by
    simp only [singlet,a1,a2,b1,b2,Pi.add_apply,Pi.smul_apply,smul_eq_mul,d]
    ring
  have eb (k l : L) : pairing (V k l) (bridge a1 a2 b1 b2 k l) =
      d^2 * pairing (V k l) (bridge a a' b b' k l) := by
    simp only [pairing,mul_sum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    simp only [bridge,wedge,tens,a1,a2,b1,b2,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,d]
    ring
  have ew {A : Type} [Fintype A] (c c' : L → A → ℂ) :
      weight (fun k => x•c k + y•c' k) (fun k => z•c k + w•c' k) = ‖d‖^2 * weight c c' := by
    have (k l : L) : swing (fun k => x•c k + y•c' k) (fun k => z•c k + w•c' k) k l =
        d • swing c c' k l := by
      funext p
      simp only [swing,tens,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,d]
      ring
    simp only [weight,this,mass_smul,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have ep : pairing T (fun p q => ∑ k, ∑ l,
        singlet a1 a2 b1 b2 k l p.1 q.1 * conj (singlet a1 a2 b1 b2 k l p.2 q.2)) =
      (‖d‖^2 : ℝ) * pairing T (fun p q => ∑ k, ∑ l,
        singlet a a' b b' k l p.1 q.1 * conj (singlet a a' b b' k l p.2 q.2)) := by
    rw [Complex.ofReal_pow,← Complex.conj_mul']
    simp only [pairing,mul_sum,es,map_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by ring
  have hdn : 0 < ‖d‖^2 := by
    have : 0 < ‖d‖ := norm_pos_iff.mpr hd
    positivity
  have main := singlet_bound_diag a1 a2 b1 b2 ha hb hT hV
  rw [ep,ew,ew,Real.sqrt_mul hdn.le,Real.sqrt_mul hdn.le,Real.sqrt_sq (norm_nonneg d)] at main
  simp only [eb,es,norm_mul,norm_pow,mul_pow,← mul_sum,Complex.norm_real,norm_norm] at main
  refine le_of_mul_le_mul_left ?_ hdn
  linarith

end Lemma

noncomputable section Polar

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

/-- The realigned rank-one operator `|X⟩⟨X|`. -/
def ray (X : I → J → ℂ) (p : I × I) (q : J × J) : ℂ := X p.1 q.1 * conj (X p.2 q.2)

/-- `X ⊗ X` minus its partial swap, that is, twice the antisymmetric square of `X`. -/
def minors (X : I → J → ℂ) (p : I × I) (q : J × J) : ℂ :=
  X p.1 q.1 * X p.2 q.2 - X p.1 q.2 * X p.2 q.1

theorem pairing_sum {S : Type} [Fintype S] (T : I → J → ℂ) (M : S → I → J → ℂ) :
    pairing T (fun i j => ∑ s, M s i j) = ∑ s, pairing T (M s) := by
  simp only [pairing,mul_sum]
  rw [sum_comm (s := (univ : Finset S))]
  exact sum_congr rfl fun _ _ => sum_comm

/-- Polar decomposition in the form needed here. One contraction `W`, depending on `X`
only, bounds every realignment test of `|X⟩⟨X|`. -/
theorem polar (X : I → J → ℂ) : ∃ W : I → J → ℂ, Contractive W ∧
    ∀ T : I × I → J × J → ℂ, Contractive T →
      ‖pairing T (ray X)‖ ≤ ∑ i, ∑ j, ‖X i j‖^2 + ‖pairing (product W W) (minors X)‖ := by
  classical
  let M : Matrix I J ℂ := Matrix.of X
  have hH : (Mᴴ * M).PosSemidef := posSemidef_conjTranspose_mul_self M
  let V : Matrix J J ℂ := hH.isHermitian.eigenvectorUnitary
  let lam := hH.isHermitian.eigenvalues
  have hl (r : J) : 0 ≤ lam r := hH.eigenvalues_nonneg r
  have hV : Vᴴ * V = 1 := Unitary.coe_star_mul_self hH.isHermitian.eigenvectorUnitary
  have hV' : V * Vᴴ = 1 := Unitary.coe_mul_star_self hH.isHermitian.eigenvectorUnitary
  have hs : Mᴴ * M = V * diagonal (fun r => (lam r : ℂ)) * Vᴴ := by
    have := hH.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  let Y : Matrix I J ℂ := M * V
  have hY : Yᴴ * Y = diagonal (fun r => (lam r : ℂ)) := by
    have : Yᴴ * Y = Vᴴ * (Mᴴ * M) * V := by simp only [Y,conjTranspose_mul,Matrix.mul_assoc]
    rw [this,hs]
    simp only [Matrix.mul_assoc,hV,Matrix.mul_one]
    rw [← Matrix.mul_assoc,hV,Matrix.one_mul]
  have hX : M = Y * Vᴴ := by simp only [Y,Matrix.mul_assoc,hV',Matrix.mul_one]
  let s : J → ℝ := fun r => Real.sqrt (lam r)
  let S' : Matrix J J ℂ := diagonal fun r => ((s r)⁻¹ : ℂ)
  let O : Matrix I J ℂ := Y * S' * Vᴴ
  let H : Matrix J J ℂ := V * diagonal (fun r => (s r : ℂ)) * Vᴴ
  have ss (r : J) : ((s r : ℂ))^2 = lam r := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (hl r)]
  have hS' : S'ᴴ = S' := by
    simp only [S',diagonal_conjTranspose]
    congr 1
    funext r
    simp
  have hOX : Oᴴ * M = H := by
    calc Oᴴ * M = V * (S' * (Yᴴ * Y)) * Vᴴ := by
          rw [hX]
          simp only [O,conjTranspose_mul,conjTranspose_conjTranspose,hS',Matrix.mul_assoc]
      _ = H := by
          rw [hY]
          simp only [S',H,diagonal_mul_diagonal]
          congr 3
          funext r
          rw [← ss]
          by_cases h : (s r : ℂ) = 0
          · simp [h]
          · field_simp
  have hOO : Oᴴ * O = V * diagonal (fun r => if lam r = 0 then (0:ℂ) else 1) * Vᴴ := by
    calc Oᴴ * O = V * (S' * (Yᴴ * Y) * S') * Vᴴ := by
          simp only [O,conjTranspose_mul,conjTranspose_conjTranspose,hS',Matrix.mul_assoc]
      _ = _ := by
          rw [hY]
          simp only [S',diagonal_mul_diagonal]
          congr 3
          funext r
          rw [← ss]
          by_cases h : lam r = 0
          · simp [h,s]
          · have : (s r : ℂ) ≠ 0 := by
              simpa [s,Real.sqrt_eq_zero (hl r)] using h
            simp only [h,if_false]
            field_simp
  let τ : ℝ := ∑ r, s r
  have hτ : 0 ≤ τ := sum_nonneg fun r _ => Real.sqrt_nonneg _
  have trH : H.trace = τ := by
    simp only [H,trace_mul_cycle,hV,Matrix.one_mul,trace_diagonal,τ,Complex.ofReal_sum]
  have normX : ((∑ i, ∑ j, ‖X i j‖^2 : ℝ) : ℂ) = (Mᴴ * M).trace := by
    simp only [trace,diag_apply,Matrix.mul_apply,conjTranspose_apply]
    rw [sum_comm]
    push_cast
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
      rw [← Complex.conj_mul']; rfl
  have trHH : (H * H).trace = ((∑ i, ∑ j, ‖X i j‖^2 : ℝ) : ℂ) := by
    rw [normX,hs]
    have : H * H = V * (diagonal (fun r => (s r : ℂ)) * (Vᴴ * V) * diagonal (fun r => (s r : ℂ))) * Vᴴ := by
      simp only [H,Matrix.mul_assoc]
    rw [this,hV,Matrix.mul_one,diagonal_mul_diagonal]
    congr 5
    funext r
    rw [← ss,sq]
  let W : I → J → ℂ := fun i j => conj (O i j)
  have hW : Contractive W := by
    intro v
    let w : J → ℂ := star v
    have e1 (z : I → ℂ) : (mass z : ℂ) = star z ⬝ᵥ z := by
      simp only [mass,dotProduct,Complex.ofReal_sum,Complex.ofReal_pow,← Complex.conj_mul']
      rfl
    have e1' (z : J → ℂ) : (mass z : ℂ) = star z ⬝ᵥ z := by
      simp only [mass,dotProduct,Complex.ofReal_sum,Complex.ofReal_pow,← Complex.conj_mul']
      rfl
    have e2 : mass (fun i => ∑ j, W i j * v j) = mass (O *ᵥ w) := by
      unfold mass
      refine sum_congr rfl fun i _ => ?_
      rw [← Complex.norm_conj (∑ j, W i j * v j)]
      simp [W,w,mulVec,dotProduct]
    have e3 : mass w = mass v := by simp [mass,w]
    let c : J → ℂ := Vᴴ *ᵥ w
    have e4 : mass c = mass w := by
      apply Complex.ofReal_injective
      rw [e1',e1',star_mulVec,conjTranspose_conjTranspose,← dotProduct_mulVec,mulVec_mulVec,hV',one_mulVec]
    have e5 : (mass (O *ᵥ w) : ℂ) = ((∑ r, (if lam r = 0 then 0 else ‖c r‖^2) : ℝ) : ℂ) := by
      rw [e1,star_mulVec,← dotProduct_mulVec,mulVec_mulVec,hOO,← mulVec_mulVec,← mulVec_mulVec,
        dotProduct_mulVec]
      have : star w ᵥ* V = star c := by
        simp only [c,star_mulVec,conjTranspose_conjTranspose]
      rw [this]
      simp only [dotProduct,mulVec_diagonal]
      push_cast
      refine sum_congr rfl fun r _ => ?_
      change star (c r) * _ = _
      split_ifs
      · simp
      · rw [one_mul,Complex.ofReal_pow,← Complex.conj_mul']; rfl
    rw [e2,← e3,← e4,Complex.ofReal_injective e5]
    refine sum_le_sum fun r _ => ?_
    split_ifs
    · positivity
    · exact le_rfl
  have WX (q q' : J) : ∑ p, W p q * X p q' = H q q' := by
    rw [← hOX]; rfl
  have score : pairing (product W W) (minors X) = (τ:ℂ)^2 - ((∑ i, ∑ j, ‖X i j‖^2 : ℝ) : ℂ) := by
    have a : pairing (product W W) (fun p q => X p.1 q.1 * X p.2 q.2) = (τ:ℂ)^2 := by
      have : pairing W X = τ := by
        rw [← trH]
        simp only [pairing,trace,diag_apply,← WX]
        exact sum_comm
      rw [← this,sq]
      simp only [pairing,product,Fintype.sum_prod_type,sum_mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
        sum_congr rfl fun _ _ => by ring
    have b : pairing (product W W) (fun p q => X p.1 q.2 * X p.2 q.1) = (H*H).trace := by
      simp only [trace,diag_apply,Matrix.mul_apply,← WX,sum_mul_sum]
      simp only [pairing,product,Fintype.sum_prod_type]
      calc _ = ∑ i, ∑ q, ∑ q', ∑ i', W i q * X i q' * (W i' q' * X i' q) := by
            refine sum_congr rfl fun i _ => ?_
            rw [sum_comm]
            refine sum_congr rfl fun q _ => ?_
            rw [sum_comm]
            exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
        _ = _ := by
            rw [sum_comm]
            refine sum_congr rfl fun q _ => ?_
            rw [sum_comm]
    rw [← trHH,← a,← b]
    simp only [pairing,minors,mul_sub,sum_sub_distrib]
  refine ⟨W,hW,fun T hT => ?_⟩
  have bound : ‖pairing T (ray X)‖ ≤ τ^2 := by
    let y (r : J) : I → ℂ := fun i => Y i r
    let v (r : J) : J → ℂ := fun j => conj (V j r)
    have hy (r : J) : mass (y r) = lam r := by
      apply Complex.ofReal_injective
      have := congrFun (congrFun hY r) r
      rw [diagonal_apply_eq] at this
      rw [← this]
      simp only [Matrix.mul_apply,conjTranspose_apply,mass,y,Complex.ofReal_sum,Complex.ofReal_pow,
        ← Complex.conj_mul']
      rfl
    have hv (r : J) : mass (v r) = 1 := by
      apply Complex.ofReal_injective
      have := congrFun (congrFun hV r) r
      rw [one_apply_eq] at this
      rw [Complex.ofReal_one,← this]
      simp only [Matrix.mul_apply,conjTranspose_apply,mass,v,Complex.ofReal_sum,Complex.ofReal_pow,
        Complex.norm_conj,← Complex.conj_mul']
      rfl
    have ex (i : I) (j : J) : X i j = ∑ r, y r i * v r j := by
      change M i j = _
      rw [hX]; rfl
    have er : ray X = fun p q => ∑ rs : J × J,
        (y rs.1 p.1 * conj (y rs.2 p.2)) * (v rs.1 q.1 * conj (v rs.2 q.2)) := by
      funext p q
      simp only [ray,ex,map_sum,map_mul,sum_mul_sum,Fintype.sum_prod_type]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have cr {A : Type} [Fintype A] (x x' : A → ℂ) :
        size (fun p : A × A => x p.1 * conj (x' p.2)) = size x * size x' := by
      unfold size
      rw [← Real.sqrt_mul (mass_nonneg x)]
      congr 1
      simp only [mass,Fintype.sum_prod_type,norm_mul,Complex.norm_conj,mul_pow,sum_mul_sum]
    rw [er,pairing_sum]
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum fun rs _ => hT.bilinear _ _).trans ?_
    simp only [cr,Fintype.sum_prod_type]
    rw [sq,show τ = ∑ r, s r from rfl,sum_mul_sum]
    refine le_of_eq (sum_congr rfl fun r _ => sum_congr rfl fun t _ => ?_)
    simp only [size,hy,hv,Real.sqrt_one,mul_one,s]
  refine bound.trans ?_
  have : ((τ^2 - ∑ i, ∑ j, ‖X i j‖^2 : ℝ) : ℂ) = pairing (product W W) (minors X) := by
    rw [score]; push_cast; rfl
  rw [← this,Complex.norm_real]
  linarith [le_abs_self (τ^2 - ∑ i, ∑ j, ‖X i j‖^2),Real.norm_eq_abs (τ^2 - ∑ i, ∑ j, ‖X i j‖^2)]

end Polar

noncomputable section Gap

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

/-- A singlet on each copy, seen through the two filters. -/
def double (a : K → L → I → ℂ) (b : K → L → J → ℂ) (i i' : K) (k l : L) (p : I) (q : J) : ℂ :=
  a i k p * b i' l q - a i' k p * b i l q - a i l p * b i' k q + a i' l p * b i k q

omit [Fintype I] [Fintype J] [Fintype K] [Fintype L] in
/-- The antisymmetric square of a pair of singlets splits into the two sectors. -/
theorem minors_double (a : K → L → I → ℂ) (b : K → L → J → ℂ) (i i' : K) (k l : L)
    (p : I × I) (q : J × J) :
    minors (double a b i i' k l) p q =
      2 * bridge (a i) (a i') (b i) (b i') k l p q +
      2 * bridge (fun j => a j k) (fun j => a j l) (fun j => b j k) (fun j => b j l) i i' p q := by
  simp only [minors,double,bridge,wedge,tens,Pi.add_apply,Pi.sub_apply]
  ring

/-- The realigned filtered operator of `(1 - αF₁)(1 - βF₂)`. -/
def twoCopy (a : K → L → I → ℂ) (b : K → L → J → ℂ) (α β : ℝ) (p : I × I) (q : J × J) : ℂ :=
  ∑ i, ∑ i', ∑ k, ∑ l, a i k p.1 * b i' l q.1 *
    conj (a i k p.2 * b i' l q.2 - α * (a i' k p.2 * b i l q.2) - β * (a i l p.2 * b i' k q.2)
      + α * β * (a i' l p.2 * b i k q.2))

def diagSum (M : I × I → J × J → ℂ) : ℂ := ∑ p, ∑ q, M (p,p) (q,q)

theorem sum_four_zero (f : K → K → L → L → ℂ)
    (h : ∀ i i' k l, f i i' k l + f i' i k l + f i i' l k + f i' i l k = 0) :
    ∑ i, ∑ i', ∑ k, ∑ l, f i i' k l = 0 := by
  have e1 : ∑ i, ∑ i', ∑ k, ∑ l, f i' i k l = ∑ i, ∑ i', ∑ k, ∑ l, f i i' k l := sum_comm
  have e2 : ∑ i, ∑ i', ∑ k, ∑ l, f i i' l k = ∑ i, ∑ i', ∑ k, ∑ l, f i i' k l :=
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
  have e3 : ∑ i, ∑ i', ∑ k, ∑ l, f i' i l k = ∑ i, ∑ i', ∑ k, ∑ l, f i i' k l :=
    (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm).trans e1
  have s : ∑ i, ∑ i', ∑ k, ∑ l, (f i i' k l + f i' i k l + f i i' l k + f i' i l k) = 0 := by
    simp only [h,sum_const_zero]
  simp only [sum_add_distrib] at s
  rw [e1,e2,e3] at s
  linear_combination (1/4) * s

def flat (a : K → L → I → ℂ) (h : K × L) : I → ℂ := a h.1 h.2

def part1 (a : K → L → I → ℂ) (b : K → L → J → ℂ) (p : I × I) (q : J × J) : ℂ :=
  ∑ i, ∑ i', ∑ k, ∑ l, ray (singlet (a i) (a i') (b i) (b i') k l) p q

def part2 (a : K → L → I → ℂ) (b : K → L → J → ℂ) (p : I × I) (q : J × J) : ℂ :=
  ∑ k, ∑ l, ∑ i, ∑ i',
    ray (singlet (fun j => a j k) (fun j => a j l) (fun j => b j k) (fun j => b j l) i i') p q

def part3 (a : K → L → I → ℂ) (b : K → L → J → ℂ) (p : I × I) (q : J × J) : ℂ :=
  ∑ i, ∑ i', ∑ k, ∑ l, ray (double a b i i' k l) p q

theorem sum_swap4 {M : Type} [AddCommMonoid M] (f : K → K → L → L → M) :
    ∑ k, ∑ l, ∑ i, ∑ i', f i i' k l = ∑ i, ∑ i', ∑ k, ∑ l, f i i' k l := by
  calc _ = ∑ k, ∑ i, ∑ l, ∑ i', f i i' k l := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i, ∑ k, ∑ l, ∑ i', f i i' k l := sum_comm
    _ = ∑ i, ∑ k, ∑ i', ∑ l, f i i' k l :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

omit [Fintype I] [Fintype J] in
/-- Equation (1): the two-copy operator as a combination of four pieces. -/
theorem twoCopy_split (a : K → L → I → ℂ) (b : K → L → J → ℂ) (α β : ℝ) :
    twoCopy a b α β = fun p q =>
      (((1-α)*(1-β) : ℝ) : ℂ) * (corr (flat a) (flat a) p * corr (flat b) (flat b) q)
      + ((α*(1-β)/2 : ℝ) : ℂ) * part1 a b p q + ((β*(1-α)/2 : ℝ) : ℂ) * part2 a b p q
      + ((α*β/4 : ℝ) : ℂ) * part3 a b p q := by
  funext p q
  have e0 : corr (flat a) (flat a) p * corr (flat b) (flat b) q =
      ∑ i, ∑ i', ∑ k, ∑ l, (a i k p.1 * conj (a i k p.2)) * (b i' l q.1 * conj (b i' l q.2)) := by
    simp only [corr,flat,Fintype.sum_prod_type,sum_mul_sum]
    
  rw [e0,part2,sum_swap4 (fun i i' k l =>
    ray (singlet (fun j => a j k) (fun j => a j l) (fun j => b j k) (fun j => b j l) i i') p q)]
  rw [← sub_eq_zero]
  simp only [twoCopy,part1,part3,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_four_zero
  intro i i' k l
  simp only [ray,singlet,double,map_add,map_sub,map_mul,Complex.conj_ofReal]
  push_cast
  ring

theorem weight_total (a : K → L → I → ℂ) :
    (∑ i, ∑ i', weight (a i) (a i')) + ∑ k, ∑ l, weight (fun j => a j k) (fun j => a j l)
      + mass (corr (flat a) (flat a)) = (∑ h, mass (flat a h))^2 := by
  rw [← corr_diag (flat a),add_comm]
  congr 1
  have par (x y : I × I → ℂ) : mass (x+y) + mass (x-y) = 2 * mass x + 2 * mass y := by
    apply Complex.ofReal_injective
    push_cast
    simp only [← ip_self,ip_add_left,ip_add_right,ip_sub_left,ip_sub_right]
    ring
  let g (i i' : K) (k l : L) : ℝ := mass (wedge (flat a) (flat a) (i,k) (i',l))
  have e (i i' : K) (k l : L) : mass (swing (a i) (a i') k l) +
      mass (swing (fun j => a j k) (fun j => a j l) i i') = 2 * g i i' k l + 2 * g i i' l k := by
    rw [← par]
    congr 2
    · funext p
      simp only [swing,wedge,flat,Pi.add_apply,Pi.sub_apply]
      ring
    · funext p
      simp only [swing,wedge,flat,Pi.add_apply,Pi.sub_apply]
      ring
  have r : ∑ h, ∑ h', mass (wedge (flat a) (flat a) h h') = ∑ i, ∑ i', ∑ k, ∑ l, g i i' k l := by
    simp only [Fintype.sum_prod_type,g]
    exact sum_congr rfl fun _ _ => sum_comm
  have r' : ∑ i, ∑ i', ∑ k, ∑ l, g i i' l k = ∑ i, ∑ i', ∑ k, ∑ l, g i i' k l :=
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
  simp only [weight,← mul_sum]
  rw [sum_swap4 (fun i i' k l => mass (swing (fun j => a j k) (fun j => a j l) i i')),r,← mul_add]
  simp only [← sum_add_distrib,e]
  simp only [sum_add_distrib,← mul_sum]
  rw [r']
  ring

theorem pairing_four (T M₀ M₁ M₂ M₃ : I → J → ℂ) (c₀ c₁ c₂ c₃ : ℂ) :
    pairing T (fun p q => c₀ * M₀ p q + c₁ * M₁ p q + c₂ * M₂ p q + c₃ * M₃ p q) =
      c₀ * pairing T M₀ + c₁ * pairing T M₁ + c₂ * pairing T M₂ + c₃ * pairing T M₃ := by
  simp only [pairing,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem diagSum_four (M₀ M₁ M₂ M₃ : I × I → J × J → ℂ) (c₀ c₁ c₂ c₃ : ℂ) :
    diagSum (fun p q => c₀ * M₀ p q + c₁ * M₁ p q + c₂ * M₂ p q + c₃ * M₃ p q) =
      c₀ * diagSum M₀ + c₁ * diagSum M₁ + c₂ * diagSum M₂ + c₃ * diagSum M₃ := by
  simp only [diagSum,mul_sum,← sum_add_distrib]

theorem diagSum_sum {S : Type} [Fintype S] (M : S → I × I → J × J → ℂ) :
    diagSum (fun p q => ∑ s, M s p q) = ∑ s, diagSum (M s) := by
  simp only [diagSum]
  rw [sum_comm (s := (univ : Finset S))]
  exact sum_congr rfl fun _ _ => sum_comm

def square (X : I → J → ℂ) : ℝ := ∑ p, ∑ q, ‖X p q‖^2

theorem diagSum_ray (X : I → J → ℂ) : diagSum (ray X) = (square X : ℂ) := by
  simp only [diagSum,ray,square]
  push_cast
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => Complex.mul_conj' _

/-- Singlets on the first copy, all pairs at once. -/
theorem part1_bound (a : K → L → I → ℂ) (b : K → L → J → ℂ)
    {T : I × I → J × J → ℂ} (hT : Contractive T)
    {V : K → K → L → L → I × I → J × J → ℂ} (hV : ∀ i i' k l, Contractive (V i i' k l)) :
    ‖pairing T (part1 a b)‖
      + ∑ i, ∑ i', ∑ k, ∑ l, ‖pairing (V i i' k l) (bridge (a i) (a i') (b i) (b i') k l)‖ ≤
    ∑ i, ∑ i', ∑ k, ∑ l, square (singlet (a i) (a i') (b i) (b i') k l)
      + 2 * (√(∑ i, ∑ i', weight (a i) (a i')) * √(∑ i, ∑ i', weight (b i) (b i'))) := by
  have one (i i' : K) := singlet_bound (a i) (a i') (b i) (b i') hT (hV i i')
  have cs := Real.sum_sqrt_mul_sqrt_le (univ : Finset (K × K))
    (f := fun x => weight (a x.1) (a x.2)) (g := fun x => weight (b x.1) (b x.2))
    (fun _ => weight_nonneg _ _) (fun _ => weight_nonneg _ _)
  simp only [Fintype.sum_prod_type] at cs
  have e : pairing T (part1 a b) = ∑ i, ∑ i', pairing T (fun p q => ∑ k, ∑ l,
      singlet (a i) (a i') (b i) (b i') k l p.1 q.1 *
        conj (singlet (a i) (a i') (b i) (b i') k l p.2 q.2)) := by
    unfold part1
    rw [pairing_sum T (fun i p q => ∑ i', ∑ k, ∑ l, ray (singlet (a i) (a i') (b i) (b i') k l) p q)]
    refine sum_congr rfl fun i _ => ?_
    exact pairing_sum T (fun i' p q => ∑ k, ∑ l, ray (singlet (a i) (a i') (b i) (b i') k l) p q)
  have t : ‖pairing T (part1 a b)‖ ≤ ∑ i, ∑ i', ‖pairing T (fun p q => ∑ k, ∑ l,
      singlet (a i) (a i') (b i) (b i') k l p.1 q.1 *
        conj (singlet (a i) (a i') (b i) (b i') k l p.2 q.2))‖ := by
    rw [e]
    exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
  have s := sum_le_sum fun i (_ : i ∈ (univ : Finset K)) =>
    sum_le_sum fun i' (_ : i' ∈ (univ : Finset K)) => one i i'
  simp only [sum_add_distrib,← mul_sum] at s
  unfold square
  linarith

/-- The bookkeeping at the end of the proof. The terms `r`, `r'` cancel. -/
theorem final_sum {α β μ N m p₁ p₂ p₃ t₁ t₂ t₃ s s' r r' z : ℝ}
    (n : N ≤ (1-α)*(1-β)*m + α*(1-β)/2*p₁ + β*(1-α)/2*p₂ + α*β/4*p₃)
    (m₁ : α*(1-β)/2*p₁ ≤ α*(1-β)/2*(t₁+2*s-r)) (m₂ : β*(1-α)/2*p₂ ≤ β*(1-α)/2*(t₂+2*s'-r'))
    (m₃ : α*β/4*p₃ ≤ α*β/4*(t₃+2*r+2*r')) (r₁ : 0 ≤ α*(1-2*β)*r) (r₂ : 0 ≤ β*(1-2*α)*r')
    (k₁ : α*(1-β)*s ≤ μ*s) (k₂ : β*(1-α)*s' ≤ μ*s') (k₃ : μ*(s+s') ≤ μ*(z-m)) :
    N + ((1-α)*(1-β)-μ)*(z-m) ≤
      (1-α)*(1-β)*z + α*(1-β)/2*t₁ + β*(1-α)/2*t₂ + α*β/4*t₃ := by
  linarith

theorem defect_nonneg (a : L → I → ℂ) (b : L → J → ℂ) :
    0 ≤ (∑ h, mass (a h)) * (∑ h, mass (b h)) - size (corr a a) * size (corr b b) := by
  have one {A : Type} [Fintype A] (c : L → A → ℂ) : size (corr c c) ≤ ∑ h, mass (c h) := by
    refine Real.sqrt_le_iff.mpr ⟨sum_nonneg fun _ _ => mass_nonneg _,?_⟩
    linarith [corr_diag c,show 0 ≤ (1/2:ℝ) * ∑ k, ∑ l, mass (wedge c c k l) from
      mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mass_nonneg _)]
  exact sub_nonneg.mpr (mul_le_mul (one a) (one b) (size_nonneg _)
    (sum_nonneg fun _ _ => mass_nonneg _))

/-- **Two-copy bound.** For two Werner operators with parameters at most `1/2`, no local filter
violates realignment, with an explicit margin. The parameters may differ. -/
theorem two_copy_gap (a : K → L → I → ℂ) (b : K → L → J → ℂ)
    {T : I × I → J × J → ℂ} (hT : Contractive T) {α β μ : ℝ}
    (hα : 0 ≤ α) (hα' : α ≤ 1/2) (hβ : 0 ≤ β) (hβ' : β ≤ 1/2)
    (hμ : α*(1-β) ≤ μ) (hμ' : β*(1-α) ≤ μ) :
    ∃ t : ℝ, diagSum (twoCopy a b α β) = (t : ℂ) ∧
      ‖pairing T (twoCopy a b α β)‖ + ((1-α)*(1-β) - μ) *
        ((∑ h, mass (flat a h)) * (∑ h, mass (flat b h))
          - size (corr (flat a) (flat a)) * size (corr (flat b) (flat b))) ≤ t := by
  choose W hW hP using fun i i' k l => polar (double a b i i' k l)
  let V := fun i i' k l => product (W i i' k l) (W i i' k l)
  have hV (i i' : K) (k l : L) : Contractive (V i i' k l) := (hW i i' k l).product (hW i i' k l)
  let R₁ := ∑ i, ∑ i', ∑ k, ∑ l, ‖pairing (V i i' k l) (bridge (a i) (a i') (b i) (b i') k l)‖
  let f₂ := fun i i' k l => ‖pairing (V i i' k l)
    (bridge (fun j => a j k) (fun j => a j l) (fun j => b j k) (fun j => b j l) i i')‖
  let R₂ := ∑ i, ∑ i', ∑ k, ∑ l, f₂ i i' k l
  let t₁ := ∑ i, ∑ i', ∑ k, ∑ l, square (singlet (a i) (a i') (b i) (b i') k l)
  let t₂ := ∑ k, ∑ l, ∑ i, ∑ i',
    square (singlet (fun j => a j k) (fun j => a j l) (fun j => b j k) (fun j => b j l) i i')
  let t₃ := ∑ i, ∑ i', ∑ k, ∑ l, square (double a b i i' k l)
  let x := ∑ h, mass (flat a h)
  let y := ∑ h, mass (flat b h)
  let m := size (corr (flat a) (flat a)) * size (corr (flat b) (flat b))
  have hx : 0 ≤ x := sum_nonneg fun _ _ => mass_nonneg _
  have hy : 0 ≤ y := sum_nonneg fun _ _ => mass_nonneg _
  have R₁0 : 0 ≤ R₁ := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => norm_nonneg _
  have R₂0 : 0 ≤ R₂ := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => norm_nonneg _
  have b₀ : ‖pairing T (fun p q => corr (flat a) (flat a) p * corr (flat b) (flat b) q)‖ ≤ m :=
    hT.bilinear _ _
  have b₁ := part1_bound a b hT hV
  have b₂ := part1_bound (fun k j => a j k) (fun k j => b j k) hT
    (V := fun k l i i' => V i i' k l) (fun k l i i' => hV i i' k l)
  have b₃ : ‖pairing T (part3 a b)‖ ≤ t₃ + 2 * R₁ + 2 * R₂ := by
    have e : pairing T (part3 a b) = ∑ i, ∑ i', ∑ k, ∑ l, pairing T (ray (double a b i i' k l)) := by
      unfold part3
      rw [pairing_sum T (fun i p q => ∑ i', ∑ k, ∑ l, ray (double a b i i' k l) p q)]
      refine sum_congr rfl fun i _ => ?_
      rw [pairing_sum T (fun i' p q => ∑ k, ∑ l, ray (double a b i i' k l) p q)]
      refine sum_congr rfl fun i' _ => ?_
      rw [pairing_sum T (fun k p q => ∑ l, ray (double a b i i' k l) p q)]
      exact sum_congr rfl fun k _ => pairing_sum T (fun l => ray (double a b i i' k l))
    have one (i i' : K) (k l : L) : ‖pairing T (ray (double a b i i' k l))‖ ≤
        square (double a b i i' k l)
          + 2 * ‖pairing (V i i' k l) (bridge (a i) (a i') (b i) (b i') k l)‖
          + 2 * f₂ i i' k l := by
      have h := hP i i' k l T hT
      have e : pairing (product (W i i' k l) (W i i' k l)) (minors (double a b i i' k l)) =
          2 * pairing (V i i' k l) (bridge (a i) (a i') (b i) (b i') k l) +
          2 * pairing (V i i' k l) (bridge (fun j => a j k) (fun j => a j l)
            (fun j => b j k) (fun j => b j l) i i') := by
        simp only [pairing,minors_double,mul_sum,← sum_add_distrib,V]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      rw [e] at h
      have n := norm_add_le (2 * pairing (V i i' k l) (bridge (a i) (a i') (b i) (b i') k l))
        (2 * pairing (V i i' k l) (bridge (fun j => a j k) (fun j => a j l)
            (fun j => b j k) (fun j => b j l) i i'))
      rw [norm_mul,norm_mul,Complex.norm_two] at n
      unfold square
      linarith
    rw [e]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun _ _ => (norm_sum_le _ _).trans
      (sum_le_sum fun _ _ => (norm_sum_le _ _).trans (sum_le_sum fun _ _ => (norm_sum_le _ _).trans
        (sum_le_sum fun _ _ => one _ _ _ _)))).trans ?_)
    simp only [sum_add_distrib,← mul_sum]
    exact le_rfl
  have hR₂ : ∑ k, ∑ l, ∑ i, ∑ i', f₂ i i' k l = R₂ := sum_swap4 f₂
  let u := ∑ i, ∑ i', weight (a i) (a i')
  let u' := ∑ i, ∑ i', weight (b i) (b i')
  let v := ∑ k, ∑ l, weight (fun j => a j k) (fun j => a j l)
  let v' := ∑ k, ∑ l, weight (fun j => b j k) (fun j => b j l)
  have nn {S A : Type} [Fintype S] [Fintype A] {M : Type} [Fintype M] (c : S → M → A → ℂ) :
      0 ≤ ∑ i, ∑ i', weight (c i) (c i') :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => weight_nonneg _ _
  have hu : 0 ≤ u := nn a
  have hu' : 0 ≤ u' := nn b
  have hv : 0 ≤ v := nn (fun k j => a j k)
  have hv' : 0 ≤ v' := nn (fun k j => b j k)
  have g₁ : √u*√u' + √v*√v' ≤ √(u+v)*√(u'+v') :=
    sqrt_pair (add_nonneg hu hv) (add_nonneg hu' hv') hu hu' hv hv' rfl rfl
  have g₂ := sqrt_pair (sq_nonneg _) (sq_nonneg _) (add_nonneg hu hv) (add_nonneg hu' hv')
    (mass_nonneg _) (mass_nonneg _) (weight_total a) (weight_total b)
  rw [Real.sqrt_sq hx,Real.sqrt_sq hy] at g₂
  have hD : √u*√u' + √v*√v' ≤ x*y - m := by
    have : m = √(mass (corr (flat a) (flat a))) * √(mass (corr (flat b) (flat b))) := rfl
    linarith
  have s₁0 : 0 ≤ √u*√u' := by positivity
  have s₂0 : 0 ≤ √v*√v' := by positivity
  let t := (1-α)*(1-β)*(x*y) + α*(1-β)/2*t₁ + β*(1-α)/2*t₂ + α*β/4*t₃
  refine ⟨t,?_,?_⟩
  · have d₀ : diagSum (fun p q => corr (flat a) (flat a) p * corr (flat b) (flat b) q) =
        ((x*y : ℝ) : ℂ) := by
      have c {S A : Type} [Fintype S] [Fintype A] (z : S → A → ℂ) :
          ∑ p, corr z z (p,p) = ((∑ h, mass (z h) : ℝ) : ℂ) := by
        simp only [corr,mass]
        push_cast
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => Complex.mul_conj' _
      rw [Complex.ofReal_mul,← c,← c,sum_mul_sum]
      rfl
    have dd {S M : Type} [Fintype S] [Fintype M] (X : S → S → M → M → I → J → ℂ) :
        diagSum (fun p q => ∑ i, ∑ i', ∑ k, ∑ l, ray (X i i' k l) p q) =
        ((∑ i, ∑ i', ∑ k, ∑ l, square (X i i' k l) : ℝ) : ℂ) := by
      rw [diagSum_sum (fun i p q => ∑ i', ∑ k, ∑ l, ray (X i i' k l) p q),Complex.ofReal_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [diagSum_sum (fun i' p q => ∑ k, ∑ l, ray (X i i' k l) p q),Complex.ofReal_sum]
      refine sum_congr rfl fun i' _ => ?_
      rw [diagSum_sum (fun k p q => ∑ l, ray (X i i' k l) p q),Complex.ofReal_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [diagSum_sum (fun l => ray (X i i' k l)),Complex.ofReal_sum]
      exact sum_congr rfl fun l _ => diagSum_ray _
    rw [twoCopy_split,diagSum_four,d₀]
    have d₁ : diagSum (part1 a b) = (t₁ : ℂ) := dd _
    have d₂ : diagSum (part2 a b) = (t₂ : ℂ) := dd _
    have d₃ : diagSum (part3 a b) = (t₃ : ℂ) := dd _
    rw [d₁,d₂,d₃]
    simp only [t]
    push_cast
    ring
  · have c₀ : 0 ≤ (1-α)*(1-β) := mul_nonneg (by linarith) (by linarith)
    have c₁ : 0 ≤ α*(1-β)/2 := div_nonneg (mul_nonneg hα (by linarith)) (by norm_num)
    have c₂ : 0 ≤ β*(1-α)/2 := div_nonneg (mul_nonneg hβ (by linarith)) (by norm_num)
    have c₃ : 0 ≤ α*β/4 := div_nonneg (mul_nonneg hα hβ) (by norm_num)
    have n : ‖pairing T (twoCopy a b α β)‖ ≤ (1-α)*(1-β)*m
        + α*(1-β)/2 * ‖pairing T (part1 a b)‖ + β*(1-α)/2 * ‖pairing T (part2 a b)‖
        + α*β/4 * ‖pairing T (part3 a b)‖ := by
      rw [twoCopy_split,pairing_four]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
      · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg c₀]
        exact mul_le_mul_of_nonneg_left b₀ c₀
      · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg c₁]
      · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg c₂]
      · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg c₃]
    have b₁' : ‖pairing T (part1 a b)‖ ≤ t₁ + 2*(√u*√u') - R₁ := le_sub_iff_add_le.mpr b₁
    have b₂' : ‖pairing T (part2 a b)‖ ≤ t₂ + 2*(√v*√v') - R₂ := by
      rw [← hR₂]
      exact le_sub_iff_add_le.mpr b₂
    have m₁ := mul_le_mul_of_nonneg_left b₁' c₁
    have m₂ := mul_le_mul_of_nonneg_left b₂' c₂
    have m₃ := mul_le_mul_of_nonneg_left b₃ c₃
    have r₁ : 0 ≤ α*(1-2*β)*R₁ := mul_nonneg (mul_nonneg hα (by linarith)) R₁0
    have r₂ : 0 ≤ β*(1-2*α)*R₂ := mul_nonneg (mul_nonneg hβ (by linarith)) R₂0
    have k₁ := mul_le_mul_of_nonneg_right hμ s₁0
    have k₂ := mul_le_mul_of_nonneg_right hμ' s₂0
    have hμ0 : 0 ≤ μ := (mul_nonneg hα (by linarith)).trans hμ
    have k₃ := mul_le_mul_of_nonneg_left hD hμ0
    change _ + _ * (x*y - m) ≤ (1-α)*(1-β)*(x*y) + α*(1-β)/2*t₁ + β*(1-α)/2*t₂ + α*β/4*t₃
    exact final_sum n m₁ m₂ m₃ r₁ r₂ k₁ k₂ k₃

/-- **Two-copy bound**, equal parameters, margin `(1-α)(1-2α)`. -/
theorem two_copy_gap_same (a : K → L → I → ℂ) (b : K → L → J → ℂ)
    {T : I × I → J × J → ℂ} (hT : Contractive T) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1/2) :
    ∃ t : ℝ, diagSum (twoCopy a b α α) = (t : ℂ) ∧
      ‖pairing T (twoCopy a b α α)‖ + (1-α)*(1-2*α) *
        ((∑ h, mass (flat a h)) * (∑ h, mass (flat b h))
          - size (corr (flat a) (flat a)) * size (corr (flat b) (flat b))) ≤ t := by
  obtain ⟨t,ht,h⟩ := two_copy_gap a b hT h0 h1 h0 h1 le_rfl le_rfl
  refine ⟨t,ht,?_⟩
  rwa [show (1-α)*(1-2*α) = (1-α)*(1-α) - α*(1-α) by ring]

end Gap

noncomputable section States

variable {K L : Type} [Fintype K] [Fintype L]

/-- The hypothesis of the main theorem on exactly `b` copies. -/
def GainAt (R : Matrix (K × L) (K × L) ℂ) (b : ℕ) : Prop :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J)
    (A : Matrix I (Fin b → K) ℂ) (B : Matrix J (Fin b → L) ℂ)
    (T : I × I → J × J → ℂ) (v : ℝ),
    let σ := compress (pile b R) A B
    Contractive T ∧ 0 < v ∧ σ.trace = (v:ℂ) ∧ v < ‖pairing T (align σ)‖

theorem gain_iff (R : Matrix (K × L) (K × L) ℂ) : Gain R ↔ ∃ b, 0 < b ∧ GainAt R b := Iff.rfl

/-- Distillability by the rank-two condition on exactly `b` copies. -/
def DistillableAt {m n : ℕ} (ρ : Mat (Fin m × Fin n)) (b : ℕ) : Prop :=
  ∃ z : Copies m n b → ℂ,
    (∃ a a' : (Fin b → Fin m) → ℂ, ∃ c c' : (Fin b → Fin n) → ℂ,
      ∀ i j, z (i,j) = a i * c j + a' i * c' j) ∧
    (star z ⬝ᵥ (partialB (copies ρ b) *ᵥ z)).re < 0

theorem distillable_iff {m n : ℕ} (ρ : Mat (Fin m × Fin n)) :
    Distillable ρ ↔ ∃ b, 0 < b ∧ DistillableAt ρ b := Iff.rfl

/-- `gain_of_distillable` with the number of copies kept. -/
theorem gainAt_of_distillableAt {m n : ℕ} {ρ : Mat (Fin m × Fin n)} (hρ : ρ.PosSemidef) {b : ℕ}
    (h : DistillableAt ρ b) : GainAt ρ b := by
  obtain ⟨z,⟨a,a',c,c',e⟩,hn⟩ := h
  let A : Matrix (Fin 2) (Fin b → Fin m) ℂ := Matrix.of ![star a,star a']
  let B : Matrix (Fin 2) (Fin b → Fin n) ℂ := Matrix.of ![c,c']
  have he : z = twoRows A B := by
    funext ⟨i,j⟩
    simp [e,twoRows,A,B,Fin.sum_univ_two]
  have hn' : (star (twoRows A B) ⬝ᵥ (partialB (pile b ρ) *ᵥ twoRows A B)).re < 0 := by
    rw [← he]
    exact hn
  rw [← swap_quadratic] at hn'
  obtain ⟨v,hv,hs,hu⟩ :=
    negative_swap ((pile_psd hρ b).mul_mul_conjTranspose_same (A ⊗ₖ B)) hn'
  exact ⟨Fin 2,Fin 2,inferInstance,inferInstance,A,B,swapTest,v,swap_contract,hv,hs,hu⟩

/-! ## Werner states -/

variable {d : ℕ}

/-- The swap of two `d`-level systems. -/
def swap (d : ℕ) : Mat (Fin d × Fin d) :=
  Matrix.of fun i j => if i.1 = j.2 ∧ i.2 = j.1 then 1 else 0

/-- The Werner state proportional to `1 - αF`. -/
def werner (d : ℕ) (α : ℝ) : Mat (Fin d × Fin d) :=
  (((d^2 - α*d)⁻¹ : ℝ) : ℂ) • (1 - (α:ℂ) • swap d)

theorem swap_star : (swap d)ᴴ = swap d := by
  ext i j
  simp only [conjTranspose_apply,swap,of_apply,apply_ite star,star_one,star_zero]
  exact if_congr ⟨fun h => ⟨h.2.symm,h.1.symm⟩,fun h => ⟨h.2.symm,h.1.symm⟩⟩ rfl rfl

theorem swap_apply_mul (M : Mat (Fin d × Fin d)) (i j : Fin d × Fin d) :
    (swap d * M) i j = M (i.2,i.1) j := by
  rw [Matrix.mul_apply,sum_eq_single (i.2,i.1)]
  · simp [swap]
  · rintro ⟨x,y⟩ _ h
    have : ¬(i.1 = y ∧ i.2 = x) := fun e => h (by rw [e.1,e.2])
    simp [swap,this]
  · simp

theorem swap_sq : swap d * swap d = 1 := by
  ext i j
  rw [swap_apply_mul]
  simp only [swap,of_apply,Matrix.one_apply,Prod.ext_iff]
  exact if_congr and_comm rfl rfl

theorem swap_trace : (swap d).trace = d := by
  simp only [trace,diag_apply,swap,of_apply,Fintype.sum_prod_type]
  have (x y : Fin d) : (x = y ∧ y = x) ↔ y = x := ⟨fun h => h.2,fun h => ⟨h.symm,h⟩⟩
  simp [this]

theorem size_pos {α : ℝ} (hd : 2 ≤ d) (h1 : α ≤ 1) : 0 < (d:ℝ)^2 - α*d := by
  have : (2:ℝ) ≤ d := by exact_mod_cast hd
  nlinarith

theorem werner_density {α : ℝ} (hd : 2 ≤ d) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    density (werner d α) := by
  have hs := size_pos hd h1
  constructor
  · have e : (1 : Mat (Fin d × Fin d)) - (α:ℂ) • swap d =
        ((1-α : ℝ) : ℂ) • (1 : Mat (Fin d × Fin d))
          + ((α/2 : ℝ) : ℂ) • ((1 - swap d)ᴴ * (1 - swap d)) := by
      rw [conjTranspose_sub,conjTranspose_one,swap_star,sub_mul,mul_sub,mul_sub,swap_sq]
      ext i j
      simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_mul,
        Matrix.mul_one,smul_eq_mul]
      push_cast
      ring
    unfold werner
    refine PosSemidef.smul ?_ (Complex.zero_le_real.mpr (inv_nonneg.mpr hs.le))
    rw [e]
    exact (PosSemidef.one.smul (Complex.zero_le_real.mpr (by linarith))).add
      ((posSemidef_conjTranspose_mul_self _).smul (Complex.zero_le_real.mpr (by linarith)))
  · rw [werner,trace_smul,trace_sub,trace_smul,trace_one,swap_trace]
    simp only [Fintype.card_prod,Fintype.card_fin,smul_eq_mul]
    have : ((d:ℂ)^2 - α*d) ≠ 0 := by exact_mod_cast hs.ne'
    push_cast
    rw [← sq]
    exact inv_mul_cancel₀ this

/-- A Werner state with `α > 1/d` is entangled. -/
theorem werner_entangled {α : ℝ} (hd : 2 ≤ d) (h1 : α ≤ 1) (h : 1 < α*d) :
    ¬Locc.Separable (werner d α) := by
  rintro ⟨κ,hκ,A,B,hA,hB,e⟩
  have hs := size_pos hd h1
  have pos : 0 ≤ (swap d * werner d α).trace.re := by
    rw [e,Matrix.mul_sum,trace_sum,Complex.re_sum]
    refine sum_nonneg fun k _ => ?_
    have : (swap d * (A k ⊗ₖ B k)).trace = (A k * B k).trace := by
      have e (M : Mat (Fin d × Fin d)) : (swap d * M).trace = ∑ x, ∑ y, M (y,x) (x,y) := by
        simp only [trace,diag_apply,swap_apply_mul,Fintype.sum_prod_type]
      rw [e]
      simp only [trace,diag_apply,kroneckerMap_apply,Matrix.mul_apply]
      exact sum_comm
    rw [this]
    obtain ⟨C,hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hA k).nonneg
    rw [hC,star_eq_conjTranspose,Matrix.mul_assoc,trace_mul_comm]
    exact (Complex.nonneg_iff.mp ((hB k).mul_mul_conjTranspose_same C).trace_nonneg).1
  have val : (swap d * werner d α).trace = (((d^2 - α*d)⁻¹ * (d - α*d^2) : ℝ) : ℂ) := by
    rw [werner,Matrix.mul_smul,trace_smul,mul_sub,Matrix.mul_one,Matrix.mul_smul,swap_sq,trace_sub,
      trace_smul,trace_one,swap_trace]
    simp only [Fintype.card_prod,Fintype.card_fin,smul_eq_mul]
    push_cast
    ring
  rw [val,Complex.ofReal_re] at pos
  have hd' : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have : (d:ℝ) - α*d^2 < 0 := by nlinarith
  exact absurd pos (not_le.mpr (mul_neg_of_pos_of_neg (inv_pos.mpr hs) this))

end States

noncomputable section Copies

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L] {d : ℕ}

omit [Fintype I] [Fintype J] in
theorem align_compress (N : Matrix (K × L) (K × L) ℂ) (A : Matrix I K ℂ) (B : Matrix J L ℂ)
    (p : I × I) (q : J × J) :
    align (compress N A B) p q = ∑ x, A p.1 x.1 * B q.1 x.2 *
      ∑ y, N x y * conj (A p.2 y.1 * B q.2 y.2) := by
  simp only [align,compress,Matrix.mul_apply,conjTranspose_apply,kroneckerMap_apply,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_assoc _ _ _

def scale (d : ℕ) (α : ℝ) : ℝ := (d^2 - α*d)⁻¹

theorem werner_sum (α : ℝ) (x : Fin d × Fin d) (h : Fin d × Fin d → ℂ) :
    ∑ y, werner d α x y * h y = (scale d α : ℂ) * (h x - α * h (x.2,x.1)) := by
  have e (y : Fin d × Fin d) : werner d α x y * h y = (scale d α : ℂ) *
      ((if x = y then h y else 0) - α * (if (x.2,x.1) = y then h y else 0)) := by
    have c : (x.1 = y.2 ∧ x.2 = y.1) ↔ (x.2,x.1) = y := by
      rw [Prod.ext_iff]; exact and_comm
    simp only [werner,scale,swap,Matrix.smul_apply,Matrix.sub_apply,Matrix.one_apply,of_apply,
      smul_eq_mul,c]
    split_ifs <;> ring
  simp only [e,← mul_sum,sum_sub_distrib,sum_ite_eq,mem_univ,if_true]

/-- Coordinates of two copies: both parties' indices on copy 1, then on copy 2. -/
def pairUp (d : ℕ) : ((Fin d × Fin d) × (Fin d × Fin d)) ≃ ((Fin 2 → Fin d) × (Fin 2 → Fin d)) where
  toFun x := (![x.1.1,x.2.1],![x.1.2,x.2.2])
  invFun y := ((y.1 0,y.2 0),(y.1 1,y.2 1))
  left_inv _ := rfl
  right_inv y := by
    ext i <;> fin_cases i <;> rfl

theorem pairUp_apply (x : (Fin d × Fin d) × (Fin d × Fin d)) :
    pairUp d x = (![x.1.1,x.2.1],![x.1.2,x.2.2]) := rfl

def single (d : ℕ) : (Fin d × Fin d) ≃ ((Fin 1 → Fin d) × (Fin 1 → Fin d)) where
  toFun x := (fun _ => x.1,fun _ => x.2)
  invFun y := (y.1 0,y.2 0)
  left_inv _ := rfl
  right_inv y := by
    ext i <;> fin_cases i <;> rfl

theorem single_apply (x : Fin d × Fin d) : single d x = (fun _ => x.1,fun _ => x.2) := rfl

omit [Fintype I] [Fintype J] in
/-- The filtered two-copy Werner state is `twoCopy`, up to normalization. -/
theorem align_two (α : ℝ) (A : Matrix I (Fin 2 → Fin d) ℂ) (B : Matrix J (Fin 2 → Fin d) ℂ) :
    align (compress (pile 2 (werner d α)) A B) = fun p q => ((scale d α ^ 2 : ℝ) : ℂ) *
      twoCopy (fun i k p => A p ![i,k]) (fun i k q => B q ![i,k]) α α p q := by
  funext p q
  rw [align_compress,← (pairUp d).sum_comp]
  have inner (x : (Fin d × Fin d) × (Fin d × Fin d)) :
      ∑ y, pile 2 (werner d α) (pairUp d x) y * conj (A p.2 y.1 * B q.2 y.2) =
      ((scale d α ^ 2 : ℝ) : ℂ) * conj (A p.2 ![x.1.1,x.2.1] * B q.2 ![x.1.2,x.2.2]
        - α * (A p.2 ![x.1.2,x.2.1] * B q.2 ![x.1.1,x.2.2])
        - α * (A p.2 ![x.1.1,x.2.2] * B q.2 ![x.1.2,x.2.1])
        + α * α * (A p.2 ![x.1.2,x.2.2] * B q.2 ![x.1.1,x.2.1])) := by
    rw [← (pairUp d).sum_comp]
    have e (y : (Fin d × Fin d) × (Fin d × Fin d)) :
        pile 2 (werner d α) (pairUp d x) (pairUp d y) = werner d α x.1 y.1 * werner d α x.2 y.2 := by
      rw [pile_apply,Fin.prod_univ_two]
      rfl
    simp only [e]
    rw [Fintype.sum_prod_type]
    simp only [mul_assoc,← mul_sum]
    simp only [werner_sum]
    simp only [pairUp_apply,map_add,map_sub,map_mul,Complex.conj_ofReal]
    push_cast
    ring
  simp only [inner]
  simp only [twoCopy,Fintype.sum_prod_type,mul_sum,pairUp_apply]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring

omit [Fintype I] [Fintype J] in
/-- One copy is the case of a trivial second register. -/
theorem align_one (α : ℝ) (A : Matrix I (Fin 1 → Fin d) ℂ) (B : Matrix J (Fin 1 → Fin d) ℂ) :
    align (compress (pile 1 (werner d α)) A B) = fun p q => ((scale d α : ℝ) : ℂ) *
      twoCopy (L := Unit) (fun i _ p => A p fun _ => i) (fun i _ q => B q fun _ => i) α 0 p q := by
  funext p q
  rw [align_compress,← (single d).sum_comp]
  have inner (x : Fin d × Fin d) :
      ∑ y, pile 1 (werner d α) (single d x) y * conj (A p.2 y.1 * B q.2 y.2) =
      ((scale d α : ℝ) : ℂ) * conj (A p.2 (fun _ => x.1) * B q.2 (fun _ => x.2)
        - α * (A p.2 (fun _ => x.2) * B q.2 (fun _ => x.1))) := by
    rw [← (single d).sum_comp]
    have e (y : Fin d × Fin d) : pile 1 (werner d α) (single d x) (single d y) = werner d α x y := by
      rw [pile_apply,Fin.prod_univ_one]
      rfl
    simp only [e]
    rw [werner_sum α x fun y => conj (A p.2 (single d y).1 * B q.2 (single d y).2)]
    simp only [single_apply,map_sub,map_mul,Complex.conj_ofReal]
  simp only [inner]
  simp only [twoCopy,Fintype.sum_prod_type,mul_sum,single_apply,univ_unique,sum_singleton,
    Complex.ofReal_zero,zero_mul,mul_zero,sub_zero,add_zero]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem not_gain_of_align {σ : Matrix (I × J) (I × J) ℂ} {c α β μ v : ℝ} (hc : 0 ≤ c)
    {a : K → L → I → ℂ} {b : K → L → J → ℂ}
    (e : align σ = fun p q => (c : ℂ) * twoCopy a b α β p q)
    (hα : 0 ≤ α) (hα' : α ≤ 1/2) (hβ : 0 ≤ β) (hβ' : β ≤ 1/2)
    (hμ : α*(1-β) ≤ μ) (hμ' : β*(1-α) ≤ μ) (hm : μ ≤ (1-α)*(1-β))
    {T : I × I → J × J → ℂ} (hT : Contractive T) (hv : σ.trace = (v : ℂ)) :
    ‖pairing T (align σ)‖ ≤ v := by
  obtain ⟨t,ht,h⟩ := two_copy_gap a b hT hα hα' hβ hβ' hμ hμ'
  have htr : σ.trace = diagSum (align σ) := by
    simp only [trace,diag_apply,Fintype.sum_prod_type,diagSum,align]
  have hd : diagSum (align σ) = ((c * t : ℝ) : ℂ) := by
    rw [e,Complex.ofReal_mul,← ht]
    simp only [diagSum,mul_sum]
  have hvt : v = c * t := Complex.ofReal_injective (by rw [← hv,htr,hd])
  have hp : pairing T (align σ) = (c : ℂ) * pairing T (twoCopy a b α β) := by
    rw [e]
    simp only [pairing,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [hp,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc,hvt]
  refine mul_le_mul_of_nonneg_left ?_ hc
  have := mul_nonneg (sub_nonneg.mpr hm) (defect_nonneg (flat a) (flat b))
  linarith

/-- **Two copies.** No local filter on one or two copies of a Werner state with `α ≤ 1/2`
satisfies the hypothesis of the main theorem. -/
theorem werner_not_gainAt {α : ℝ} (hd : 2 ≤ d) (h0 : 0 ≤ α) (h1 : α ≤ 1/2) {b : ℕ}
    (hb : 0 < b) (hb' : b ≤ 2) : ¬GainAt (werner d α) b := by
  have hc : 0 ≤ scale d α := (inv_pos.mpr (size_pos hd (by linarith))).le
  have q : α*(1-α) ≤ (1-α)*(1-α) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  rintro ⟨I,J,_,_,A,B,T,v,hT,-,hs,hu⟩
  refine absurd hu (not_lt.mpr ?_)
  obtain rfl | rfl : b = 1 ∨ b = 2 := by omega
  · exact not_gain_of_align hc (align_one α A B) h0 h1 le_rfl (by norm_num)
      (μ := α) (by linarith) (by linarith) (by linarith) hT hs
  · exact not_gain_of_align (pow_nonneg hc 2) (align_two α A B) h0 h1 h0 h1 le_rfl le_rfl q hT hs

/-- For `α > 1/2` a qubit filter on one copy already works. -/
theorem werner_gainAt_one {α : ℝ} (hd : 2 ≤ d) (h0 : 1/2 < α) (h1 : α ≤ 1) :
    GainAt (werner d α) 1 := by
  have hc : 0 < scale d α := inv_pos.mpr (size_pos hd h1)
  let s : Fin 2 → Fin d := Fin.castLE hd
  have hs (x y : Fin 2) : (s x = s y) ↔ x = y := (Fin.castLE_injective hd).eq_iff
  let A : Matrix (Fin 2) (Fin 1 → Fin d) ℂ := Matrix.of fun p x => if x 0 = s p then 1 else 0
  have e : align (compress (pile 1 (werner d α)) A A) = fun p q => ((scale d α : ℝ) : ℂ) *
      ((if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0) - α * (if p.1 = q.2 ∧ q.1 = p.2 then 1 else 0)) := by
    rw [align_one]
    funext ⟨p,p'⟩ ⟨q,q'⟩
    congr 1
    simp only [twoCopy,A,of_apply,univ_unique,sum_singleton,Complex.ofReal_zero,zero_mul,mul_zero,
      sub_zero,add_zero,ite_mul,one_mul,sum_ite_eq',mem_univ,if_true,sum_ite_irrel,sum_const_zero,hs]
    fin_cases p <;> fin_cases p' <;> fin_cases q <;> fin_cases q' <;> simp
  refine ⟨Fin 2,Fin 2,inferInstance,inferInstance,A,A,swapTest,scale d α * (4-2*α),
    swap_contract,mul_pos hc (by linarith),?_,?_⟩
  · have htr : (compress (pile 1 (werner d α)) A A).trace =
        diagSum (align (compress (pile 1 (werner d α)) A A)) := by
      simp only [trace,diag_apply,Fintype.sum_prod_type,diagSum,align]
    rw [htr,e]
    simp only [diagSum,Fin.sum_univ_two]
    push_cast
    simp
    ring
  · have v : pairing swapTest (align (compress (pile 1 (werner d α)) A A)) =
        ((scale d α * (2+2*α) : ℝ) : ℂ) := by
      rw [e]
      simp only [pairing,Fintype.sum_prod_type,Fin.sum_univ_two,swapTest]
      push_cast
      simp
      ring
    rw [v,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg hc.le (by linarith))]
    exact mul_lt_mul_of_pos_left (by linarith) hc

/-- **One copy.** The exact threshold for a single copy, in every dimension. -/
theorem werner_gainAt_one_iff {α : ℝ} (hd : 2 ≤ d) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    GainAt (werner d α) 1 ↔ 1/2 < α :=
  ⟨fun h => not_le.mp fun h' => werner_not_gainAt hd h0 h' one_pos (by norm_num) h,
    fun h => werner_gainAt_one hd h h1⟩

/-- Werner states with `α ≤ 1/2` are not two-copy distillable. -/
theorem werner_not_distillableAt {α : ℝ} (hd : 2 ≤ d) (h0 : 0 ≤ α) (h1 : α ≤ 1/2) {b : ℕ}
    (hb : 0 < b) (hb' : b ≤ 2) : ¬DistillableAt (werner d α) b := fun h =>
  werner_not_gainAt hd h0 h1 hb hb'
    (gainAt_of_distillableAt (werner_density hd h0 (by linarith)).1 h)

/-- Entangled states that the criterion misses on one and on two copies, for every `d ≥ 3`. -/
theorem entangled_without_gain {α : ℝ} (hd : 3 ≤ d) (h0 : 1/(d:ℝ) < α) (h1 : α ≤ 1/2) :
    density (werner d α) ∧ ¬Locc.Separable (werner d α) ∧
      ¬GainAt (werner d α) 1 ∧ ¬GainAt (werner d α) 2 := by
  have hd' : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hp : 0 ≤ α := (by positivity : 0 ≤ 1/(d:ℝ)).trans h0.le
  exact ⟨werner_density (by omega) hp (by linarith),
    werner_entangled (by omega) (by linarith) ((div_lt_iff₀ hd').mp h0),
    werner_not_gainAt (by omega) hp h1 (by norm_num) (by norm_num),
    werner_not_gainAt (by omega) hp h1 (by norm_num) le_rfl⟩

end Copies

noncomputable section Sharp

variable {K L : Type} [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L]

/-- The filter `⟨i₀| ⊗ Π`, with `Π` the projection onto the qubit spanned by two basis vectors. -/
def pick (i₀ : K) (s : Fin 2 → L) (i : K) (k : L) (p : Fin 2) : ℂ :=
  if i = i₀ then (if k = s p then 1 else 0) else 0

theorem twoCopy_pick (i₀ : K) (s : Fin 2 → L) (hs : Function.Injective s) (α β : ℝ)
    (p q : Bits2) : twoCopy (pick i₀ s) (pick i₀ s) α β p q =
      (1-α) * ((if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0)
        - β * (if p.1 = q.2 ∧ q.1 = p.2 then 1 else 0)) := by
  have e (x y : Fin 2) : (s x = s y) ↔ x = y := hs.eq_iff
  simp only [twoCopy,pick,ite_mul,zero_mul,one_mul,mul_ite,mul_zero,mul_one]
  simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,sum_ite_eq',mem_univ,if_true,e]
  obtain ⟨p,p'⟩ := p
  obtain ⟨q,q'⟩ := q
  fin_cases p <;> fin_cases p' <;> fin_cases q <;> fin_cases q' <;> simp <;> ring

/-- **Sharpness.** The margin `(1-α)(1-2β)` of `two_copy_gap` is attained when `α ≤ β`; the bracket is `2`. -/
theorem two_copy_sharp (i₀ : K) (s : Fin 2 → L) (hs : Function.Injective s) {α β : ℝ}
    (hα : α ≤ 1) (hβ : 0 ≤ β) :
    Contractive swapTest ∧
    (∑ h, mass (flat (pick i₀ s) h)) * (∑ h, mass (flat (pick i₀ s) h))
      - size (corr (flat (pick i₀ s)) (flat (pick i₀ s)))
        * size (corr (flat (pick i₀ s)) (flat (pick i₀ s))) = 2 ∧
    diagSum (twoCopy (pick i₀ s) (pick i₀ s) α β) = (((1-α)*(4-2*β) : ℝ) : ℂ) ∧
    ‖pairing swapTest (twoCopy (pick i₀ s) (pick i₀ s) α β)‖ + ((1-α)*(1-β) - β*(1-α)) * 2 =
      (1-α)*(4-2*β) := by
  refine ⟨swap_contract,?_,?_,?_⟩
  · have x : ∑ h, mass (flat (pick i₀ s) h) = 2 := by
      simp only [mass]
      rw [sum_comm]
      simp [Fintype.sum_prod_type,flat,pick,apply_ite]
    have c (p : Bits2) : corr (flat (pick i₀ s)) (flat (pick i₀ s)) p =
        if p.1 = p.2 then 1 else 0 := by
      obtain ⟨p,p'⟩ := p
      fin_cases p <;> fin_cases p' <;>
        simp [corr,Fintype.sum_prod_type,flat,pick,apply_ite,hs.eq_iff]
    have m : mass (corr (flat (pick i₀ s)) (flat (pick i₀ s))) = 2 := by
      simp only [mass,c,Fintype.sum_prod_type,Fin.sum_univ_two]
      norm_num
    rw [x,← sq (size _),size_sq,m]
    norm_num
  · simp only [diagSum,twoCopy_pick i₀ s hs,Fin.sum_univ_two]
    push_cast
    simp
    ring
  · have v : pairing swapTest (twoCopy (pick i₀ s) (pick i₀ s) α β) =
        (((1-α)*(2+2*β) : ℝ) : ℂ) := by
      simp only [pairing,twoCopy_pick i₀ s hs,Fintype.sum_prod_type,Fin.sum_univ_two,swapTest]
      push_cast
      simp
      ring
    rw [v,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg (by linarith) (by linarith))]
    ring

end Sharp

end Theory.BellSigns.TwoCopy
