import Mathlib

/-!
# Even moments of random signed sums

The constants are independent of the number of signs and the dimension of the
Hilbert space. The two independent sets of signs in a Bell setting will be
handled by applying the estimate twice.
-/

namespace Theory.BellSigns
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {ι : Type} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

abbrev Cube (ι : Type) := ι → Bool

def sign (s : Cube ι) (i : ι) : ℝ := if s i then 1 else -1

@[simp] theorem abs_sign (s : Cube ι) (i : ι) : |sign s i| = 1 := by
  simp [sign]; split <;> simp

@[simp] theorem sign_sq (s : Cube ι) (i : ι) : sign s i * sign s i = 1 := by
  unfold sign; split <;> simp

variable [DecidableEq ι]

def flip (i : ι) : Equiv.Perm (Cube ι) where
  toFun s j := if j = i then !(s j) else s j
  invFun s j := if j = i then !(s j) else s j
  left_inv s := by funext j; by_cases h : j = i <;> simp [h]
  right_inv s := by funext j; by_cases h : j = i <;> simp [h]

@[simp] theorem sign_flip (s : Cube ι) (i : ι) :
    sign (flip i s) i = -sign s i := by
  simp [sign,flip]; cases s i <;> simp

theorem sign_other (s : Cube ι) {i j : ι} (h : j ≠ i) :
    sign (flip i s) j = sign s j := by simp [sign,flip,h]

variable [Fintype ι]

theorem flip_avg (i : ι) (f : Cube ι → ℝ) :
    (𝔼 s, f (flip i s)) = 𝔼 s, f s :=
  Fintype.expect_equiv (flip i) _ _ fun _ => rfl

theorem sign_avg (i : ι) : (𝔼 s, sign s i) = 0 := by
  have h := flip_avg i (fun s => sign s i)
  simp only [sign_flip,expect_neg_distrib] at h
  linarith

theorem sign_pair (i j : ι) :
    (𝔼 s, sign s i * sign s j) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst j; simp
  rw [if_neg hij]
  have h := flip_avg i (fun s => sign s i * sign s j)
  simp only [sign_flip,sign_other _ (Ne.symm hij),neg_mul,expect_neg_distrib] at h
  linarith

def walk (a : ι → H) (s : Cube ι) : H := ∑ i, sign s i • a i

theorem walk_sub (a : ι → H) (s : Cube ι) (i : ι) :
    walk a s - walk a (flip i s) = (2 : ℝ) • (sign s i • a i) := by
  unfold walk
  rw [← sum_sub_distrib, sum_eq_single i]
  · simp only [sign_flip, neg_smul, sub_neg_eq_add, two_smul]
  · intro j _ h; rw [sign_other _ h, sub_self]
  · simp

private theorem radial_lip (n : ℕ) (x y : H) :
    ‖‖x‖^n • x - ‖y‖^n • y‖ ≤
      (n + 1 : ℝ) * ‖x-y‖ * (‖x‖^n + ‖y‖^n) := by
  let M := max ‖x‖ ‖y‖
  have hx : ‖x‖ ≤ M := le_max_left _ _
  have hy : ‖y‖ ≤ M := le_max_right _ _
  have hm := le_trans (norm_nonneg _) hx
  have h : ‖‖x‖^n • x - ‖y‖^n • y‖ ≤ (n+1 : ℝ) * ‖x-y‖ * M^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have e : ‖x‖^(n+1) • x - ‖y‖^(n+1) • y =
          ‖x‖ • (‖x‖^n • x - ‖y‖^n • y) + (‖x‖-‖y‖) • (‖y‖^n • y) := by
        rw [pow_succ',pow_succ']; module
      rw [e]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      calc
        _ ≤ M * ((n+1 : ℝ) * ‖x-y‖ * M^n) + ‖x-y‖ * (M^n * M) := by
          gcongr; exact abs_norm_sub_norm_le x y
        _ = _ := by push_cast; ring
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases le_total ‖x‖ ‖y‖ with hxy|hyx
  · simp only [M,max_eq_right hxy]; exact le_add_of_nonneg_left (by positivity)
  · simp only [M,max_eq_left hyx]; exact le_add_of_nonneg_right (by positivity)

/-- A dimension-independent constant for the moment of order 2r. -/
def loss : ℕ → ℝ
  | 0 => 1
  | r+1 => (2*r+1 : ℝ) * 2 * loss r

theorem loss_pos (r : ℕ) : 0 < loss r := by
  induction r with
  | zero => simp [loss]
  | succ r ih => rw [loss]; positivity

private theorem pair_bound (a : ι → H) (r : ℕ) (s : Cube ι) (i : ι) :
    ⟪sign s i • a i, ‖walk a s‖^(2*r) • walk a s⟫ +
      ⟪sign (flip i s) i • a i, ‖walk a (flip i s)‖^(2*r) • walk a (flip i s)⟫ ≤
      ((2*r+1 : ℝ) * 2 * ‖a i‖^2) * (‖walk a s‖^(2*r) + ‖walk a (flip i s)‖^(2*r)) := by
  rw [sign_flip,neg_smul,inner_neg_left,← sub_eq_add_neg,← inner_sub_right]
  refine (real_inner_le_norm _ _).trans ?_
  have e : ‖sign s i • a i‖ = ‖a i‖ := by simp [norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (radial_lip _ _ _) (norm_nonneg _)).trans ?_
  rw [walk_sub, e, norm_smul, e]
  norm_num
  exact le_of_eq (by ring)

theorem moment (r : ℕ) (a : ι → H) :
    (𝔼 s, ‖walk a s‖^(2*r)) ≤ loss r * (∑ i, ‖a i‖^2)^r := by
  induction r with
  | zero => simp [loss]
  | succ r ih =>
    let b (i : ι) (s : Cube ι) := ⟪sign s i • a i, ‖walk a s‖^(2*r) • walk a s⟫
    have hb (i : ι) : (𝔼 s, b i s) ≤
        ((2*r+1 : ℝ) * 2 * ‖a i‖^2) * (𝔼 s, ‖walk a s‖^(2*r)) := by
      have hp := expect_le_expect (s := univ) (fun s _ => pair_bound a r s i)
      change (𝔼 s, (b i s + b i (flip i s))) ≤ _ at hp
      rw [expect_add_distrib, flip_avg, ← mul_expect, expect_add_distrib,
        flip_avg i (fun s => ‖walk a s‖^(2*r))] at hp
      linarith
    have he (s : Cube ι) : ‖walk a s‖^(2*(r+1)) = ∑ i, b i s := by
      dsimp only [b]
      rw [← sum_inner]
      change _ = ⟪walk a s, ‖walk a s‖^(2*r) • walk a s⟫
      rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
      rw [Nat.mul_add, Nat.mul_one, pow_add]
    simp_rw [he,expect_sum_comm]
    refine (sum_le_sum (fun i _ => hb i)).trans ?_
    rw [← sum_mul,← mul_sum]
    refine (mul_le_mul_of_nonneg_left ih (by positivity)).trans ?_
    rw [loss,pow_succ]
    exact le_of_eq (by ring)

end
end Theory.BellSigns

/-!
# How much can a classical strategy bias a quadratic sign test?

The result controls arbitrary yes/no responses, including rare responses.
The average of the responses will be directly observable in the Bell table.
-/

namespace Theory.BellSigns
open Finset
open scoped BigOperators ComplexConjugate
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def mass (v : ι → ℂ) : ℝ := ∑ i, ‖v i‖^2

theorem mass_nonneg (v : ι → ℂ) : 0 ≤ mass v := by unfold mass; positivity

/-- Unnormalized Euclidean norm. -/
def size (v : ι → ℂ) := Real.sqrt (mass v)

theorem size_nonneg (v : ι → ℂ) : 0 ≤ size v := Real.sqrt_nonneg _

theorem size_sq (v : ι → ℂ) : size v ^ 2 = mass v := Real.sq_sqrt (mass_nonneg v)

theorem cauchy (a b : ι → ℂ) : ‖∑ i, a i * b i‖ ≤ size a * size b := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  apply le_of_sq_le_sq _ (mul_nonneg (size_nonneg a) (size_nonneg b))
  rw [mul_pow,size_sq,size_sq]
  exact sum_mul_sq_le_sq_mul_sq univ _ _

theorem independent {M : Type} [AddCommMonoid M] [Module ℚ≥0 M]
    (f : ι × κ → M) : (𝔼 x, f x) = 𝔼 i, 𝔼 j, f (i,j) := by
  rw [← univ_product_univ,expect_product]

variable [DecidableEq ι]

/-- Two independent sign strings, with a relative phase of 1 or i. -/
abbrev Setting (ι : Type) := Bool × Cube ι × Cube ι

def phase (b : Bool) : ℂ := if b then Complex.I else 1

@[simp] theorem phase_norm (b : Bool) : ‖phase b‖ = 1 := by cases b <;> simp [phase]

def feature (x : Setting ι) (i : ι × ι) : ℂ :=
  phase x.1 * sign x.2.1 i.1 * sign x.2.2 i.2

def read (a : ι × ι → ℂ) (x : Setting ι) : ℂ := ∑ i, a i * feature x i

private theorem two_moment (r : ℕ) (a : ι × ι → ℂ) :
    (𝔼 x, ‖read a x‖ ^ (2*r)) ≤ loss r ^ 2 * mass a ^ r := by
  let v : ι → EuclideanSpace ℂ ι := fun j => WithLp.toLp 2 (fun i => a (i,j))
  have e (b : Bool) (s t : Cube ι) : read a (b,s,t) =
      phase b * walk (fun i => walk v t i) s := by
    simp only [read,feature,walk,Fintype.sum_prod_type,WithLp.ofLp_sum,Finset.sum_apply,WithLp.ofLp_smul,Pi.smul_apply,v,
      Complex.real_smul,mul_sum]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    ring
  have ev : (∑ j, ‖v j‖^2) = mass a := by
    simp only [v,EuclideanSpace.norm_sq_eq,mass,Fintype.sum_prod_type]
    rw [sum_comm]
  have ht (t : Cube ι) :
      (𝔼 s, ‖walk (fun i => walk v t i) s‖^(2*r)) ≤ loss r * ‖walk v t‖^(2*r) := by
    rw [pow_mul,EuclideanSpace.norm_sq_eq]
    exact moment r (fun i => walk v t i)
  rw [independent]
  simp only [independent (ι := Cube ι) (κ := Cube ι), e,norm_mul,phase_norm,one_mul,
    Fintype.expect_const]
  rw [expect_comm]
  refine (expect_le_expect (fun t _ => ht t)).trans ?_
  rw [← mul_expect]
  have h := mul_le_mul_of_nonneg_left (moment r v) (loss_pos r).le
  rw [ev,← mul_assoc,← pow_two] at h
  exact h

/-- The fraction of settings receiving the answer yes. -/
def freq {X : Type} [Fintype X] (f : X → ℝ) := 𝔼 x, f x

def response (f : Setting ι → ℝ) (i : ι × ι) := 𝔼 x, (f x : ℂ) * feature x i

private theorem truncation {z p T : ℝ} (hz : 0 ≤ z) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hT : 0 < T) {r : ℕ} (hr : 0 < r) :
    p * z ≤ T * (p + z ^ (2*r) / T ^ (2*r)) := by
  rcases le_total z T with h|h
  · rw [mul_add, mul_comm T p]
    exact (mul_le_mul_of_nonneg_left h hp).trans (le_add_of_nonneg_right (by positivity))
  · have hd : 1 ≤ z / T := (one_le_div hT).mpr h
    have he := pow_le_pow_right₀ hd (show 1 ≤ 2*r by omega)
    rw [pow_one,div_pow] at he
    refine (mul_le_of_le_one_left hz hp').trans ?_
    refine (le_of_eq (mul_div_cancel₀ z hT.ne').symm).trans ?_
    exact mul_le_mul_of_nonneg_left (he.trans (le_add_of_nonneg_left hp)) hT.le

theorem test_read (f : Setting ι → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (a : ι × ι → ℂ) (ha : mass a ≤ 1) {r : ℕ} (hr : 0 < r)
    {T : ℝ} (hT : 0 < T) :
    ‖∑ i, a i * response f i‖ ≤ T * (freq f + loss r ^ 2 / T ^ (2*r)) := by
  have e : (∑ i, a i * response f i) = 𝔼 x, (f x : ℂ) * read a x := by
    simp only [read,response,mul_sum,expect_sum_comm,mul_expect]
    apply sum_congr rfl; intro i _
    apply expect_congr rfl; intro x _
    ring
  rw [e]
  refine (RCLike.norm_expect_le (K := ℝ)).trans ?_
  have q (x : Setting ι) : ‖(f x : ℂ) * read a x‖ ≤
      T * (f x + ‖read a x‖ ^ (2*r) / T ^ (2*r)) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hf x).1]
    exact truncation (norm_nonneg _) (hf x).1 (hf x).2 hT hr
  refine (expect_le_expect (fun x _ => q x)).trans ?_
  rw [← mul_expect,expect_add_distrib,← expect_div]
  apply mul_le_mul_of_nonneg_left _ hT.le
  apply add_le_add le_rfl
  exact div_le_div_of_nonneg_right ((two_moment r a).trans
    (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (mass_nonneg a) ha))) (by positivity)

theorem bound (f : Setting ι → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    {r : ℕ} (hr : 0 < r) {T : ℝ} (hT : 0 < T) :
    size (response f) ≤ T * (freq f + loss r ^ 2 / T ^ (2*r)) := by
  let v := response f
  have h0 : 0 ≤ freq f := expect_nonneg fun x _ => (hf x).1
  rcases (size_nonneg v).eq_or_lt with h|h
  · change size v ≤ _
    rw [← h]; positivity
  let a := fun i => conj (v i) / (size v : ℂ)
  have ha : mass a = 1 := by
    simp only [mass,a,norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos h,div_pow,← sum_div]
    rw [size_sq]
    exact div_self (show mass v ≠ 0 by rw [← size_sq]; positivity)
  have he : (∑ i, a i * v i) = (size v : ℂ) := by
    simp only [a,div_mul_eq_mul_div,Complex.conj_mul',← sum_div,← Complex.ofReal_pow,← Complex.ofReal_sum]
    change (mass v : ℂ) / (size v : ℂ) = _
    rw [← size_sq,Complex.ofReal_pow]
    field_simp
  have q := test_read f hf a ha.le hr hT
  change ‖∑ i, a i * v i‖ ≤ _ at q
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h] at q
  exact q

end
end Theory.BellSigns

/-!
# Euclidean contractions as coefficients in a Bell test

A contraction between Euclidean spaces of matrix entries stays contractive
under tensor powers. Its pairing with a realigned state is multiplicative.
-/

namespace Theory.BellSigns
open Finset
noncomputable section

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

def Contractive (T : I → J → ℂ) : Prop :=
  ∀ v : J → ℂ, mass (fun i => ∑ j, T i j * v j) ≤ mass v

def pairing (T M : I → J → ℂ) : ℂ := ∑ i, ∑ j, T i j * M i j

theorem Contractive.bilinear {T : I → J → ℂ} (hT : Contractive T)
    (u : I → ℂ) (v : J → ℂ) :
    ‖pairing T (fun i j => u i * v j)‖ ≤ size u * size v := by
  let b := fun i => ∑ j, T i j * v j
  have e : pairing T (fun i j => u i * v j) = ∑ i, u i * b i := by
    simp only [pairing,b,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [e]
  exact (cauchy u b).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hT v))
    (size_nonneg _))

def product (T : I → J → ℂ) (U : K → L → ℂ) (x : I × K) (y : J × L) :=
  T x.1 y.1 * U x.2 y.2

theorem Contractive.product {T : I → J → ℂ} {U : K → L → ℂ}
    (ht : Contractive T) (hu : Contractive U) : Contractive (product T U) := by
  intro v
  let b (j : J) (k : K) := ∑ l, U k l * v (j,l)
  have e (i : I) (k : K) :
      (∑ y, BellSigns.product T U (i,k) y * v y) = ∑ j, T i j * b j k := by
    simp only [Fintype.sum_prod_type,BellSigns.product,b,mul_sum,mul_assoc]
  unfold mass
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (f := fun a : J × L => ‖v a‖^2)]
  simp_rw [e]
  rw [sum_comm]
  refine (sum_le_sum (fun k _ => ht (fun j => b j k))).trans ?_
  unfold mass
  rw [sum_comm]
  exact sum_le_sum fun j _ => hu (fun l => v (j,l))

theorem Contractive.reindex {T : I → J → ℂ} (ht : Contractive T)
    (e : K ≃ I) (f : L ≃ J) : Contractive (fun i j => T (e i) (f j)) := by
  intro v
  let b := fun j => v (f.symm j)
  have e' (i : K) : (∑ j, T (e i) (f j) * v j) = ∑ j, T (e i) j * b j :=
    Fintype.sum_equiv f _ _ (fun j => by simp [b])
  unfold mass
  simp_rw [e']
  rw [e.sum_comp (fun i => ‖∑ j, T i j * b j‖^2)]
  refine (ht b).trans_eq ?_
  exact f.symm.sum_comp (fun l => ‖v l‖^2)

def power (T : I → J → ℂ) (k : ℕ) (i : Fin k → I) (j : Fin k → J) := ∏ a, T (i a) (j a)

theorem Contractive.power {T : I → J → ℂ} (ht : Contractive T) (k : ℕ) :
    Contractive (power T k) := by
  induction k with
  | zero =>
    intro v
    simp [mass,BellSigns.power]
  | succ k ih =>
    let e (α : Type) := (Fin.consEquiv (fun _ : Fin (k+1) => α)).symm
    have h := (ht.product ih).reindex (e I) (e J)
    convert h using 1
    funext x y
    rw [BellSigns.power,Fin.prod_univ_succ]
    rfl

theorem pairing_power (T M : I → J → ℂ) (k : ℕ) :
    pairing (power T k) (power M k) = pairing T M ^ k := by
  unfold pairing power
  simp only [← prod_mul_distrib]
  have he (x : Fin k → I) :
      (∑ y : Fin k → J, ∏ a, T (x a) (y a) * M (x a) (y a)) =
      ∏ a, ∑ j, T (x a) j * M (x a) j :=
    (Fintype.prod_sum (fun a : Fin k => fun j : J => T (x a) j * M (x a) j)).symm
  simp_rw [he]
  rw [← Fintype.prod_sum (fun _ : Fin k => fun i : I => ∑ j, T i j * M i j)]
  simp

def zip (I : Type) (k : ℕ) : ((Fin k → I) × (Fin k → I)) ≃ (Fin k → I × I) where
  toFun x a := (x.1 a,x.2 a)
  invFun x := (fun a => (x a).1,fun a => (x a).2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Row labels collect both Alice indices. Column labels collect Bob's. -/
def align (ρ : Matrix (I × J) (I × J) ℂ) (x : I × I) (y : J × J) :=
  ρ (x.1,y.1) (x.2,y.2)

def grouped (T : I × I → J × J → ℂ) (k : ℕ)
    (i : (Fin k → I) × (Fin k → I)) (j : (Fin k → J) × (Fin k → J)) :=
  power T k (zip I k i) (zip J k j)

theorem Contractive.grouped {T : I × I → J × J → ℂ} (ht : Contractive T) (k : ℕ) :
    Contractive (grouped T k) :=
  (ht.power k).reindex (zip I k) (zip J k)

theorem pairing_grouped (T M : I × I → J × J → ℂ) (k : ℕ) :
    pairing (grouped T k) (grouped M k) = pairing T M ^ k := by
  rw [← pairing_power T M k]
  exact Fintype.sum_equiv (zip I k) _ _ fun _ =>
    Fintype.sum_equiv (zip J k) _ _ fun _ => rfl

end
end Theory.BellSigns
