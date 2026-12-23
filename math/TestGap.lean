import math.DistillationGain
import math.PerfectGame

/-!
# Copies of an entangled state pass a test that separable states fail

A test is one local measurement for each side and a set of losing pairs of answers.

* `power_test`: for an entangled state there are measurements on single copies and `θ < 1` such that
  `k` copies lose with probability at most `θ ^ k` and every separable state on `k` copies loses with
  probability at least `1 - θ ^ k`;
* `manyCopyNonlocality_iff_passes`: it suffices to settle N12 for states that lose some test with
  probability at most `δ`, while separable states lose it with probability at least `1 - δ`. Here
  `δ` is any fixed number between `0` and `1/2`.

Huff's criterion is about the states that never lose such a test.
-/

namespace Theory.BellSigns.TestGap
open Finset Matrix UnsolvedTargets
open scoped Kronecker ComplexOrder MatrixOrder
noncomputable section
set_option linter.unusedSectionVars false

variable {I J I' J' A B A' B' : Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
variable [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
variable [DecidableEq I] [DecidableEq J] [DecidableEq I'] [DecidableEq J']

/-- The probability of the outcome `E` in the state `R`. -/
def pr (R E : Matrix I I ℂ) : ℝ := (R * E).trace.re

/-! ### Measurements whose probabilities determine the state -/

theorem four_sum (a b c d : ℂ) :
    ∑ s : Fin 4, (a + Complex.I^(s:ℕ) * b) * (c + star (Complex.I^(s:ℕ)) * d) = 4*(a*c+b*d) := by
  have h : Complex.I^2 = -1 := Complex.I_sq
  have h3 : Complex.I^3 = -Complex.I := by rw [pow_succ,h]; ring
  simp only [Fin.sum_univ_four,Fin.val_zero,Fin.val_one,Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl,pow_zero,pow_one,h,h3,Complex.star_def,
    map_one,map_neg,Complex.conj_I]
  linear_combination (-2*b*d) * h

theorem four_phase (a b c d : ℂ) :
    ∑ s : Fin 4, Complex.I^(s:ℕ) * ((a + Complex.I^(s:ℕ) * b) * (c + star (Complex.I^(s:ℕ)) * d)) =
      4*(a*d) := by
  have h : Complex.I^2 = -1 := Complex.I_sq
  have h3 : Complex.I^3 = -Complex.I := by rw [pow_succ,h]; ring
  simp only [Fin.sum_univ_four,Fin.val_zero,Fin.val_one,Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl,pow_zero,pow_one,h,h3,Complex.star_def,
    map_one,map_neg,Complex.conj_I]
  linear_combination (2*b*c-2*a*d) * h

def probe (i j : I) (s : Fin 4) : I → ℂ :=
  fun x => (if x = i then 1 else 0) + Complex.I^(s:ℕ) * (if x = j then 1 else 0)

def ic (x : I × I × Fin 4) : Matrix I I ℂ :=
  ((8 * Fintype.card I : ℝ)⁻¹) • vecMulVec (probe x.1 x.2.1 x.2.2) (star (probe x.1 x.2.1 x.2.2))

theorem probe_apply (i j : I) (s : Fin 4) (x y : I) :
    vecMulVec (probe i j s) (star (probe i j s)) x y =
      ((if x = i then 1 else 0) + Complex.I^(s:ℕ) * (if x = j then 1 else 0)) *
      ((if y = i then 1 else 0) + star (Complex.I^(s:ℕ)) * (if y = j then 1 else 0)) := by
  rw [vecMulVec_apply,Pi.star_apply,probe,probe,star_add,star_mul']
  congr 2
  · split_ifs <;> simp
  · split_ifs <;> simp

theorem ic_measurement [Nonempty I] : Measurement (ic (I := I)) := by
  refine ⟨fun x => (posSemidef_vecMulVec_self_star _).smul (by positivity),?_⟩
  have hc : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  ext x y
  have k (i j : I) : ∑ s : Fin 4, ic (i,j,s) x y = (((8 * Fintype.card I : ℝ)⁻¹ : ℝ) : ℂ) *
      (4*((if x = i then 1 else 0)*(if y = i then 1 else 0) +
        (if x = j then 1 else 0)*(if y = j then 1 else 0))) := by
    rw [← four_sum,mul_sum]
    exact sum_congr rfl fun s _ => by
      rw [ic,Matrix.smul_apply,probe_apply,Complex.real_smul]
  simp only [Fintype.sum_prod_type,Matrix.sum_apply,k,← mul_sum,sum_add_distrib,sum_const,card_univ,
    nsmul_eq_mul,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,if_true]
  rw [Matrix.one_apply]
  push_cast
  by_cases h : x = y
  · subst h; simp; field_simp; norm_num
  · simp [h]

theorem ic_span [Nonempty I] (i j : I) :
    ∑ s : Fin 4, (2 * Fintype.card I * Complex.I^(s:ℕ) : ℂ) • ic (i,j,s) = Matrix.single i j 1 := by
  have hc : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  ext x y
  simp only [Matrix.sum_apply,ic,Matrix.smul_apply,probe_apply,Complex.real_smul,smul_eq_mul]
  have r (s : Fin 4) (c : ℂ) : 2 * Fintype.card I * Complex.I^(s:ℕ) *
      ((((8 * Fintype.card I : ℝ)⁻¹ : ℝ) : ℂ) * c) = 4⁻¹ * (Complex.I^(s:ℕ) * c) := by
    push_cast; field_simp; ring
  simp only [r]
  rw [← mul_sum,four_phase,Matrix.single_apply]
  rcases eq_or_ne x i with rfl | h <;> rcases eq_or_ne y j with rfl | h'
  · simp
  · simp [h',h'.symm]
  · simp [h,h.symm]
  · simp [h,h.symm]

/-- A real linear functional is a score for the pairs of outcomes. -/
theorem score [Nonempty I] [Nonempty J] (f : Matrix (I × J) (I × J) ℂ →ₗ[ℝ] ℝ) :
    ∃ h : (I × I × Fin 4) × (J × J × Fin 4) → ℝ, ∀ σ : Matrix (I × J) (I × J) ℂ, σ.PosSemidef →
      f σ = ∑ c, h c * pr σ (ic c.1 ⊗ₖ ic c.2) := by
  let D (c : (I × I × Fin 4) × (J × J × Fin 4)) : Matrix (I × J) (I × J) ℂ :=
    ((2 * Fintype.card I * Complex.I^(c.1.2.2:ℕ)) * (2 * Fintype.card J * Complex.I^(c.2.2.2:ℕ)) : ℂ)
      • Matrix.single (c.1.2.1,c.2.2.1) (c.1.1,c.2.1) 1
  refine ⟨fun c => f (D c),fun σ hσ => ?_⟩
  have e : σ = ∑ c, pr σ (ic c.1 ⊗ₖ ic c.2) • D c := by
    have r (c : (I × I × Fin 4) × (J × J × Fin 4)) : ((pr σ (ic c.1 ⊗ₖ ic c.2) : ℝ) : ℂ) =
        (σ * (ic c.1 ⊗ₖ ic c.2)).trace := by
      have p := (ic_measurement (I := I)).1 c.1 |>.kronecker ((ic_measurement (I := J)).1 c.2)
      refine Complex.conj_eq_iff_re.mp ?_
      rw [← Complex.star_def,← trace_conjTranspose,conjTranspose_mul,hσ.isHermitian.eq,
        p.isHermitian.eq,trace_mul_comm]
    have u (i j : I) (k l : J) : ∑ s : Fin 4, ∑ t : Fin 4,
        ((2 * Fintype.card I * Complex.I^(s:ℕ)) * (2 * Fintype.card J * Complex.I^(t:ℕ)) : ℂ) *
          (σ * (ic (i,j,s) ⊗ₖ ic (k,l,t))).trace = σ (j,l) (i,k) := by
      have h : (σ * (Matrix.single i j (1:ℂ) ⊗ₖ Matrix.single k l (1:ℂ))).trace =
          σ (j,l) (i,k) := by
        rw [Matrix.single_kronecker_single,mul_one,Matrix.trace_mul_single]
        simp
      rw [← h,← ic_span i j,← ic_span k l,Perfect.kron_sum]
      simp only [Matrix.mul_sum,Matrix.trace_sum,Matrix.smul_kronecker,Matrix.kronecker_smul,
        Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
      exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring
    ext ⟨x,x'⟩ ⟨y,y'⟩
    simp only [Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,r,D,Matrix.single_apply,
      smul_eq_mul]
    rw [← u y x y' x']
    simp only [Fintype.sum_prod_type,Prod.mk.injEq]
    rw [sum_eq_single y (fun i _ hi => by simp [hi]) (by simp),
      sum_eq_single x (fun i _ hi => by simp [hi]) (by simp)]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_eq_single y' (fun i _ hi => by simp [hi]) (by simp),
      sum_eq_single x' (fun i _ hi => by simp [hi]) (by simp)]
    refine sum_congr rfl fun t _ => ?_
    simp only [and_self,if_true,mul_one]
    ring
  conv_lhs => rw [e]
  rw [map_sum]
  exact sum_congr rfl fun c _ => by rw [map_smul,smul_eq_mul,mul_comm]

/-! ### From a gap in the mean to factors below one -/

theorem tilt {C : Type} [Fintype C] (h : C → ℝ) {u v : ℝ} (huv : u < v) :
    ∃ (q : C → ℝ) (θ : ℝ), (∀ c, 0 < q c) ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ p : C → ℝ, (∀ c, 0 ≤ p c) → ∑ c, p c = 1 →
        (∑ c, h c * p c ≤ u → ∑ c, q c * p c ≤ θ) ∧
        (v ≤ ∑ c, h c * p c → ∑ c, (q c)⁻¹ * p c ≤ θ) := by
  set m := (u+v)/2
  set d := (v-u)/2
  have hd : 0 < d := by simp only [d]; linarith
  set K := 1 + d + ∑ c, |h c - m|
  have hs : 0 ≤ ∑ c, |h c - m| := sum_nonneg fun _ _ => abs_nonneg _
  have hK : 1 ≤ K := by simp only [K]; linarith
  have hdK : d ≤ K := by simp only [K]; linarith
  have hg (c) : |h c - m| ≤ K := by
    have : |h c - m| ≤ ∑ c, |h c - m| := single_le_sum (f := fun c => |h c - m|) (fun _ _ => abs_nonneg _) (mem_univ c)
    simp only [K]; linarith
  set t := d/(2*K^2)
  have ht : 0 < t := by positivity
  have htK : t*K ≤ 1 := by
    rw [show t*K = d/(2*K) by simp only [t]; field_simp]
    rw [div_le_one (by positivity)]; linarith
  have key (g : C → ℝ) (hg : ∀ c, |g c| ≤ K) (p : C → ℝ) (hp : ∀ c, 0 ≤ p c) (h1 : ∑ c, p c = 1)
      (hm : ∑ c, g c * p c ≤ -d) : ∑ c, Real.exp (t * g c) * p c ≤ 1 - d^2/(4*K^2) := by
    have e (c) : Real.exp (t * g c) ≤ 1 + t * g c + (t*K)^2 := by
      have a : |t * g c| ≤ t*K := by
        rw [abs_mul,abs_of_pos ht]; exact mul_le_mul_of_nonneg_left (hg c) ht.le
      have b := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (a.trans htK))).2
      have c' : (t * g c)^2 ≤ (t*K)^2 := by
        rw [← sq_abs (t * g c)]; exact pow_le_pow_left₀ (abs_nonneg _) a 2
      linarith
    calc _ ≤ ∑ c, (1 + t * g c + (t*K)^2) * p c :=
          sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (e c) (hp c)
      _ = (1 + (t*K)^2) * ∑ c, p c + t * ∑ c, g c * p c := by
          rw [mul_sum,mul_sum,← sum_add_distrib]; exact sum_congr rfl fun c _ => by ring
      _ ≤ (1 + (t*K)^2) + t * (-d) := by
          rw [h1,mul_one]; exact add_le_add_right (mul_le_mul_of_nonneg_left hm ht.le) _
      _ = _ := by simp only [t]; field_simp; ring
  refine ⟨fun c => Real.exp (t * (h c - m)),1 - d^2/(4*K^2),fun _ => Real.exp_pos _,?_,?_,
    fun p hp h1 => ⟨fun hu => key _ hg p hp h1 ?_,fun hv => ?_⟩⟩
  · rw [sub_nonneg,div_le_one (by positivity)]; nlinarith
  · have : 0 < d^2/(4*K^2) := by positivity
    linarith
  · simp only [sub_mul,sum_sub_distrib,← mul_sum,h1,m,d]; linarith
  · have := key (fun c => -(h c - m)) (fun c => by rw [abs_neg]; exact hg c) p hp h1 (by
      simp only [neg_mul,sub_mul,sum_neg_distrib,sum_sub_distrib,← mul_sum,h1,m,d]; linarith)
    simpa only [mul_neg,Real.exp_neg] using this
/-! ### The bound for product states multiplies -/

/-- The mean of `q` is at most `θ` on product states. -/
def Bound (E : A → Matrix I I ℂ) (F : B → Matrix J J ℂ) (q : A → B → ℝ) (θ : ℝ) : Prop :=
  ∀ α β, α.PosSemidef → β.PosSemidef →
    ∑ a, ∑ b, q a b * (pr α (E a) * pr β (F b)) ≤ θ * (α.trace.re * β.trace.re)

/-- The unnormalized state of the second system after the outcome `E` on the first. -/
def slice (R : Matrix (I × I') (I × I') ℂ) (E : Matrix I I ℂ) : Matrix I' I' ℂ :=
  fun i j => ∑ x, ∑ y, R (x,i) (y,j) * E y x

theorem slice_trace (R : Matrix (I × I') (I × I') ℂ) (E : Matrix I I ℂ) (M : Matrix I' I' ℂ) :
    (slice R E * M).trace = (R * (E ⊗ₖ M)).trace := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,slice,Fintype.sum_prod_type,
    kroneckerMap_apply,sum_mul]
  calc _ = ∑ i, ∑ x, ∑ j, ∑ y, R (x,i) (y,j) * E y x * M j i :=
        sum_congr rfl fun i _ => sum_comm
    _ = ∑ x, ∑ i, ∑ y, ∑ j, R (x,i) (y,j) * E y x * M j i := by
        rw [sum_comm]
        exact sum_congr rfl fun x _ => sum_congr rfl fun i _ => sum_comm
    _ = _ := by simp only [mul_assoc]

theorem slice_psd {R : Matrix (I × I') (I × I') ℂ} (hR : R.PosSemidef) {E : Matrix I I ℂ}
    (hE : E.PosSemidef) : (slice R E).PosSemidef := by
  obtain ⟨C,hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hE.nonneg
  have e : slice R E = ∑ z, ((C ⊗ₖ (1 : Matrix I' I' ℂ)) * R * (C ⊗ₖ (1 : Matrix I' I' ℂ))ᴴ).submatrix
      (fun i => (z,i)) (fun i => (z,i)) := by
    ext i j
    simp only [slice,Matrix.sum_apply,Matrix.submatrix_apply,Matrix.mul_apply,hC,
      Fintype.sum_prod_type,kroneckerMap_apply,Matrix.one_apply,conjTranspose_apply,
      Matrix.star_eq_conjTranspose,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,sum_ite_eq,mem_univ,
      if_true,apply_ite star,star_zero,mul_sum,sum_mul]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => by ring
  rw [e]
  exact posSemidef_sum _ fun z _ => (hR.mul_mul_conjTranspose_same _).submatrix _

/-- The state of the first system. -/
def rest (R : Matrix (I × I') (I × I') ℂ) : Matrix I I ℂ :=
  slice (R.submatrix Prod.swap Prod.swap) (1 : Matrix I' I' ℂ)

theorem rest_psd {R : Matrix (I × I') (I × I') ℂ} (hR : R.PosSemidef) : (rest R).PosSemidef :=
  slice_psd (hR.submatrix _) PosSemidef.one

theorem rest_trace (R : Matrix (I × I') (I × I') ℂ) (E : Matrix I I ℂ) :
    (rest R * E).trace = (slice R E).trace := by
  rw [rest,slice_trace,← mul_one (slice R E),slice_trace]
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.submatrix_apply]
  rw [← (Equiv.prodComm I I').sum_comp]
  refine sum_congr rfl fun x _ => ?_
  rw [← (Equiv.prodComm I I').sum_comp]
  refine sum_congr rfl fun y _ => ?_
  change R x y * ((1 : Matrix I' I' ℂ) y.2 x.2 * E y.1 x.1) =
    R x y * (E y.1 x.1 * (1 : Matrix I' I' ℂ) y.2 x.2)
  rw [mul_comm (E _ _)]

theorem Bound.pair {E : A → Matrix I I ℂ} {F : B → Matrix J J ℂ} {q : A → B → ℝ} {θ : ℝ}
    {E' : A' → Matrix I' I' ℂ} {F' : B' → Matrix J' J' ℂ} {q' : A' → B' → ℝ} {θ' : ℝ}
    (h : Bound E F q θ) (h' : Bound E' F' q' θ') (hq : ∀ a b, 0 ≤ q a b) (hθ : 0 ≤ θ')
    (hE : ∀ a, (E a).PosSemidef) (hF : ∀ b, (F b).PosSemidef) :
    Bound (fun a : A × A' => E a.1 ⊗ₖ E' a.2) (fun b : B × B' => F b.1 ⊗ₖ F' b.2)
      (fun a b => q a.1 b.1 * q' a.2 b.2) (θ * θ') := by
  intro α β hα hβ
  have t {K K' : Type} [Fintype K] [Fintype K'] [DecidableEq K] [DecidableEq K']
      (R : Matrix (K × K') (K × K') ℂ) : (rest R).trace = R.trace := by
    simp only [rest,slice,Matrix.trace,Matrix.diag,Matrix.submatrix_apply,Matrix.one_apply,
      Fintype.sum_prod_type,Prod.swap_prod_mk]
    simp
  calc _ = ∑ a, ∑ b, q a b * ∑ a', ∑ b', q' a' b' *
          (pr (slice α (E a)) (E' a') * pr (slice β (F b)) (F' b')) := by
        simp only [Fintype.sum_prod_type,pr,slice_trace,mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun b _ => sum_congr rfl fun a' _ => sum_congr rfl fun b' _ => by ring
    _ ≤ ∑ a, ∑ b, q a b * (θ' * ((slice α (E a)).trace.re * (slice β (F b)).trace.re)) :=
        sum_le_sum fun a _ => sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
          (h' _ _ (slice_psd hα (hE a)) (slice_psd hβ (hF b))) (hq a b)
    _ = θ' * ∑ a, ∑ b, q a b * (pr (rest α) (E a) * pr (rest β) (F b)) := by
        simp only [mul_sum,pr,rest_trace]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    _ ≤ θ' * (θ * ((rest α).trace.re * (rest β).trace.re)) :=
        mul_le_mul_of_nonneg_left (h _ _ (rest_psd hα) (rest_psd hβ)) hθ
    _ = _ := by rw [t,t]; ring

theorem Bound.power {E : A → Matrix I I ℂ} {F : B → Matrix J J ℂ} {q : A → B → ℝ} {θ : ℝ}
    (h : Bound E F q θ) (hq : ∀ a b, 0 ≤ q a b) (hθ : 0 ≤ θ)
    (hE : ∀ a, (E a).PosSemidef) (hF : ∀ b, (F b).PosSemidef) (k : ℕ) :
    Bound (fun a : Fin k → A => Perfect.tens (fun r => E (a r))) (fun b : Fin k → B => Perfect.tens (fun r => F (b r)))
      (fun a b => ∏ r, q (a r) (b r)) (θ^k) := by
  induction k with
  | zero =>
    intro α β _ _
    have e {K : Type} [Fintype K] [DecidableEq K] (R : Matrix (Fin 0 → K) (Fin 0 → K) ℂ)
        (M : Fin 0 → Matrix K K ℂ) : pr R (Perfect.tens M) = R.trace.re := by
      rw [show Perfect.tens M = 1 by rw [← Perfect.tens_one]; congr 1; ext r; exact r.elim0,pr,mul_one]
    simp [e]
  | succ k ih =>
    intro α β hα hβ
    have s {K C : Type} [Fintype K] [DecidableEq K] (R : Matrix (Fin (k+1) → K) (Fin (k+1) → K) ℂ)
        (G : C → Matrix K K ℂ) (a : C) (a' : Fin k → C) :
        pr R (Perfect.tens fun r => G ((Fin.consEquiv (fun _ => C) (a,a')) r)) =
          pr (R.submatrix (Fin.consEquiv fun _ => K) (Fin.consEquiv fun _ => K))
            (G a ⊗ₖ Perfect.tens fun r => G (a' r)) := by
      rw [pr,pr]
      congr 1
      simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.submatrix_apply]
      rw [← (Fin.consEquiv fun _ => K).sum_comp]
      refine sum_congr rfl fun x _ => ?_
      rw [← (Fin.consEquiv fun _ => K).sum_comp]
      refine sum_congr rfl fun y _ => ?_
      simp [Perfect.tens,Fin.prod_univ_succ,Fin.consEquiv,kroneckerMap_apply]
    have tr {K : Type} [Fintype K] (R : Matrix (Fin (k+1) → K) (Fin (k+1) → K) ℂ) :
        (R.submatrix (Fin.consEquiv fun _ => K) (Fin.consEquiv fun _ => K)).trace = R.trace :=
      (Fin.consEquiv fun _ => K).sum_comp fun x => R x x
    have b := h.pair ih hq (pow_nonneg hθ k) hE hF _ _ (hα.submatrix (Fin.consEquiv fun _ => I))
      (hβ.submatrix (Fin.consEquiv fun _ => J))
    rw [tr,tr,← pow_succ'] at b
    refine le_of_eq_of_le ?_ b
    rw [← (Fin.consEquiv fun _ => A).sum_comp]
    refine sum_congr rfl fun a _ => ?_
    rw [← (Fin.consEquiv fun _ => B).sum_comp]
    refine sum_congr rfl fun c _ => ?_
    rw [s,s]
    beta_reduce
    rw [Fin.prod_univ_succ]
    simp [Fin.consEquiv]
/-! ### Tests -/

theorem pr_real {R E : Matrix I I ℂ} (hR : R.PosSemidef) (hE : E.PosSemidef) :
    ((pr R E : ℝ) : ℂ) = (R * E).trace := by
  refine Complex.conj_eq_iff_re.mp ?_
  rw [← Complex.star_def,← trace_conjTranspose,conjTranspose_mul,hR.isHermitian.eq,
    hE.isHermitian.eq,trace_mul_comm]

theorem pr_prod {α E : Matrix I I ℂ} {β F : Matrix J J ℂ} (hα : α.PosSemidef) (hE : E.PosSemidef)
    (hβ : β.PosSemidef) (hF : F.PosSemidef) : pr (α ⊗ₖ β) (E ⊗ₖ F) = pr α E * pr β F := by
  rw [pr,← Matrix.mul_kronecker_mul,Matrix.trace_kronecker,← pr_real hα hE,← pr_real hβ hF,
    ← Complex.ofReal_mul,Complex.ofReal_re]

theorem pr_total (R : Matrix (I × J) (I × J) ℂ) {E : A → Matrix I I ℂ} {F : B → Matrix J J ℂ}
    (hE : Measurement E) (hF : Measurement F) :
    ∑ a, ∑ b, pr R (E a ⊗ₖ F b) = R.trace.re := by
  simp only [pr,← Complex.re_sum,← Matrix.trace_sum,← Matrix.mul_sum]
  rw [← Perfect.kron_sum,hE.2,hF.2,Matrix.one_kronecker_one,mul_one]

open Classical in
/-- The probability that the state `R` loses: the pair of answers satisfies `L`. -/
def loss (R : Matrix (I × J) (I × J) ℂ) (E : A → Matrix I I ℂ) (F : B → Matrix J J ℂ)
    (L : A → B → Prop) : ℝ := ∑ a, ∑ b, if L a b then pr R (E a ⊗ₖ F b) else 0

open scoped Matrix.Norms.Elementwise in
/-- One pair of measurements and one table of factors work for every number of copies. -/
theorem power_test [Nonempty I] [Nonempty J] {R : Matrix (I × J) (I × J) ℂ} (hR : R.PosSemidef)
    (ht : R.trace = 1) (he : R ∉ convexHull ℝ (atoms I J)) :
    ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (E : A → Matrix I I ℂ) (F : B → Matrix J J ℂ)
      (q : A → B → ℝ) (θ : ℝ), Measurement E ∧ Measurement F ∧ 0 ≤ θ ∧ θ < 1 ∧ ∀ k : ℕ,
        loss (pile k R) (fun a : Fin k → A => Perfect.tens fun r => E (a r))
          (fun b : Fin k → B => Perfect.tens fun r => F (b r)) (fun a b => ∏ r, q (a r) (b r) < 1)
          ≤ θ^k ∧
        ∀ α β, α.PosSemidef → β.PosSemidef → (1 - θ^k) * (α.trace.re * β.trace.re) ≤
          loss (α ⊗ₖ β) (fun a : Fin k → A => Perfect.tens fun r => E (a r))
            (fun b : Fin k → B => Perfect.tens fun r => F (b r))
            (fun a b => ∏ r, q (a r) (b r) < 1) := by
  classical
  have : LocallyConvexSpace ℝ (Matrix (I × J) (I × J) ℂ) :=
    inferInstanceAs (LocallyConvexSpace ℝ (I × J → I × J → ℂ))
  obtain ⟨f,u,v,hu,huv,hv⟩ := geometric_hahn_banach_compact_closed (convex_convexHull ℝ _)
    (compact_products I J) (convex_singleton R) isClosed_singleton (Set.disjoint_singleton_right.mpr he)
  have hv := hv R rfl
  obtain ⟨h,hh⟩ := score (f : Matrix (I × J) (I × J) ℂ →ₗ[ℝ] ℝ)
  obtain ⟨q,θ,hq,h0,h1,hp⟩ := tilt h huv
  have mI := ic_measurement (I := I)
  have mJ := ic_measurement (I := J)
  have tot (σ : Matrix (I × J) (I × J) ℂ) (hs : σ.trace = 1) :
      ∑ c : (I × I × Fin 4) × (J × J × Fin 4), pr σ (ic c.1 ⊗ₖ ic c.2) = 1 := by
    rw [Fintype.sum_prod_type,pr_total σ mI mJ,hs,Complex.one_re]
  have pos {σ : Matrix (I × J) (I × J) ℂ} (hs : σ.PosSemidef)
      (c : (I × I × Fin 4) × (J × J × Fin 4)) :
      0 ≤ pr σ (ic c.1 ⊗ₖ ic c.2) := trace_psd hs ((mI.1 _).kronecker (mJ.1 _))
  have bR : ∑ c, (q c)⁻¹ * pr R (ic c.1 ⊗ₖ ic c.2) ≤ θ :=
    (hp _ (pos hR) (tot R ht)).2 (by rw [← hh R hR]; exact hv.le)
  have bP : Bound (ic (I := I)) (ic (I := J)) (fun a b => q (a,b)) θ := by
    intro α β hα hβ
    by_cases a0 : α = 0
    · simp [a0,pr]
    by_cases b0 : β = 0
    · simp [b0,pr]
    have pa := trace_positive hα a0
    have pb := trace_positive hβ b0
    have na := normalize hα a0
    have nb := normalize hβ b0
    have k := (hp (fun c => pr (((α.trace.re)⁻¹ • α) ⊗ₖ ((β.trace.re)⁻¹ • β)) (ic c.1 ⊗ₖ ic c.2))
      (pos (na.1.kronecker nb.1)) (tot _ (by rw [Matrix.trace_kronecker,na.2,nb.2,mul_one]))).1 (by
        rw [← hh _ (na.1.kronecker nb.1)]
        exact (hu _ (subset_convexHull ℝ _ (Set.mem_insert_of_mem _ ⟨(_,_),⟨na,nb⟩,rfl⟩))).le)
    have e (c : (I × I × Fin 4) × (J × J × Fin 4)) :
        pr (((α.trace.re)⁻¹ • α) ⊗ₖ ((β.trace.re)⁻¹ • β)) (ic c.1 ⊗ₖ ic c.2) =
          (α.trace.re)⁻¹ * (β.trace.re)⁻¹ * (pr α (ic c.1) * pr β (ic c.2)) := by
      rw [pr_prod na.1 (mI.1 _) nb.1 (mJ.1 _)]
      simp only [pr,Matrix.smul_mul,Matrix.trace_smul,Complex.smul_re,smul_eq_mul]
      ring
    simp only [e] at k
    rw [Fintype.sum_prod_type] at k
    calc _ = (α.trace.re * β.trace.re) * ∑ a, ∑ b, q (a,b) *
          ((α.trace.re)⁻¹ * (β.trace.re)⁻¹ * (pr α (ic a) * pr β (ic b))) := by
          simp only [mul_sum]
          refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
          field_simp
      _ ≤ (α.trace.re * β.trace.re) * θ := mul_le_mul_of_nonneg_left k (by positivity)
      _ = _ := mul_comm _ _
  refine ⟨_,_,inferInstance,inferInstance,ic,ic,fun a b => q (a,b),θ,mI,mJ,h0,h1,fun k => ⟨?_,?_⟩⟩
  · calc _ ≤ ∑ a : Fin k → I × I × Fin 4, ∑ b : Fin k → J × J × Fin 4,
          ∏ r, ((q (a r,b r))⁻¹ * pr R (ic (a r) ⊗ₖ ic (b r))) := by
          refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
          have e : pr (pile k R) (Perfect.tens (fun r => ic (a r)) ⊗ₖ
              Perfect.tens fun r => ic (b r)) = ∏ r, pr R (ic (a r) ⊗ₖ ic (b r)) := by
            rw [pr,Perfect.tens_trace,← Complex.ofReal_re (∏ r, _),Complex.ofReal_prod]
            exact congrArg _ (prod_congr rfl fun r _ =>
              (pr_real hR ((mI.1 _).kronecker (mJ.1 _))).symm)
          have p0 : 0 ≤ ∏ r, pr R (ic (a r) ⊗ₖ ic (b r)) :=
            prod_nonneg fun r _ => pos hR (a r,b r)
          have q0 : 0 < ∏ r, q (a r,b r) := prod_pos fun r _ => hq _
          rw [prod_mul_distrib,prod_inv_distrib,e]
          split_ifs with h
          · exact le_mul_of_one_le_left p0 ((one_le_inv₀ q0).mpr h.le)
          · exact mul_nonneg (inv_nonneg.mpr q0.le) p0
      _ = (∑ c, (q c)⁻¹ * pr R (ic c.1 ⊗ₖ ic c.2))^k := by
          rw [Fintype.sum_pow]
          refine Eq.trans ?_ ((join (I × I × Fin 4) (J × J × Fin 4) k).sum_comp fun p =>
            ∏ r, ((q (p r))⁻¹ * pr R (ic (p r).1 ⊗ₖ ic (p r).2)))
          rw [Fintype.sum_prod_type]
          rfl
      _ ≤ θ^k := pow_le_pow_left₀ (sum_nonneg fun c _ =>
          mul_nonneg (inv_nonneg.mpr (hq c).le) (pos hR c)) bR k
  · intro α β hα hβ
    have b := bP.power (fun _ _ => (hq _).le) h0 mI.1 mJ.1 k α β hα hβ
    have tn {K : Type} [Fintype K] [DecidableEq K] [Nonempty K] :
        Measurement (fun a : Fin k → K × K × Fin 4 => Perfect.tens fun r => ic (a r)) := by
      refine ⟨fun a => Perfect.tens_psd fun r => ic_measurement.1 _,?_⟩
      rw [← Perfect.tens_one]
      ext x y
      simp only [Matrix.sum_apply,Perfect.tens]
      rw [← Fintype.prod_sum (fun r z => ic z (x r) (y r))]
      refine prod_congr rfl fun r _ => ?_
      rw [← ic_measurement.2,Matrix.sum_apply]
    have t := pr_total (α ⊗ₖ β) (tn (K := I)) (tn (K := J))
    have z : (α ⊗ₖ β).trace.re = α.trace.re * β.trace.re := by
      rw [Matrix.trace_kronecker,trace_real hα,trace_real hβ,← Complex.ofReal_mul,
        Complex.ofReal_re,Complex.ofReal_re,Complex.ofReal_re]
    rw [z] at t
    have l : ∑ a : Fin k → I × I × Fin 4, ∑ b : Fin k → J × J × Fin 4,
        (pr (α ⊗ₖ β) (Perfect.tens (fun r => ic (a r)) ⊗ₖ Perfect.tens fun r => ic (b r)) -
          (∏ r, q (a r,b r)) * (pr α (Perfect.tens fun r => ic (a r)) *
            pr β (Perfect.tens fun r => ic (b r)))) ≤
        loss (α ⊗ₖ β) (fun a : Fin k → I × I × Fin 4 => Perfect.tens fun r => ic (a r))
          (fun b : Fin k → J × J × Fin 4 => Perfect.tens fun r => ic (b r))
          (fun a b => ∏ r, q (a r,b r) < 1) := by
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      rw [pr_prod hα (tn.1 a) hβ (tn.1 b)]
      have p : 0 ≤ pr α (Perfect.tens fun r => ic (a r)) * pr β (Perfect.tens fun r => ic (b r)) :=
        mul_nonneg (trace_psd hα (tn.1 a)) (trace_psd hβ (tn.1 b))
      have q0 : 0 < ∏ r, q (a r,b r) := prod_pos fun r _ => hq _
      split_ifs with h
      · exact sub_le_self _ (mul_nonneg q0.le p)
      · rw [sub_nonpos]; exact le_mul_of_one_le_left p (not_lt.mp h)
    simp only [sum_sub_distrib] at l
    rw [t] at l
    linarith
/-! ### The reduction -/

variable {m n k : ℕ}

/-- The state `ρ` loses some test with probability at most `δ`, and every separable state loses it
with probability at least `1 - δ`. -/
def Passes (δ : ℝ) (ρ : Mat (Fin m × Fin n)) : Prop :=
  ∃ A B : ℕ, ∃ E : Fin A → Mat (Fin m), ∃ F : Fin B → Mat (Fin n), povm E ∧ povm F ∧
    ∃ L : Fin A → Fin B → Prop, loss ρ E F L ≤ δ ∧
      ∀ σ : Mat (Fin m × Fin n), density σ → Locc.Separable σ → 1 - δ ≤ loss σ E F L

/-- `k` copies as a state of two systems of dimensions `m ^ k` and `n ^ k`. -/
def flat (k : ℕ) (ρ : Mat (Fin m × Fin n)) : Mat (Fin (m^k) × Fin (n^k)) :=
  (copies ρ k).submatrix (finFunctionFinEquiv.symm.prodCongr finFunctionFinEquiv.symm)
    (finFunctionFinEquiv.symm.prodCongr finFunctionFinEquiv.symm)

theorem flat_density {ρ : Mat (Fin m × Fin n)} (h : density ρ) (k : ℕ) : density (flat k ρ) := by
  refine ⟨(pile_psd h.1 k).submatrix _,?_⟩
  have : (flat k ρ).trace = (pile k ρ).trace :=
    (finFunctionFinEquiv.symm.prodCongr finFunctionFinEquiv.symm).sum_comp
      fun x => pile k ρ x x
  rw [this]
  have t := Perfect.tens_trace ρ (N := k) (fun _ => (1 : Mat (Fin m))) (fun _ => (1 : Mat (Fin n)))
  simpa [Perfect.tens_one,h.2] using t

theorem loss_reindex {K K' : Type} [Fintype K] [Fintype K'] [DecidableEq K] [DecidableEq K']
    (R : Matrix (K × K') (K × K') ℂ) (i : I ≃ K) (j : J ≃ K') (a : A' ≃ A) (b : B' ≃ B)
    (E : A → Matrix K K ℂ) (F : B → Matrix K' K' ℂ) (L : A → B → Prop) :
    loss (R.submatrix (i.prodCongr j) (i.prodCongr j)) (fun s => (E (a s)).submatrix i i)
      (fun t => (F (b t)).submatrix j j) (fun s t => L (a s) (b t)) = loss R E F L := by
  classical
  unfold loss
  rw [← a.sum_comp]
  refine sum_congr rfl fun s _ => ?_
  rw [← b.sum_comp]
  refine sum_congr rfl fun t _ => ?_
  have : pr (R.submatrix (i.prodCongr j) (i.prodCongr j))
      ((E (a s)).submatrix i i ⊗ₖ (F (b t)).submatrix j j) = pr R (E (a s) ⊗ₖ F (b t)) := by
    unfold pr
    rw [show (E (a s)).submatrix i i ⊗ₖ (F (b t)).submatrix j j =
      (E (a s) ⊗ₖ F (b t)).submatrix (i.prodCongr j) (i.prodCongr j) from rfl,
      Matrix.submatrix_mul_equiv]
    exact congrArg _ ((i.prodCongr j).sum_comp fun x => (R * (E (a s) ⊗ₖ F (b t))) x x)
  rw [this]

theorem reindex_measurement {K : Type} [Fintype K] [DecidableEq K] {E : A → Matrix K K ℂ}
    (h : Measurement E) (i : I ≃ K) (a : A' ≃ A) :
    Measurement fun s => (E (a s)).submatrix i i := by
  refine ⟨fun s => (h.1 _).submatrix _,?_⟩
  rw [a.sum_comp fun s => (E s).submatrix i i]
  have := congrArg (fun M : Matrix K K ℂ => M.submatrix i i) h.2
  simp only [Matrix.submatrix_one_equiv] at this
  rw [← this]
  ext u v; simp [Matrix.sum_apply]

theorem tens_measurement {E : A → Matrix I I ℂ} (h : Measurement E) (k : ℕ) :
    Measurement (fun a : Fin k → A => Perfect.tens fun r => E (a r)) := by
  classical
  refine ⟨fun a => Perfect.tens_psd fun r => h.1 _,?_⟩
  rw [← Perfect.tens_one]
  ext x y
  simp only [Matrix.sum_apply,Perfect.tens]
  rw [← Fintype.prod_sum (fun r z => E z (x r) (y r))]
  refine prod_congr rfl fun r _ => ?_
  rw [← h.2,Matrix.sum_apply]

theorem loss_sum {C : Type} [Fintype C] (R : C → Matrix (I × J) (I × J) ℂ) (E : A → Matrix I I ℂ)
    (F : B → Matrix J J ℂ) (L : A → B → Prop) :
    loss (∑ c, R c) E F L = ∑ c, loss (R c) E F L := by
  classical
  unfold loss
  symm
  calc _ = ∑ a, ∑ c, ∑ b, (if L a b then pr (R c) (E a ⊗ₖ F b) else 0) := sum_comm
    _ = _ := sum_congr rfl fun a _ => by
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      split_ifs with h
      · simp only [pr,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum]
      · simp

/-- A bound for product states is a bound for separable states, whatever the names of the levels and
of the answers. -/
theorem passes_of {M N : ℕ} {R : Matrix (I × J) (I × J) ℂ} (i : Fin M ≃ I) (j : Fin N ≃ J)
    {E : A → Matrix I I ℂ} {F : B → Matrix J J ℂ} (hE : Measurement E) (hF : Measurement F)
    (L : A → B → Prop) {δ : ℝ} (hl : loss R E F L ≤ δ)
    (hs : ∀ α β, α.PosSemidef → β.PosSemidef →
      (1 - δ) * (α.trace.re * β.trace.re) ≤ loss (α ⊗ₖ β) E F L) :
    Passes δ (R.submatrix (i.prodCongr j) (i.prodCongr j)) := by
  let a := (Fintype.equivFin A).symm
  let b := (Fintype.equivFin B).symm
  refine ⟨_,_,_,_,reindex_measurement hE i a,reindex_measurement hF j b,
    fun s t => L (a s) (b t),(loss_reindex R i j a b E F L).trans_le hl,?_⟩
  rintro σ hσ ⟨C,_,α,β,hα,hβ,rfl⟩
  have t : ∑ c, (α c).trace.re * (β c).trace.re = 1 := by
    have := congrArg Complex.re hσ.2
    rw [Matrix.trace_sum,Complex.re_sum,Complex.one_re] at this
    rw [← this]
    refine sum_congr rfl fun c _ => ?_
    rw [Matrix.trace_kronecker,trace_real (hα c),trace_real (hβ c),← Complex.ofReal_mul,
      Complex.ofReal_re,Complex.ofReal_re,Complex.ofReal_re]
  rw [loss_sum,show 1-δ = ∑ c, (1-δ) * ((α c).trace.re * (β c).trace.re) by
    rw [← mul_sum,t,mul_one]]
  refine sum_le_sum fun c _ => ?_
  have e := hs ((α c).submatrix i.symm i.symm) ((β c).submatrix j.symm j.symm)
    ((hα c).submatrix _) ((hβ c).submatrix _)
  rw [show ((α c).submatrix i.symm i.symm).trace = (α c).trace from
      i.symm.sum_comp fun x => α c x x,
    show ((β c).submatrix j.symm j.symm).trace = (β c).trace from
      j.symm.sum_comp fun x => β c x x,← loss_reindex _ i j a b] at e
  refine e.trans_eq ?_
  congr 1
  ext x y; simp [kroneckerMap_apply]

/-- **Copies of an entangled state pass a test that every separable state fails.** -/
theorem passes_power {ρ : Mat (Fin m × Fin n)} (hρ : density ρ) (he : ¬Locc.Separable ρ) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ k, Passes (θ^k) (flat k ρ) := by
  have hn : Nonempty (Fin m × Fin n) := by
    by_contra h
    let _ := not_nonempty_iff.mp h
    exact one_ne_zero (hρ.2.symm.trans (by simp [trace]))
  have : Nonempty (Fin m) := ⟨hn.some.1⟩
  have : Nonempty (Fin n) := ⟨hn.some.2⟩
  obtain ⟨A,B,_,_,E,F,q,θ,mE,mF,h0,h1,h⟩ := power_test hρ.1 hρ.2
    (fun h => he ((separable_iff_hull hρ.2).mpr h))
  exact ⟨θ,h0,h1,fun k => passes_of finFunctionFinEquiv.symm finFunctionFinEquiv.symm
    (tens_measurement mE k) (tens_measurement mF k) _ (h k).1 (h k).2⟩

/-- Copies of copies are copies. -/
def merge (m k l : ℕ) : (Fin l → Fin (m^k)) ≃ (Fin (l*k) → Fin m) :=
  (Equiv.piCongrRight fun _ => finFunctionFinEquiv.symm).trans
    ((Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl _)))

theorem conclusion_of_flat {ρ : Mat (Fin m × Fin n)} (hk : 0 < k) (h : Conclusion (flat k ρ)) :
    Conclusion ρ := by
  obtain ⟨l,X,Y,A,B,hl,hX,hY,E,F,hE,hF,hn⟩ := h
  refine ⟨l*k,X,Y,A,B,Nat.mul_pos hl hk,hX,hY,
    fun x a => (E x a).submatrix (merge m k l).symm (merge m k l).symm,
    fun y b => (F y b).submatrix (merge n k l).symm (merge n k l).symm,
    fun x => reindex_measurement (hE x) (merge m k l).symm (Equiv.refl _),
    fun y => reindex_measurement (hF y) (merge n k l).symm (Equiv.refl _),fun ht => hn ?_⟩
  convert ht using 5 with x y a b
  have e : copies (flat k ρ) l = (copies ρ (l*k)).submatrix
      ((merge m k l).prodCongr (merge n k l)) ((merge m k l).prodCongr (merge n k l)) := by
    ext x y
    simp only [copies,flat,Matrix.submatrix_apply,Matrix.of_apply]
    rw [← finProdFinEquiv.prod_comp,Fintype.prod_prod_type]
    refine prod_congr rfl fun r _ => prod_congr rfl fun s _ => ?_
    simp [merge]
  have t (M : Mat (Copies m n (l*k))) : M.trace = (M.submatrix
      ((merge m k l).prodCongr (merge n k l)) ((merge m k l).prodCongr (merge n k l))).trace :=
    (((merge m k l).prodCongr (merge n k l)).sum_comp fun x => M x x).symm
  have g : ((E x a).submatrix (merge m k l).symm (merge m k l).symm ⊗ₖ
      (F y b).submatrix (merge n k l).symm (merge n k l).symm).submatrix
      ((merge m k l).prodCongr (merge n k l)) ((merge m k l).prodCongr (merge n k l)) =
      E x a ⊗ₖ F y b := by
    ext x y; simp [kroneckerMap_apply]
  rw [t,e,← Matrix.submatrix_mul_equiv _ _ _ ((merge m k l).prodCongr (merge n k l)) _,g]

/-- **N12 is a stability question.** Fix `δ` between `0` and `1/2`. Every entangled state is
many-copy Bell nonlocal if and only if this holds for the positive definite states, undetected by
filtered realignment, that lose some test with probability at most `δ` which every separable state
loses with probability at least `1 - δ`. -/
theorem manyCopyNonlocality_iff_passes {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1/2) :
    manyCopyNonlocality ↔ ∀ m n : ℕ, ∀ ρ : Mat (Fin m × Fin n), density ρ → ρ.PosDef →
      ¬Gain ρ → Passes δ ρ → Conclusion ρ := by
  constructor
  · rintro h m n ρ hρ _ _ ⟨A,B,E,F,_,_,L,hl,hs⟩
    refine h m n ρ hρ fun he => ?_
    have := hs ρ hρ he
    linarith
  · rw [manyCopyNonlocality_iff_full_rank_gain]
    intro h m n ρ hρ hp he _
    obtain ⟨θ,t0,t1,ht⟩ := passes_power hρ he
    obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one h0 t1
    have hs : θ^(k+1) ≤ δ := by
      rw [pow_succ]; nlinarith [pow_nonneg t0 k]
    have hd := flat_density hρ (k+1)
    have hc : Conclusion (flat (k+1) ρ) := by
      by_cases g : Gain (flat (k+1) ρ)
      · exact manyCopyNonlocality_of_gain hd g
      refine h _ _ _ hd ((pile_pd hp (k+1)).submatrix (Equiv.injective _)) g ?_
      obtain ⟨A,B,E,F,hE,hF,L,hl,hs'⟩ := ht (k+1)
      exact ⟨A,B,E,F,hE,hF,L,hl.trans hs,fun σ a b => (by linarith : 1-δ ≤ 1-θ^(k+1)).trans (hs' σ a b)⟩
    exact conclusion_of_flat (Nat.succ_pos k) hc

end
end Theory.BellSigns.TestGap
