import math.BellSignBounds

/-!
# Bell bounds for mixtures of rectangles

A local table restricted to one answer per party is a normalized mixture
of products f(x)g(y), with each factor between zero and one. The estimate
below uses the probability of that answer as part of the tested data.
-/

namespace Theory.BellSigns
open Finset
open scoped BigOperators
noncomputable section

variable {I J X Y : Type}

def Mixture (p : X → Y → ℝ) : Prop :=
  ∃ (n : ℕ) (w : Fin n → ℝ) (f : Fin n → X → ℝ) (g : Fin n → Y → ℝ),
    (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
    (∀ i x, f i x ∈ Set.Icc (0:ℝ) 1) ∧ (∀ i y, g i y ∈ Set.Icc (0:ℝ) 1) ∧
    ∀ x y, p x y = ∑ i, w i * (f i x * g i y)

variable [Fintype X] [Fintype Y] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def average (p : X → Y → ℝ) := 𝔼 x, 𝔼 y, p x y

def decode (p : Setting I → Setting J → ℝ) (i : I × I) (j : J × J) : ℂ :=
  𝔼 x, 𝔼 y, (feature x i.swap * feature y j.swap) * (p x y : ℂ)

theorem mixture_avg {n : ℕ} (w : Fin n → ℝ) (f : Fin n → X → ℝ) (g : Fin n → Y → ℝ) :
    average (fun x y => ∑ i, w i * (f i x * g i y)) = ∑ i, w i * (freq (f i) * freq (g i)) := by
  simp only [average,freq,expect_sum_comm,← mul_expect,← expect_mul]

theorem mixture_decode {n : ℕ} (w : Fin n → ℝ)
    (f : Fin n → Setting I → ℝ) (g : Fin n → Setting J → ℝ)
    (T : I × I → J × J → ℂ) :
    pairing T (decode (fun x y => ∑ i, w i * (f i x * g i y))) =
      ∑ i, (w i : ℂ) * pairing T
        (fun a b => response (f i) a.swap * response (g i) b.swap) := by
  have e (a : I × I) (b : J × J) :
      decode (fun x y => ∑ i, w i * (f i x * g i y)) a b =
        ∑ i, (w i : ℂ) * (response (f i) a.swap * response (g i) b.swap) := by
    simp only [decode,response,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum,expect_sum_comm,
      expect_mul_expect]
    simp only [mul_expect]
    apply sum_congr rfl; intro i _
    apply expect_congr rfl; intro x _
    apply expect_congr rfl; intro y _
    ring
  unfold pairing
  simp_rw [e,mul_sum]
  rw [sum_comm (f := fun i a => ∑ b, (w i : ℂ) * _)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun b _ => mul_left_comm _ _ _

omit [DecidableEq I] in
theorem size_swap (v : I × I → ℂ) : size (fun i : I × I => v i.swap) = size v := by
  unfold size mass
  exact congrArg Real.sqrt (Fintype.sum_equiv (Equiv.prodComm I I) _ _ fun _ => rfl)

def errorTerm (r : ℕ) (t : ℝ) := loss r ^ 2 / t ^ (2*r)

theorem rectangle {T : I × I → J × J → ℂ} (ht : Contractive T)
    (f : Setting I → ℝ) (g : Setting J → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (hg : ∀ y, g y ∈ Set.Icc (0:ℝ) 1)
    {r : ℕ} (hr : 0 < r) {t : ℝ} (h : 0 < t) (he : errorTerm r t ≤ 1) :
    ‖pairing T (fun a b => response f a.swap * response g b.swap)‖ ≤
      t^2 * (freq f * freq g + 3 * errorTerm r t) := by
  have a : freq f ≤ 1 := expect_le univ_nonempty (fun x _ => (hf x).2)
  have b : freq g ≤ 1 := expect_le univ_nonempty (fun x _ => (hg x).2)
  have h0 : 0 ≤ errorTerm r t := by unfold errorTerm; positivity
  have hf' : 0 ≤ freq f := expect_nonneg (fun x _ => (hf x).1)
  refine (ht.bilinear _ _).trans ?_
  rw [size_swap,size_swap]
  refine (mul_le_mul (bound f hf hr h) (bound g hg hr h) (size_nonneg _)
    (mul_nonneg h.le (add_nonneg hf' h0))).trans ?_
  change t * (freq f + errorTerm r t) * (t * (freq g + errorTerm r t)) ≤ _
  rw [mul_mul_mul_comm,← pow_two]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right a h0, mul_le_mul_of_nonneg_right b h0,
    mul_le_mul_of_nonneg_right he h0]

theorem Mixture.estimate {T : I × I → J × J → ℂ} (ht : Contractive T)
    {p : Setting I → Setting J → ℝ} (hp : Mixture p)
    {r : ℕ} (hr : 0 < r) {t : ℝ} (h : 0 < t) (he : errorTerm r t ≤ 1) :
    ‖pairing T (decode p)‖ ≤ t^2 * (average p + 3 * errorTerm r t) := by
  obtain ⟨n,w,f,g,hw,hw',hf,hg,hp⟩ := hp
  rw [show p = _ from funext fun x => funext (hp x),mixture_decode,mixture_avg]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, w i * (t^2 * (freq (f i) * freq (g i) + 3 * errorTerm r t)) := by
      apply sum_le_sum; intro i _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (rectangle ht (f i) (g i) (hf i) (hg i) hr h he) (hw i)
    _ = _ := by
      simp_rw [← mul_assoc, mul_comm _ (t^2),mul_assoc (t^2),← mul_sum,mul_add,
        sum_add_distrib,← sum_mul,hw',one_mul]
      simp only [mul_add,mul_assoc]

end
end Theory.BellSigns

/-!
# Finite sign probes for the entries of a bipartite matrix

A setting gives a vector whose coordinates are s + c t, where s,t are
independent signs and c is either 1 or i. The two phases cancel the
transposed term in the complex polarization formula.
-/

namespace Theory.BellSigns
open Finset Matrix
open scoped BigOperators ComplexConjugate Kronecker ComplexOrder MatrixOrder
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def wave (x : Setting I) (i : I) : ℂ :=
  sign x.2.1 i + phase x.1 * sign x.2.2 i

def raw (x : Setting I) : Matrix I I ℂ := vecMulVec (wave x) (star (wave x))

omit [Fintype I] [DecidableEq I] in
theorem wave_le (x : Setting I) (i : I) : ‖wave x i‖ ≤ 2 := by
  unfold wave
  refine (norm_add_le _ _).trans ?_
  simp [Real.norm_eq_abs]; norm_num

omit [Fintype I] [DecidableEq I] in
theorem raw_apply (x : Setting I) (u v : I) :
    raw x u v = wave x u * conj (wave x v) := by
  simp [raw,vecMulVec]

private theorem phase_one (b : Bool) : phase b * conj (phase b) = 1 := by
  rw [Complex.mul_conj',phase_norm]; norm_num

private theorem avg_phase_sq : (𝔼 b, phase b ^ 2) = 0 := by
  rw [expect_eq_sum_div_card,Fintype.sum_bool]
  simp [phase,Complex.I_sq]

private theorem avg_sign (i : I) : (𝔼 s, (sign s i : ℂ)) = 0 := by
  rw [← Complex.ofReal_expect,sign_avg,Complex.ofReal_zero]

private theorem avg_pair (i j : I) :
    (𝔼 s, (sign s i : ℂ) * sign s j) = if i = j then 1 else 0 := by
  simp_rw [← Complex.ofReal_mul,← Complex.ofReal_expect,sign_pair]
  split <;> simp

theorem raw_avg (u v : I) :
    (𝔼 x, raw x u v) = 2 * (if u = v then 1 else 0) := by
  have e (b : Bool) (s t : Cube I) :
      raw (b,s,t) u v = (sign s u : ℂ) * sign s v +
        (sign t u : ℂ) * sign t v +
        conj (phase b) * ((sign s u : ℂ) * sign t v) +
        phase b * ((sign s v : ℂ) * sign t u) := by
    simp only [raw_apply,wave,map_add,map_mul,Complex.conj_ofReal]
    linear_combination (sign t u : ℂ) * sign t v * phase_one b
  rw [independent]
  simp only [independent (ι := Cube I) (κ := Cube I),e,expect_add_distrib,
    ← mul_expect,avg_sign,avg_pair,Fintype.expect_const,mul_zero,add_zero]
  ring

theorem raw_entry (i j u v : I) :
    (𝔼 x, feature x (i,j) * raw x u v) =
      (if i = u then 1 else 0) * (if j = v then 1 else 0) := by
  let d (s : Cube I) (a b : I) : ℂ := (sign s a : ℂ) * sign s b
  have e (b : Bool) (s t : Cube I) :
      feature (b,s,t) (i,j) * raw (b,s,t) u v =
        (phase b * sign s i * sign s u * sign s v) * sign t j +
        (phase b * sign s i) * ((sign t j : ℂ) * sign t u * sign t v) +
        d s i u * d t j v + phase b ^ 2 * (d s i v * d t j u) := by
    simp only [raw_apply,wave,feature,map_add,map_mul,Complex.conj_ofReal,d]
    linear_combination
      (phase b * sign s i * sign t j * sign t u * sign t v +
        (sign s i : ℂ) * sign t j * sign s u * sign t v) * phase_one b
  have he (a b : I) : (𝔼 s, d s a b) = if a = b then 1 else 0 := avg_pair _ _
  rw [independent]
  simp only [independent (ι := Cube I) (κ := Cube I),e,expect_add_distrib,
    ← mul_expect,← expect_mul,he,avg_sign,avg_phase_sq,mul_zero,zero_mul,
    Fintype.expect_const,zero_add,add_zero]

/-- A pairing of operators, with both input indices in the original order. -/
def born (ρ : Matrix (I × J) (I × J) ℂ) (x : Setting I) (y : Setting J) : ℂ :=
  (ρ * (raw x ⊗ₖ raw y)).trace

omit [DecidableEq I] [DecidableEq J] in
theorem born_expand (ρ : Matrix (I × J) (I × J) ℂ) (x : Setting I) (y : Setting J) :
    born ρ x y = ∑ i : I × J, ∑ j : I × J,
      ρ i j * (raw x j.1 i.1 * raw y j.2 i.2) := by
  simp [born,trace,diag_apply,mul_apply,kroneckerMap_apply]

theorem born_avg (ρ : Matrix (I × J) (I × J) ℂ) :
    (𝔼 x, 𝔼 y, born ρ x y) = 4 * ρ.trace := by
  simp only [born_expand,expect_sum_comm,← mul_expect,← expect_mul,raw_avg]
  simp only [Fintype.sum_prod_type,trace,diag_apply,mul_ite,mul_zero,ite_mul,zero_mul,
    sum_ite_eq',mem_univ,ite_true]
  simp [mul_sum]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  ring

theorem born_entry (ρ : Matrix (I × J) (I × J) ℂ) (a : I × I) (b : J × J) :
    (𝔼 x, 𝔼 y, (feature x a.swap * feature y b.swap) * born ρ x y) = align ρ a b := by
  have e (x : Setting I) (y : Setting J) :
      (feature x a.swap * feature y b.swap) * born ρ x y =
        ∑ i : I × J, ∑ j : I × J,
          ρ i j * ((feature x a.swap * raw x j.1 i.1) * (feature y b.swap * raw y j.2 i.2)) := by
    simp only [born_expand,mul_sum]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    ring
  simp_rw [e]
  simp only [expect_sum_comm,← mul_expect,← expect_mul,Prod.swap,raw_entry]
  simp [Fintype.sum_prod_type,mul_ite,align]

end
end Theory.BellSigns

/-!
# Amplifying a strict realignment gap

The mean and a selected coefficient of the table each scale exponentially
in the copy count. A fixed even moment controls the large deviations well
enough to distinguish the two exponential rates, however small the gap.
-/

namespace Theory.BellSigns
open Finset Matrix
open scoped BigOperators
noncomputable section

theorem parameters {v u : ℝ} (hv : 0 < v) (hu : v < u) :
    ∃ k r : ℕ, ∃ t : ℝ, 0 < k ∧ 0 < r ∧ 0 < t ∧ errorTerm r t ≤ 1 ∧
      t^2 * (4*v^k + 3 * errorTerm r t) < u^k := by
  obtain ⟨b,hb,hbu⟩ := exists_between ((one_lt_div hv).mpr hu)
  have hb' : 0 < b := zero_lt_one.trans hb
  have hgap : 1 < u / (b*v) := (one_lt_div (by positivity)).mpr ((lt_div_iff₀ hv).mp hbu)
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (max 2 (2/v)) hb
  have hr1 : 2 < b^r := lt_of_le_of_lt (le_max_left _ _) hr
  have hr2 : 2 < b^r * v := (div_lt_iff₀ hv).mp (lt_of_le_of_lt (le_max_right _ _) hr)
  have hr0 : 0 < r := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,pow_zero] at hr1
    norm_num at hr1
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (max (loss r ^ 2) 7)
    (lt_min (show (1:ℝ) < 2 by norm_num) hgap)
  have hk1 : loss r ^ 2 < 2^k := (lt_of_le_of_lt (le_max_left _ _) hk).trans_le
    (pow_le_pow_left₀ (lt_min (by norm_num) (zero_lt_one.trans hgap)).le (min_le_left _ _) k)
  have hk2 : 7 < (u / (b*v))^k := (lt_of_le_of_lt (le_max_right _ _) hk).trans_le
    (pow_le_pow_left₀ (lt_min (by norm_num) (zero_lt_one.trans hgap)).le (min_le_right _ _) k)
  have hk0 : 0 < k := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,pow_zero] at hk2
    norm_num at hk2
  let t := Real.sqrt b ^ k
  have ht : 0 < t := by unfold t; positivity
  have ht2 : t ^ 2 = b ^ k := by
    unfold t
    rw [← pow_mul,mul_comm k, pow_mul,Real.sq_sqrt hb'.le]
  have htr : t ^ (2*r) = (b^r)^k := by
    rw [pow_mul,ht2,← pow_mul,← pow_mul,mul_comm k]
  have he : errorTerm r t ≤ v^k := by
    rw [errorTerm,htr,div_le_iff₀ (by positivity),mul_comm,← mul_pow]
    exact hk1.le.trans (pow_le_pow_left₀ (by norm_num) hr2.le _)
  refine ⟨k,r,t,hk0,hr0,ht,?_,?_⟩
  · rw [errorTerm,htr,div_le_iff₀ (by positivity),one_mul]
    exact hk1.le.trans (pow_le_pow_left₀ (by norm_num) hr1.le _)
  · rw [div_pow,lt_div_iff₀ (by positivity),mul_pow] at hk2
    rw [ht2]
    exact lt_of_le_of_lt (show b^k * (4*v^k + 3 * errorTerm r t) ≤ 7 * (b^k * v^k) by
      nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ b^k by positivity)]) hk2

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem encoded (p : Setting I → Setting J → ℝ) (σ : Matrix (I × J) (I × J) ℂ)
    (hp : ∀ x y, (p x y : ℂ) = born σ x y) :
    (average p : ℂ) = 4 * σ.trace ∧ decode p = align σ := by
  constructor
  · simp only [average,Complex.ofReal_expect,hp,born_avg]
  · funext a b
    simp only [decode,hp,born_entry]

theorem obstruction {T : I × I → J × J → ℂ} (ht : Contractive T)
    (σ : Matrix (I × J) (I × J) ℂ) {v : ℝ} (hv : 0 < v) (hs : σ.trace = (v : ℂ))
    (hu : v < ‖pairing T (align σ)‖) :
    ∃ k : ℕ, 0 < k ∧ ∀ (τ : Matrix ((Fin k → I) × (Fin k → J)) ((Fin k → I) × (Fin k → J)) ℂ),
      align τ = grouped (align σ) k → τ.trace = σ.trace ^ k →
      ∀ p, (∀ x y, ((p x y : ℝ) : ℂ) = born τ x y) → ¬ Mixture p := by
  obtain ⟨k,r,t,hk,hr,h,he,hgap⟩ := parameters hv hu
  refine ⟨k,hk,?_⟩
  intro τ ha hτ p hp hm
  obtain ⟨havg,hd⟩ := encoded p τ hp
  have hm' := hm.estimate (ht.grouped k) hr h he
  have hf : average p = 4*v^k := by
    apply Complex.ofReal_injective
    rw [havg,hτ,hs]
    push_cast
    rfl
  rw [hf,hd,ha,pairing_grouped,norm_pow] at hm'
  exact hgap.not_ge hm'

end
end Theory.BellSigns
