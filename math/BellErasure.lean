import math.BellLocalTables

/-!
# Turning a small positive contribution into a local table

A fixed finite collection of Bob responses can carry the active terms.
Alice uses the unused probability for her response on the erased flag.
The residual Bob response uses the setting-independent Bob marginal.
-/

namespace Theory.BellSigns
open Finset Matrix
open scoped Kronecker ComplexOrder MatrixOrder
noncomputable section

variable {X Y A B D : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [Nonempty X] [Nonempty Y]

theorem shared_sum {p : X → Y → A → B → ℝ} (hp : ∀ x y, ∑ a, ∑ b, p x y a b = 1)
    (f : D → X → A → ℝ) (g : D → Y → B → ℝ) (s t : D → ℝ)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hf : ∀ i x a, 0 ≤ f i x a)
    (hg : ∀ i y b, 0 ≤ g i y b) (hsf : ∀ i x, ∑ a, f i x a = s i)
    (htg : ∀ i y, ∑ b, g i y b = t i)
    (he : ∀ x y a b, p x y a b = ∑ i, f i x a * g i y b) : Shared p := by
  have hw : ∑ i, s i * t i = 1 := by
    let x : X := Classical.arbitrary _
    let y : Y := Classical.arbitrary _
    have h := hp x y
    simp_rw [he] at h
    rw [sum_comm] at h
    simp_rw [sum_comm (s := (univ : Finset A)) (t := (univ : Finset D))] at h
    rw [sum_comm] at h
    simpa only [← sum_mul,hsf,← mul_sum,htg] using h
  refine Shared.mix (fun i => s i * t i) (fun i => (mul_pos (hs _) (ht _)).le) hw
    (fun i x y a b => (f i x a / s i) * (g i y b / t i)) (fun i => shared_product _ _ ?_ ?_) ?_
  · exact ⟨fun x a => div_nonneg (hf _ _ _) (hs _).le,
      fun x => by rw [← sum_div,hsf,div_self (hs i).ne']⟩
  · exact ⟨fun y b => div_nonneg (hg _ _ _) (ht _).le,
      fun y => by rw [← sum_div,htg,div_self (ht i).ne']⟩
  · intro x y a b
    rw [he]
    refine sum_congr rfl fun i _ => ?_
    have := hs i
    have := ht i
    field_simp

theorem shared_padded {p : X → Y → A → B → ℝ} (hp : ∀ x y, ∑ a, ∑ b, p x y a b = 1)
    (m : Y → B → ℝ) (hm : ∀ x y b, ∑ a, p x y a b = m y b)
    (f : X → A → ℝ) (hf : Distribution f)
    (c : D → X → A → ℝ) (hc : ∀ i x a, 0 ≤ c i x a)
    (g : D → Y → B → ℝ) (hg : ∀ i y b, 0 ≤ g i y b)
    (t : D → ℝ) (ht : ∀ i, 0 < t i) (hs : ∀ i y, ∑ b, g i y b = t i)
    {C : ℝ} (hC : 0 < C) (ha : ∀ i x, ∑ a, c i x a ≤ C)
    (hb : ∀ y b, C * ∑ i, g i y b ≤ m y b) (hr : C * ∑ i, t i < 1)
    (e : ∀ x y a b, p x y a b =
      ∑ i, c i x a * g i y b + f x a * (m y b - ∑ i, (∑ a', c i x a') * g i y b)) :
    Shared p := by
  let F (i : Option D) (x : X) (a : A) := i.elim (f x a)
    (fun j => c j x a + (C - ∑ a', c j x a') * f x a)
  let G (i : Option D) (y : Y) (b : B) := i.elim (m y b - C * ∑ j, g j y b)
    (fun j => g j y b)
  let s (i : Option D) := i.elim 1 (fun _ => C)
  let u (i : Option D) := i.elim (1-C * ∑ j, t j) t
  refine shared_sum hp F G s u ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (_|i)
    · exact one_pos
    · exact hC
  · rintro (_|i)
    · exact sub_pos.mpr hr
    · exact ht i
  · rintro (_|i) x a
    · exact hf.1 x a
    · exact add_nonneg (hc _ _ _) (mul_nonneg (sub_nonneg.mpr (ha _ _)) (hf.1 _ _))
  · rintro (_|i) y b
    · exact sub_nonneg.mpr (hb _ _)
    · exact hg _ _ _
  · rintro (_|i) x
    · exact hf.2 x
    · simp only [F,s,Option.elim_some,sum_add_distrib,← mul_sum,hf.2,mul_one]
      ring
  · rintro (_|i) y
    · have hy : ∑ b, m y b = 1 := by
        let x : X := Classical.arbitrary _
        simp_rw [← hm x]
        rw [sum_comm,hp]
      simp only [G,u,Option.elim_none,sum_sub_distrib,← mul_sum,hy]
      rw [sum_comm]
      simp_rw [hs]
    · exact hs i y
  · intro x y a b
    rw [e,Fintype.sum_option]
    simp only [F,G,Option.elim_none,Option.elim_some,add_mul,sum_add_distrib]
    have eq : (∑ i, (C - ∑ a', c i x a') * f x a * g i y b) =
        f x a * (C * ∑ i, g i y b - ∑ i, (∑ a', c i x a') * g i y b) := by
      rw [mul_sum,← sum_sub_distrib,mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [eq]
    ring

end
end Theory.BellSigns

/-!
# Finite positive decompositions for a full-rank state
-/

namespace Theory.BellSigns
open Finset Matrix
open scoped Kronecker ComplexOrder MatrixOrder
noncomputable section

variable {I J D : Type} [Fintype I] [Fintype J] [Fintype D]
variable (R : Matrix (I × J) (I × J) ℂ)

theorem expect_smul (A : Matrix I I ℂ) (B : Matrix J J ℂ) (c : ℝ) :
    expectPair R (c • A) B = c * expectPair R A B := by
  rw [expectPair,expectPair,smul_kronecker,Matrix.mul_smul,trace_smul,Complex.real_smul,
    Complex.re_ofReal_mul]

theorem expect_smul' (A : Matrix I I ℂ) (B : Matrix J J ℂ) (c : ℝ) :
    expectPair R A (c • B) = c * expectPair R A B := by
  rw [expectPair,expectPair,kronecker_smul,Matrix.mul_smul,trace_smul,Complex.real_smul,
    Complex.re_ofReal_mul]

theorem expect_sum (A : D → Matrix I I ℂ) (B : Matrix J J ℂ) :
    ∑ i, expectPair R (A i) B = expectPair R (∑ i, A i) B := by
  have e : (∑ i, A i) ⊗ₖ B = ∑ i, A i ⊗ₖ B := by
    ext; simp only [kroneckerMap_apply,Matrix.sum_apply,sum_mul]
  simp only [expectPair,e,Matrix.mul_sum,trace_sum,Complex.re_sum]

theorem expect_sum' (A : Matrix I I ℂ) (B : D → Matrix J J ℂ) :
    ∑ i, expectPair R A (B i) = expectPair R A (∑ i, B i) := by
  have e : A ⊗ₖ (∑ i, B i) = ∑ i, A ⊗ₖ B i := by
    ext; simp only [kroneckerMap_apply,Matrix.sum_apply,mul_sum]
  simp only [expectPair,e,Matrix.mul_sum,trace_sum,Complex.re_sum]

theorem expect_nonneg (hR : R.PosSemidef) {A : Matrix I I ℂ} {B : Matrix J J ℂ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) : 0 ≤ expectPair R A B :=
  trace_psd hR (ha.kronecker hb)

variable {R}

theorem finite_expansion {u : Finset (Matrix I I ℂ)}
    (hu : states I ⊆ convexHull ℝ (u : Set (Matrix I I ℂ))) {A : Matrix I I ℂ}
    (ha : A.PosSemidef) :
    ∃ c : u → ℝ, (∀ j, 0 ≤ c j) ∧ ∑ j, c j = A.trace.re ∧ ∑ j, c j • j.val = A := by
  classical
  by_cases h : A = 0
  · exact ⟨fun _ => 0,by simp,by simp [h],by simp [h]⟩
  obtain ⟨w,hw,hw',he⟩ := Finset.mem_convexHull.mp (hu (normalize ha h))
  rw [u.centerMass_eq_of_sum_1 id hw'] at he
  have ht := trace_positive ha h
  refine ⟨fun i => A.trace.re * w i,fun i => mul_nonneg ht.le (hw _ i.2),?_,?_⟩
  · simp only [← mul_sum,Finset.sum_coe_sort,hw',mul_one]
  · simp only [mul_smul,← smul_sum]
    rw [← Finset.sum_coe_sort] at he
    simp only [id_eq] at he
    rw [he,smul_inv_smul₀ ht.ne']

theorem positive_response {A : Matrix I I ℂ} (h : ∀ B ∈ states J, 0 < expectPair R A B)
    {B : Matrix J J ℂ} (hb : B.PosSemidef) (hn : B ≠ 0) : 0 < expectPair R A B := by
  have hp := h _ (normalize hb hn)
  rw [expect_smul'] at hp
  exact pos_of_mul_pos_right hp (inv_pos.mpr (trace_positive hb hn)).le

theorem valid_response {A : Matrix I I ℂ} (h : ∀ B ∈ states J, 0 < expectPair R A B)
    {B : Matrix J J ℂ} (hb : B.PosSemidef) : 0 ≤ expectPair R A B := by
  by_cases hn : B = 0
  · simp [hn,expectPair]
  exact (positive_response h hb hn).le

theorem finite_budget [DecidableEq J] [Nonempty J] (R : Matrix (I × J) (I × J) ℂ)
    (U : D → Matrix I I ℂ) :
    ∃ C : ℝ, 0 < C ∧ (∀ B : Matrix J J ℂ, B.PosSemidef →
      C * ∑ i, expectPair R (U i) B ≤ (2 * (Fintype.card J : ℝ))⁻¹ * B.trace.re) ∧
      C * ∑ i, expectPair R (U i) 1 < 1 := by
  let g (B : Matrix J J ℂ) := ∑ i, expectPair R (U i) B
  have hg : Continuous g := by
    simp only [g,expectPair,trace,diag_apply,Matrix.mul_apply,kroneckerMap_apply]
    fun_prop
  obtain ⟨M,hM⟩ := (states_compact J).bddAbove_image hg.continuousOn
  have hd : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  let a := (2 * (Fintype.card J : ℝ))⁻¹
  have ha : 0 < a := by unfold a; positivity
  let C := a / max M 1
  have hc : 0 < C := by unfold C; positivity
  have hB (B : Matrix J J ℂ) (hb : B.PosSemidef) : C * g B ≤ a * B.trace.re := by
    by_cases hn : B = 0
    · simp [hn,g,expectPair]
    have ht := trace_positive hb hn
    have he : g (B.trace.re⁻¹ • B) ≤ M :=
      hM (Set.mem_image_of_mem _ (normalize hb hn))
    simp only [g,expect_smul',← mul_sum] at he
    have h : g B ≤ B.trace.re * max M 1 :=
      (inv_mul_le_iff₀ ht).mp (he.trans (le_max_left _ _))
    refine (mul_le_mul_of_nonneg_left h hc.le).trans_eq ?_
    unfold C
    have := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    field_simp
  refine ⟨C,hc,hB,(hB 1 PosSemidef.one).trans_lt ?_⟩
  simp only [trace_one,Complex.natCast_re,a]
  field_simp
  norm_num

end
end Theory.BellSigns

/-!
# A one-sided erasure lemma for arbitrary joint POVMs

For a fixed positive definite contribution R, a sufficiently small filter
on Alice's side makes it compatible with a local model once a product
flag is added. The smallness threshold is uniform over all finite families
of settings and all numbers of outcomes.
-/

namespace Theory.BellSigns
open Finset Matrix
open scoped Kronecker ComplexOrder MatrixOrder
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def padded (R : Matrix (I × J) (I × J) ℂ) (P A : Matrix I I ℂ) (c : ℝ) :=
  c • (P ⊗ₖ (1 : Matrix J J ℂ) + compress R A 1)

omit [DecidableEq I] in
theorem padded_eval (R : Matrix (I × J) (I × J) ℂ) (P A : Matrix I I ℂ) (c : ℝ)
    (E : Matrix I I ℂ) (F : Matrix J J ℂ) :
    expectPair (padded R P A c) E F =
      c * ((P * E).trace * F.trace).re + expectPair R (c • (Aᴴ * E * A)) F := by
  rw [expect_smul]
  have he := expect_pullback R A (1 : Matrix J J ℂ) E F
  simp only [conjTranspose_one,Matrix.one_mul,Matrix.mul_one] at he
  rw [← he,padded,expectPair,expectPair,Matrix.smul_mul,Matrix.add_mul,
    trace_smul,Complex.real_smul,Complex.re_ofReal_mul,trace_add,Complex.add_re,mul_add,
    ← mul_kronecker_mul,trace_kronecker,Matrix.one_mul]

theorem measurement_total {X Y : Type} [Fintype X] [Fintype Y]
    {S : Matrix (I × J) (I × J) ℂ} (hS : S.trace = 1)
    {E : X → Matrix I I ℂ} {F : Y → Matrix J J ℂ}
    (he : Measurement E) (hf : Measurement F) :
    ∑ a, ∑ b, expectPair S (E a) (F b) = 1 := by
  simp only [expect_sum',expect_sum,he.2,hf.2]
  rw [expectPair,one_kronecker_one,Matrix.mul_one,hS,Complex.one_re]

omit [DecidableEq J] in
theorem expand_measurement {X A : Type} [Fintype A] (E : X → A → Matrix I I ℂ)
    (he : ∀ x, Measurement (E x)) (V : Matrix I I ℂ) {c : ℝ} (hc : 0 < c)
    {u : Finset (Matrix I I ℂ)} (hu : states I ⊆ convexHull ℝ (u : Set (Matrix I I ℂ))) :
    ∃ f : u → X → A → ℝ, (∀ i x a, 0 ≤ f i x a) ∧
      (∀ i x, ∑ a, f i x a ≤ c * (Vᴴ * V).trace.re) ∧
      ∀ x a, ∑ i : u, f i x a • i.val = c • (Vᴴ * E x a * V) := by
  choose f hp hs h using fun x a =>
    finite_expansion hu ((((he x).1 a).conjTranspose_mul_mul_same V).smul hc.le)
  refine ⟨fun i x a => f x a i,fun i x a => hp _ _ _,?_,h⟩
  intro i x
  refine (sum_le_sum fun a _ => single_le_sum (f := f x a) (fun j _ => hp _ _ _)
    (mem_univ i)).trans_eq ?_
  simp only [hs]
  rw [← Complex.re_sum,← trace_sum,← smul_sum,← Matrix.sum_mul,← Matrix.mul_sum,
    (he x).2,Matrix.mul_one,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]

omit [DecidableEq J] in
theorem erased_response {X A : Type} [Fintype A] (E : X → A → Matrix I I ℂ)
    (he : ∀ x, Measurement (E x)) {P : Matrix I I ℂ} (hP : P.PosSemidef) (ht : P.trace = 1) :
    Distribution (fun x a => (P * E x a).trace.re) := by
  refine ⟨fun x a => trace_psd hP ((he x).1 a),?_⟩
  intro x
  rw [← Complex.re_sum,← trace_sum,← Matrix.mul_sum,(he x).2,Matrix.mul_one,ht,Complex.one_re]

theorem small_padded [Nonempty J] {R : Matrix (I × J) (I × J) ℂ} (hR : R.PosDef) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P V : Matrix I I ℂ) (c : ℝ), P.PosSemidef → P.trace = 1 →
      0 < c → (2 * (Fintype.card J : ℝ))⁻¹ ≤ c → c * (Vᴴ * V).trace.re ≤ C →
      (padded R P V c).trace = 1 → Local (padded R P V c) := by
  classical
  obtain ⟨u,hu,hw⟩ := finite_enclosure hR
  obtain ⟨C,hC,hb,ht⟩ := finite_budget R (fun i : u => i.val)
  refine ⟨C,hC,?_⟩
  intro P V c hP hpt hc hc' hv hS X Y A B hx hy E F he hf
  let _ : NeZero X := ⟨hx.ne'⟩
  let _ : NeZero Y := ⟨hy.ne'⟩
  let S := padded R P V c
  let m (y : Fin Y) (b : Fin B) := expectPair S 1 (F y b)
  let f (x : Fin X) (a : Fin A) := (P * E x a).trace.re
  let g (i : u) (y : Fin Y) (b : Fin B) := expectPair R i.val (F y b)
  obtain ⟨w,hp,ha,e⟩ := expand_measurement E he V hc hu
  have hg (i : u) (y : Fin Y) (b : Fin B) : 0 ≤ g i y b :=
    valid_response (hw _ i.property) ((hf y).1 b)
  have hm (x : Fin X) (y : Fin Y) (b : Fin B) :
      ∑ a, expectPair S (E x a) (F y b) = m y b := by
    rw [expect_sum,(he x).2]
  have heq (x : Fin X) (y : Fin Y) (a : Fin A) (b : Fin B) :
      expectPair S (E x a) (F y b) = (∑ i, w i x a * g i y b) + f x a * (c * (F y b).trace.re) := by
    have he' := congrArg (fun M => expectPair R M (F y b)) (e x a)
    simp only [← expect_sum,expect_smul] at he'
    rw [show S = _ from (rfl : S = padded R P V c),padded_eval,expect_smul,← he',
      trace_real ((hf y).1 b),Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    unfold f g
    ring
  have hd := erased_response E he hP hpt
  refine shared_padded (fun x y => measurement_total hS (he x) (hf y)) m hm f hd w hp g hg
    (fun i => expectPair R i.val 1) (fun i => positive_response (hw _ i.property)
      PosSemidef.one one_ne_zero) ?_ hC (fun i x => (ha i x).trans hv) ?_ ht ?_
  · intro i y
    unfold g
    rw [expect_sum',(hf y).2]
  · intro y b
    refine (hb (F y b) ((hf y).1 b)).trans ?_
    refine (mul_le_mul_of_nonneg_right hc' (Complex.nonneg_iff.mp ((hf y).1 b).trace_nonneg).1).trans ?_
    unfold m S
    rw [padded_eval,Matrix.mul_one,hpt,one_mul]
    exact le_add_of_nonneg_right (expect_nonneg _ hR.posSemidef
      ((PosSemidef.one.conjTranspose_mul_mul_same V).smul hc.le) ((hf y).1 b))
  · intro x y a b
    have hsum : m y b = (∑ i, (∑ a', w i x a') * g i y b) + c * (F y b).trace.re := by
      rw [← hm x]
      simp only [heq,sum_add_distrib,← sum_mul]
      rw [sum_comm,show ∑ a, f x a = 1 from hd.2 x,one_mul]
      simp only [sum_mul]
    rw [heq,hsum,add_sub_cancel_left]

end
end Theory.BellSigns
