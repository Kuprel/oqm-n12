import math.BellStateGeometry

/-!
# Local tables with arbitrary finite index types
-/

namespace Theory.BellSigns
open Finset Matrix
open scoped Kronecker ComplexOrder MatrixOrder
noncomputable section

variable {X Y A B D : Type} [DecidableEq A] [DecidableEq B]

def Shared (p : X → Y → A → B → ℝ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (w : K → ℝ) (f : K → X → A) (g : K → Y → B),
    (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
    ∀ x y a b, p x y a b = ∑ i, if f i x = a ∧ g i y = b then w i else 0

variable [Fintype D]

theorem Shared.mix (v : D → ℝ) (hv : ∀ i, 0 ≤ v i) (hs : ∑ i, v i = 1)
    (q : D → X → Y → A → B → ℝ) (hq : ∀ i, Shared (q i))
    {p : X → Y → A → B → ℝ} (he : ∀ x y a b, p x y a b = ∑ i, v i * q i x y a b) :
    Shared p := by
  classical
  unfold Shared at hq
  choose K hK w f g hw hw' eq using hq
  refine ⟨Σ i, K i,inferInstance,fun i => v i.1 * w i.1 i.2,
    fun i => f i.1 i.2,fun i => g i.1 i.2,fun i => mul_nonneg (hv _) (hw _ _),?_,?_⟩
  · simp only [Fintype.sum_sigma,← mul_sum,hw',mul_one,hs]
  · intro x y a b
    simp only [he,eq,mul_sum,mul_ite,mul_zero,Fintype.sum_sigma]

variable [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

def Distribution (f : X → A → ℝ) : Prop :=
  (∀ x a, 0 ≤ f x a) ∧ ∀ x, ∑ a, f x a = 1

theorem response_marginal (f : X → A → ℝ) (hf : Distribution f) (x : X) (a : A) :
    (∑ g : X → A, if g x = a then ∏ i, f i (g i) else 0) = f x a := by
  classical
  let w (i : X) (b : A) := if i = x then (if b = a then f i b else 0) else f i b
  have e (g : X → A) : (∏ i, w i (g i)) = if g x = a then ∏ i, f i (g i) else 0 := by
    by_cases h : g x = a
    · rw [if_pos h]
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i = x
      · subst i; simp [w,h]
      · simp [w,hi]
    · rw [if_neg h]
      exact prod_eq_zero (mem_univ x) (by simp [w,h])
  simp_rw [← e]
  rw [← Fintype.prod_sum]
  have e' (i : X) : (∑ b, w i b) = if i = x then f x a else 1 := by
    by_cases h : i = x
    · subst i; simp [w]
    · simp [w,h,hf.2]
  simp [e']

theorem shared_product (f : X → A → ℝ) (g : Y → B → ℝ)
    (hf : Distribution f) (hg : Distribution g) :
    Shared (fun x y a b => f x a * g y b) := by
  classical
  refine ⟨(X → A) × (Y → B),inferInstance,fun i => (∏ x, f x (i.1 x)) * ∏ y, g y (i.2 y),
    Prod.fst,Prod.snd,fun i => mul_nonneg (prod_nonneg fun _ _ => hf.1 _ _)
      (prod_nonneg fun _ _ => hg.1 _ _),?_,?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [← mul_sum,← Fintype.prod_sum,hf.2,hg.2,prod_const_one,mul_one]
  · intro x y a b
    change f x a * g y b = _
    conv_lhs => rw [← response_marginal f hf x a,← response_marginal g hg y b]
    rw [sum_mul,Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : i x = a <;> by_cases h' : j y = b <;> simp [h,h']

end
end Theory.BellSigns

/-!
# Locality under randomized changes of basis on each copy
-/

namespace Theory.BellSigns
open Finset Matrix
open scoped Kronecker ComplexOrder MatrixOrder
noncomputable section

variable {I J U D A : Type} [Fintype I] [Fintype J] [Fintype U] [Fintype D] [Fintype A]
variable [DecidableEq I] [DecidableEq J] [DecidableEq U]

def Measurement (E : A → Matrix I I ℂ) : Prop :=
  (∀ a, (E a).PosSemidef) ∧ ∑ a, E a = 1

/-- Locality for arbitrary finite families of measurements in the format of U9. -/
def Local (R : Matrix (I × J) (I × J) ℂ) : Prop :=
  ∀ X Y A B : ℕ, 0 < X → 0 < Y →
    ∀ (E : Fin X → Fin A → Matrix I I ℂ) (F : Fin Y → Fin B → Matrix J J ℂ),
    (∀ x, Measurement (E x)) → (∀ y, Measurement (F y)) →
      Shared (fun x y a b => expectPair R (E x a) (F y b))

omit [DecidableEq I] [DecidableEq J] in
theorem expect_pullback (R : Matrix (I × J) (I × J) ℂ) (V : Matrix I I ℂ) (W : Matrix J J ℂ)
    (E : Matrix I I ℂ) (F : Matrix J J ℂ) :
    expectPair (compress R V W) E F = expectPair R (Vᴴ * E * V) (Wᴴ * F * W) := by
  rw [expectPair,expectPair,mul_kronecker_mul,mul_kronecker_mul,← conjTranspose_kronecker]
  rw [compress,Matrix.mul_assoc (V ⊗ₖ W) R,Matrix.mul_assoc (V ⊗ₖ W),trace_mul_comm (V ⊗ₖ W)]
  simp only [Matrix.mul_assoc]

theorem Measurement.pull {E : A → Matrix I I ℂ} (h : Measurement E)
    {V : Matrix I I ℂ} (hv : Vᴴ * V = 1) : Measurement (fun a => Vᴴ * E a * V) := by
  refine ⟨fun a => (h.1 a).conjTranspose_mul_mul_same _,?_⟩
  rw [← Matrix.sum_mul,← Matrix.mul_sum,h.2,Matrix.mul_one,hv]

theorem Local.frame {R : Matrix (I × J) (I × J) ℂ} (h : Local R)
    {V : Matrix I I ℂ} {W : Matrix J J ℂ} (hv : Vᴴ * V = 1) (hw : Wᴴ * W = 1) :
    Local (compress R V W) := by
  intro X Y A B hx hy E F he hf
  simp only [expect_pullback]
  exact h X Y A B hx hy _ _ (fun x => (he x).pull hv) (fun y => (hf y).pull hw)

theorem Local.mix {R : D → Matrix (I × J) (I × J) ℂ} (h : ∀ i, Local (R i))
    {v : D → ℝ} (hv : ∀ i, 0 ≤ v i) (hs : ∑ i, v i = 1) :
    Local (∑ i, v i • R i) := by
  intro X Y A B hx hy E F he hf
  exact Shared.mix v hv hs _ (fun i => h i X Y A B hx hy E F he hf) (by
    intro x y a b
    simp only [expectPair,Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,Complex.re_sum,
      Complex.real_smul,Complex.re_ofReal_mul])

omit [Fintype I] [DecidableEq I] in
theorem rep_star (k : ℕ) (V : Matrix I I ℂ) : rep k Vᴴ = (rep k V)ᴴ := by
  ext i j
  simp [rep,power,star_prod]

omit [DecidableEq I] in
theorem rep_mul (k : ℕ) (V W : Matrix I I ℂ) : rep k (V * W) = rep k V * rep k W := by
  ext i j
  simp only [rep,power,of_apply,Matrix.mul_apply,Fintype.prod_sum,prod_mul_distrib]

omit [Fintype I] in
theorem rep_one (k : ℕ) : rep k (1 : Matrix I I ℂ) = 1 := by
  ext x y
  by_cases h : x = y
  · subst y; simp [rep,power]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [Matrix.one_apply_ne h]
    exact prod_eq_zero (mem_univ i) (by exact Matrix.one_apply_ne hi)

theorem rep_frame (k : ℕ) {V : Matrix I I ℂ} (h : Vᴴ * V = 1) :
    (rep k V)ᴴ * rep k V = 1 := by
  rw [← rep_star,← rep_mul,h,rep_one]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem pile_mix (R : D → Matrix (I × J) (I × J) ℂ) (v : D → ℝ) (k : ℕ) :
    pile k (∑ i, v i • R i) = ∑ d : Fin k → D, (∏ i, v (d i)) •
      Matrix.of (fun x y => ∏ i, R (d i) (x.1 i,x.2 i) (y.1 i,y.2 i)) := by
  ext x y
  simp only [pile_apply,Matrix.sum_apply,Matrix.smul_apply,of_apply,Fintype.prod_sum,Complex.real_smul,
    prod_mul_distrib,Complex.ofReal_prod]

omit [DecidableEq I] [DecidableEq J] in
theorem pile_random_frame (R : Matrix (I × J) (I × J) ℂ) (V : D → Matrix I I ℂ)
    (W : D → Matrix J J ℂ) (v : D → ℝ) (k : ℕ) :
    pile k (∑ i, v i • compress R (V i) (W i)) =
      ∑ d : Fin k → D, (∏ i, v (d i)) • compress (pile k R)
        (Matrix.of fun x y => ∏ i, V (d i) (x i) (y i))
        (Matrix.of fun x y => ∏ i, W (d i) (x i) (y i)) := by
  rw [pile_mix]
  refine sum_congr rfl fun d _ => congrArg (fun M => (∏ i, v (d i)) • M) ?_
  ext x y
  simp only [compress,of_apply,Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,
    pile_apply,conjTranspose_apply,star_mul',star_prod]
  simp only [Fintype.prod_sum,prod_mul_distrib]

omit [Fintype D] in
theorem varying_frame (V : D → Matrix I I ℂ) (hv : ∀ i, (V i)ᴴ * V i = 1)
    {k : ℕ} (d : Fin k → D) :
    let M : Matrix (Fin k → I) (Fin k → I) ℂ := Matrix.of fun x y => ∏ i, V (d i) (x i) (y i)
    Mᴴ * M = 1 := by
  dsimp only
  rw [← rep_one]
  ext x y
  simp only [Matrix.mul_apply,conjTranspose_apply,of_apply,star_prod,← prod_mul_distrib]
  have e (i : Fin k) : (1 : Matrix I I ℂ) (x i) (y i) =
      ∑ j, star (V (d i) j (x i)) * V (d i) j (y i) := by
    rw [← hv (d i),Matrix.mul_apply]
    simp only [conjTranspose_apply]
  simp only [rep,power,of_apply,e,Fintype.prod_sum]

theorem Local.random_frame {R : Matrix (I × J) (I × J) ℂ} {k : ℕ} (h : Local (pile k R))
    (V : D → Matrix I I ℂ) (W : D → Matrix J J ℂ) (hv : ∀ i, (V i)ᴴ * V i = 1)
    (hw : ∀ i, (W i)ᴴ * W i = 1)
    {v : D → ℝ} (hp : ∀ i, 0 ≤ v i) (hs : ∑ i, v i = 1) :
    Local (pile k (∑ i, v i • compress R (V i) (W i))) := by
  rw [pile_random_frame]
  apply Local.mix (fun d => h.frame (varying_frame V hv d) (varying_frame W hw d))
  · exact fun d => prod_nonneg fun _ _ => hp _
  · rw [← Fintype.prod_sum (fun _ : Fin k => v)]
    simp [hs]

end
end Theory.BellSigns

/-!
# White noise from a finite random local operation

An independent random sign at each coordinate removes all coherences.
A translation of the coordinates then makes the diagonal uniform.
-/

namespace Theory.BellSigns
open Finset Matrix
open scoped Kronecker ComplexOrder MatrixOrder BigOperators ComplexConjugate
noncomputable section

variable {I J D : Type} [Fintype I] [Fintype J] [Fintype D]
  [DecidableEq I] [DecidableEq J]

theorem Local.random_or_skip [Nonempty D] {R : Matrix (I × J) (I × J) ℂ} {k : ℕ}
    (h : Local (pile k R)) (V : D → Matrix I I ℂ) (W : D → Matrix J J ℂ)
    (hv : ∀ i, (V i)ᴴ * V i = 1) (hw : ∀ i, (W i)ᴴ * W i = 1)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    Local (pile k ((1-s) • R + s • (𝔼 i : D, compress R (V i) (W i)))) := by
  classical
  let v : Option D → ℝ := fun i => i.elim (1-s) (fun _ => s * (Fintype.card D : ℝ)⁻¹)
  let V' : Option D → Matrix I I ℂ := fun i => i.elim 1 V
  let W' : Option D → Matrix J J ℂ := fun i => i.elim 1 W
  have hp : ∀ i, 0 ≤ v i := by
    rintro (_|i)
    · exact sub_nonneg.mpr hs'
    · simp only [v,Option.elim_some]
      positivity
  have hd : (Fintype.card D : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have ha : ∑ i, v i = 1 := by
    simp [v,Fintype.sum_option,nsmul_eq_mul]
    field_simp
    ring
  have e : ∑ i, v i • compress R (V' i) (W' i) =
      (1-s) • R + s • (𝔼 i : D, compress R (V i) (W i)) := by
    rw [Fintype.sum_option]
    have h1 : compress R (1 : Matrix I I ℂ) (1 : Matrix J J ℂ) = R := by simp [compress]
    simp only [v,V',W',Option.elim_none,Option.elim_some,h1,← smul_sum,Finset.expect]
    ext i j
    simp [Complex.real_smul,NNRat.smul_def]
    ring
  rw [← e]
  exact h.random_frame V' W' (by rintro (_|i); · simp [V']
                                 exact hv i)
    (by rintro (_|i); · simp [W']
        exact hw i) hp ha

def shift (e : Equiv.Perm I) (s : Cube I) : Matrix I I ℂ :=
  Matrix.of fun i j => if e i = j then (sign s i : ℂ) else 0

theorem shift_frame (e : Equiv.Perm I) (s : Cube I) :
    (shift e s)ᴴ * shift e s = 1 := by
  ext i j
  simp [Matrix.mul_apply,shift,apply_ite (starRingEnd ℂ),← Equiv.eq_symm_apply,
    mul_ite,Matrix.one_apply]
  by_cases h : i = j
  · subst j; simp [← Complex.ofReal_mul]
  · simp [h,Ne.symm h]

theorem shift_pair (e : Equiv.Perm I) (d : Equiv.Perm J) (s : Cube I) (t : Cube J)
    (R : Matrix (I × J) (I × J) ℂ) (x y : I × J) :
    compress R (shift e s) (shift d t) x y =
      ((sign s x.1 * sign s y.1 : ℝ) : ℂ) * ((sign t x.2 * sign t y.2 : ℝ) : ℂ) *
        R (e x.1,d x.2) (e y.1,d y.2) := by
  simp [compress,Matrix.mul_apply,Fintype.sum_prod_type,shift,ite_mul,mul_ite,
    apply_ite (starRingEnd ℂ)]
  ring

variable [AddGroup I] [AddGroup J]

abbrev Randomization (I J : Type) := (I × J) × Cube I × Cube J

def first (r : Randomization I J) := shift (Equiv.addRight r.1.1) r.2.1
def second (r : Randomization I J) := shift (Equiv.addRight r.1.2) r.2.2

theorem twirl {R : Matrix (I × J) (I × J) ℂ} (h : R.trace = 1) :
    (𝔼 r : Randomization I J, compress R (first r) (second r)) =
      (Fintype.card (I × J) : ℝ)⁻¹ • (1 : Matrix (I × J) (I × J) ℂ) := by
  ext x y
  have he (f : Randomization I J → Matrix (I × J) (I × J) ℂ) :
      (𝔼 i, f i) x y = 𝔼 i, f i x y := by
    simp only [Finset.expect,Matrix.sum_apply,Matrix.smul_apply]
  rw [he,independent]
  simp only [independent (ι := Cube I) (κ := Cube J),first,second,shift_pair,
    ← expect_mul,← mul_expect,← Complex.ofReal_expect,sign_pair,Matrix.smul_apply,
    Matrix.one_apply,Complex.real_smul]
  by_cases hx : x.1 = y.1
  · by_cases hy : x.2 = y.2
    · have eq : x = y := Prod.ext hx hy
      subst y
      simp only [if_true,Complex.ofReal_one,one_mul,mul_one]
      rw [expect_eq_sum_div_card]
      have hh : (∑ a : I × J, R (x.1+a.1,x.2+a.2) (x.1+a.1,x.2+a.2)) = 1 := by
        exact (Equiv.sum_comp (Equiv.addLeft x) (fun z => R z z)).trans h
      simp [hh]
    · have hne : x ≠ y := fun eq => hy (congrArg Prod.snd eq)
      simp [hne,hy]
  · have hne : x ≠ y := fun eq => hx (congrArg Prod.fst eq)
    simp [hne,hx]

end
end Theory.BellSigns

/-!
# Reduction to positive definite states

For each entangled state a small addition of white noise keeps the state
entangled. A violation on the result entails one on the same number of
copies of the original state.
-/

namespace Theory.BellSigns
open Finset Matrix Filter
open scoped Kronecker ComplexOrder MatrixOrder Topology BigOperators
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def whiten (R : Matrix (I × J) (I × J) ℂ) (s : ℝ) :=
  (1-s) • R + s • ((Fintype.card (I × J) : ℝ)⁻¹ • (1 : Matrix (I × J) (I × J) ℂ))

theorem whiten_zero (R : Matrix (I × J) (I × J) ℂ) : whiten R 0 = R := by
  simp [whiten]

theorem whiten_entangled {R : Matrix (I × J) (I × J) ℂ}
    (h : R ∉ convexHull ℝ (atoms I J)) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ whiten R s ∉ convexHull ℝ (atoms I J) := by
  have hc : Continuous (whiten R) := by unfold whiten; fun_prop
  have hm := (compact_products I J).isClosed.isOpen_compl.preimage hc
  have h0 : (0:ℝ) ∈ (whiten R) ⁻¹' (convexHull ℝ (atoms I J))ᶜ := by
    simpa only [Set.mem_preimage,Set.mem_compl_iff,whiten_zero] using h
  have he : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), whiten R s ∉ convexHull ℝ (atoms I J) :=
    (hm.eventually_mem h0).filter_mono nhdsWithin_le_nhds
  have h1 : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), s < 1 :=
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num) : ∀ᶠ s : ℝ in 𝓝 0, s < 1).filter_mono
      nhdsWithin_le_nhds
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  exact (hpos.and (h1.and he)).exists

theorem whiten_density [Nonempty I] [Nonempty J] {R : Matrix (I × J) (I × J) ℂ}
    (hp : R.PosSemidef) (ht : R.trace = 1) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    (whiten R s).PosDef ∧ (whiten R s).trace = 1 := by
  have hc : 0 < (Fintype.card (I × J) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hm : 0 < (Fintype.card (I × J) : ℂ) := by exact_mod_cast Fintype.card_pos
  constructor
  · rw [whiten,add_comm]
    exact ((PosDef.one.smul (inv_pos.mpr hc)).smul hs).add_posSemidef
      (hp.smul (sub_nonneg.mpr hs'.le))
  · rw [whiten,trace_add,trace_smul,trace_smul,trace_smul,trace_one,ht]
    simp only [Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_inv,
      Complex.ofReal_natCast,Complex.ofReal_one,inv_mul_cancel₀ hm.ne',mul_one,sub_add_cancel]

theorem Local.whitened [AddGroup I] [AddGroup J] {R : Matrix (I × J) (I × J) ℂ}
    {k : ℕ} (h : Local (pile k R)) (ht : R.trace = 1) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    Local (pile k (whiten R s)) := by
  rw [whiten,← twirl ht]
  exact h.random_or_skip first second (fun _ => shift_frame _ _) (fun _ => shift_frame _ _)
    hs.le hs'.le

theorem full_counterexample [AddGroup I] [AddGroup J] {R : Matrix (I × J) (I × J) ℂ}
    (hp : R.PosSemidef) (ht : R.trace = 1) (he : R ∉ convexHull ℝ (atoms I J))
    (hl : ∀ k : ℕ, 0 < k → Local (pile k R)) :
    ∃ S : Matrix (I × J) (I × J) ℂ, S.PosDef ∧ S.trace = 1 ∧
      S ∉ convexHull ℝ (atoms I J) ∧ ∀ k : ℕ, 0 < k → Local (pile k S) := by
  obtain ⟨s,hs,hs',hg⟩ := whiten_entangled he
  obtain ⟨hp',ht'⟩ := whiten_density hp ht hs hs'
  exact ⟨whiten R s,hp',ht',hg,fun k hk => (hl k hk).whitened ht hs hs'⟩

end
end Theory.BellSigns
