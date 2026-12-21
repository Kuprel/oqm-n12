import math.BellErasure

/-!
# Tensor powers with a distinguished local flag
-/

namespace Theory.BellSigns
open Finset Matrix Filter
open scoped Kronecker ComplexOrder MatrixOrder Topology BigOperators ComplexConjugate
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [Fintype I] [Fintype J] in
theorem pile_one (k : ℕ) : pile k (1 : Matrix (I × J) (I × J) ℂ) = 1 := by
  rw [← one_kronecker_one,pile_kron,rep_one,rep_one,one_kronecker_one]

theorem pile_pd {R : Matrix (I × J) (I × J) ℂ} (h : R.PosDef) (k : ℕ) : (pile k R).PosDef := by
  obtain ⟨U,hU⟩ := h.isUnit
  rw [← hU]
  have hu : (U : Matrix (I × J) (I × J) ℂ).PosSemidef := hU.symm ▸ h.posSemidef
  apply (pile_psd hu k).posDef_iff_isUnit.mpr
  exact ⟨⟨pile k U.val,pile k U.inv,by rw [← pile_mul,U.val_inv,pile_one],
    by rw [← pile_mul,U.inv_val,pile_one]⟩,rfl⟩

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem pile_scale (k : ℕ) (c : ℝ) (R : Matrix (I × J) (I × J) ℂ) :
    pile k (c • R) = c^k • pile k R := by
  ext; simp [pile_apply,Complex.real_smul,prod_mul_distrib]

omit [Fintype I] in
def flag (e : I) : Matrix I I ℂ := diagonal fun i => if i = e then 1 else 0

omit [Fintype I] in
theorem flag_pos (e : I) : (flag e).PosSemidef := by
  apply PosSemidef.diagonal
  intro i
  by_cases h : i = e <;> simp [h]

theorem trace_flag (e : I) : (flag e).trace = 1 := by
  simp [flag,trace]

def flagged (R : Matrix (I × J) (I × J) ℂ) (e : I) :=
  ∀ j i l, R (e,j) (i,l) = if e = i ∧ j = l then 1 else 0

omit [Fintype I] [Fintype J] in
theorem flag_pile {R : Matrix (I × J) (I × J) ℂ} {e : I} (h : flagged R e) (k : ℕ) :
    flagged (pile k R) (fun _ => e) := by
  unfold flagged at h
  intro j i l
  have h0 (t : Fin k) : R (e,j t) (i t,l t) =
      (1 : Matrix (I × J) (I × J) ℂ) (e,j t) (i t,l t) := by
    simp only [h,Matrix.one_apply,Prod.mk.injEq]
  rw [pile_apply]
  simp_rw [h0]
  change pile k (1 : Matrix (I × J) (I × J) ℂ) (fun _ => e,j) (i,l) = _
  simp only [pile_one,Matrix.one_apply,Prod.mk.injEq]

omit [Fintype I] in
def attenuate (e : I) (r : ℝ) : Matrix I I ℂ :=
  diagonal fun i => if i = e then 1 else (r:ℂ)

theorem diagonal_pull (R : Matrix (I × J) (I × J) ℂ) (v : I → ℂ)
    (i k : I) (j l : J) :
    compress R (diagonal v) 1 (i,j) (k,l) = v i * R (i,j) (k,l) * conj (v k) := by
  simp [compress,Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,
    Matrix.one_apply,Matrix.diagonal_apply,ite_mul,mul_ite,apply_ite (starRingEnd ℂ)]

theorem split_flag {R : Matrix (I × J) (I × J) ℂ} {e : I}
    (hR : R.IsHermitian) (h : flagged R e) (v : I → ℂ) (he : v e = 1) :
    compress R (diagonal v) 1 = flag e ⊗ₖ (1 : Matrix J J ℂ) +
      compress R (diagonal v - flag e) 1 := by
  unfold flagged at h
  rw [flag,diagonal_sub]
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [diagonal_pull,Matrix.add_apply,diagonal_pull,kroneckerMap_apply,
    Matrix.diagonal_apply,Matrix.one_apply]
  by_cases hi : i = e
  · subst i
    simp [he,h]
    split_ifs <;> simp_all
  by_cases hk : k = e
  · subst k
    have hz : R (i,j) (e,l) = 0 := by
      rw [← hR.apply,h]
      simp [Ne.symm hi]
    simp [hz,hi]
  simp [hi,hk]

omit [Fintype I] in
theorem rep_diag (k : ℕ) (v : I → ℂ) :
    rep k (diagonal v) = diagonal (fun x => ∏ i, v (x i)) := by
  ext x y
  by_cases h : x = y
  · subst y; simp [rep,power]
  rw [diagonal_apply_ne _ h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ i) (by exact diagonal_apply_ne _ hi)

omit [Fintype I] in
theorem rep_flag (k : ℕ) (e : I) : rep k (flag e) = flag (fun _ => e) := by
  rw [flag,flag,rep_diag]
  congr 1
  funext x
  by_cases h : x = fun _ => e
  · subst x; simp
  rw [if_neg h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ i) (if_neg hi)

def residual (e : I) (k : ℕ) (r : ℝ) := rep k (attenuate e r) - flag (fun _ => e)

theorem flagged_powers {R : Matrix (I × J) (I × J) ℂ} {e : I} (hR : R.IsHermitian)
    (h : flagged R e) (c r : ℝ) (k : ℕ) :
    pile k (c • compress R (attenuate e r) 1) =
      padded (pile k R) (flag (fun _ => e)) (residual e k r) (c^k) := by
  have hh : (pile k R).IsHermitian := by rw [IsHermitian,← pile_star,hR.eq]
  rw [pile_scale,pile_compress,rep_one,padded,residual,attenuate,rep_diag]
  rw [split_flag hh (flag_pile h k) _ (by simp)]

omit [Fintype I] in
theorem residual_zero (e : I) (k : ℕ) : residual e k 0 = 0 := by
  have he : attenuate e 0 = flag e := by simp [attenuate,flag]
  rw [residual,he,rep_flag,sub_self]

omit [Fintype I] in
theorem residual_continuous (e : I) (k : ℕ) : Continuous (residual e k) := by
  unfold residual
  refine Continuous.sub ?_ continuous_const
  apply continuous_matrix
  intro x y
  simp only [rep,power,of_apply,attenuate,Matrix.diagonal_apply]
  apply continuous_finsetProd
  intro i _
  split_ifs <;> fun_prop

end
end Theory.BellSigns

/-!
# Locality through any prescribed number of copies near the flag limit
-/

namespace Theory.BellSigns
open Finset Matrix Filter
open scoped Kronecker ComplexOrder MatrixOrder Topology
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Nonempty J]

theorem local_at_limit {R : Matrix (I × J) (I × J) ℂ} (hR : R.PosDef)
    {e : I} (hf : flagged R e) {c : ℝ → ℝ} (hc : ContinuousAt c 0)
    (h0 : c 0 = (Fintype.card J : ℝ)⁻¹)
    (ht : ∀ r : ℝ, 0 < r → (c r • compress R (attenuate e r) (1 : Matrix J J ℂ)).trace = 1) (k : ℕ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, Local (pile k (c r • compress R (attenuate e r) (1 : Matrix J J ℂ))) := by
  obtain ⟨C,hC,h⟩ := small_padded (pile_pd hR k)
  let a := (2 * (Fintype.card (Fin k → J) : ℝ))⁻¹
  have hd : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  have ha : 0 < a := by unfold a; positivity
  have hlt : a < c 0 ^ k := by
    rw [h0,inv_pow]
    simp only [a,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr (by
      linarith [show 0 < (Fintype.card J : ℝ)^k by positivity])
  have hl : ∀ᶠ r : ℝ in 𝓝[>] 0, a < c r ^ k :=
    ((hc.pow k).eventually (lt_mem_nhds hlt)).filter_mono nhdsWithin_le_nhds
  let w (r : ℝ) := c r ^ k * ((residual e k r)ᴴ * residual e k r).trace.re
  have hw : ContinuousAt w 0 := by
    have hm := residual_continuous e k
    have hs := (trace_continuous _).comp (hm.matrix_conjTranspose.matrix_mul hm)
    exact (hc.pow k).mul (Complex.continuous_re.comp hs).continuousAt
  have hz : w 0 < C := by simp [w,residual_zero,hC]
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0, w r < C :=
    (hw.eventually (gt_mem_nhds hz)).filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  filter_upwards [hl,he,hp] with r hr hv hr'
  have hn := pile_trace k (c r • compress R (attenuate e r) (1 : Matrix J J ℂ))
  rw [ht r hr',one_pow,flagged_powers hR.isHermitian hf] at hn
  rw [flagged_powers hR.isHermitian hf]
  exact h _ _ _ (flag_pos _) (trace_flag _) (ha.trans hr) hr.le hv.le hn

theorem local_through {R : Matrix (I × J) (I × J) ℂ} (hR : R.PosDef)
    {e : I} (hf : flagged R e) {c : ℝ → ℝ} (hc : ContinuousAt c 0)
    (h0 : c 0 = (Fintype.card J : ℝ)⁻¹)
    (ht : ∀ r : ℝ, 0 < r → (c r • compress R (attenuate e r) (1 : Matrix J J ℂ)).trace = 1) (N : ℕ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ k ≤ N, Local (pile k (c r • compress R (attenuate e r) (1 : Matrix J J ℂ))) := by
  induction N with
  | zero =>
    filter_upwards [local_at_limit hR hf hc h0 ht 0] with r hr k hk
    exact Nat.eq_zero_of_le_zero hk ▸ hr
  | succ n ih =>
    filter_upwards [ih,local_at_limit hR hf hc h0 ht (n+1)] with r h1 h2 k hk
    rcases Nat.eq_or_lt_of_le hk with rfl | hk
    · exact h2
    · exact h1 k (Nat.le_of_lt_succ hk)

end
end Theory.BellSigns

/-!
# Adding one flag on Alice's side

The extension is the direct sum of a Bob identity block and the active
state. The flag never needs to be communicated or discarded.
-/

namespace Theory.BellSigns.Erasure
open Finset Matrix Filter
open scoped Kronecker ComplexOrder MatrixOrder Topology BigOperators ComplexConjugate
noncomputable section

variable {m : ℕ} {J : Type} [Fintype J] [DecidableEq J]

abbrev Space (m : ℕ) (J : Type) := Matrix (Fin m × J) (Fin m × J) ℂ

def extend (R : Space m J) : Space (m+1) J :=
  Matrix.of fun x y => Fin.cases
    (Fin.cases (if x.2 = y.2 then 1 else 0) (fun _ => 0) y.1)
    (fun i => Fin.cases 0 (fun j => R (i,x.2) (j,y.2)) y.1) x.1

omit [Fintype J] in
@[simp] theorem zero_zero (R : Space m J) (i j : J) :
    extend R (0,i) (0,j) = if i = j then 1 else 0 := rfl

omit [Fintype J] in
@[simp] theorem succ_zero (R : Space m J) (x : Fin m) (i j : J) :
    extend R (x.succ,i) (0,j) = 0 := rfl

omit [Fintype J] in
@[simp] theorem zero_succ (R : Space m J) (y : Fin m) (i j : J) :
    extend R (0,i) (y.succ,j) = 0 := rfl

omit [Fintype J] in
@[simp] theorem succ_succ (R : Space m J) (x y : Fin m) (i j : J) :
    extend R (x.succ,i) (y.succ,j) = R (x,i) (y,j) := rfl

omit [Fintype J] in
theorem at_zero (R : Space m J) : flagged (extend R) 0 := by
  intro j i l
  cases i using Fin.cases <;> simp [eq_comm (a := (0 : Fin (m+1)))]

omit [Fintype J] in
theorem extend_one : extend (1 : Space m J) = 1 := by
  ext ⟨x,i⟩ ⟨y,j⟩
  cases x using Fin.cases <;> cases y using Fin.cases <;> simp [Matrix.one_apply,eq_comm (a := (0 : Fin (m+1)))]

omit [Fintype J] in
theorem extend_star (R : Space m J) : extend Rᴴ = (extend R)ᴴ := by
  ext ⟨x,i⟩ ⟨y,j⟩
  cases x using Fin.cases <;> cases y using Fin.cases <;>
    simp [conjTranspose_apply,eq_comm (a := i)]

omit [Fintype J] in
theorem extend_pt (R : Space m J) : partialB (extend R) = extend (partialB R) := by
  ext ⟨x,i⟩ ⟨y,j⟩
  cases x using Fin.cases <;> cases y using Fin.cases <;> simp [partialB,eq_comm (a := i)]

theorem extend_mul (R S : Space m J) : extend (R * S) = extend R * extend S := by
  ext ⟨x,i⟩ ⟨y,j⟩
  cases x using Fin.cases <;> cases y using Fin.cases <;>
    simp [Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,mul_ite]

theorem extend_trace (R : Space m J) :
    (extend R).trace = (Fintype.card J : ℂ) + R.trace := by
  simp [trace,Fintype.sum_prod_type,Fin.sum_univ_succ]

theorem extend_pd {R : Space m J} (h : R.PosDef) : (extend R).PosDef := by
  have hp : (extend R).PosSemidef := by
    obtain ⟨A,e⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.posSemidef.nonneg
    rw [Matrix.star_eq_conjTranspose] at e
    rw [e,extend_mul,extend_star]
    exact posSemidef_conjTranspose_mul_self _
  apply hp.posDef_iff_isUnit.mpr
  obtain ⟨u,hu⟩ := h.isUnit
  exact ⟨⟨extend u.val,extend u.inv,by rw [← extend_mul,u.val_inv,extend_one],
    by rw [← extend_mul,u.inv_val,extend_one]⟩,congrArg extend hu⟩

theorem compress_extend (R : Space m J) (r : ℝ) :
    compress (extend R) (attenuate 0 r) (1 : Matrix J J ℂ) =
      extend (((r:ℂ)^2) • R) := by
  ext ⟨x,i⟩ ⟨y,j⟩
  rw [attenuate,diagonal_pull]
  cases x using Fin.cases <;> cases y using Fin.cases <;> simp
  ring

def dropFlag (m : ℕ) : Matrix (Fin m) (Fin (m+1)) ℂ :=
  Matrix.of fun i j => if i.succ = j then 1 else 0

theorem restriction (R : Space (m+1) J) (i j : Fin m) (x y : J) :
    compress R (dropFlag m) (1 : Matrix J J ℂ) (i,x) (j,y) = R (i.succ,x) (j.succ,y) := by
  simp [compress,dropFlag,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,
    ite_mul,mul_ite,apply_ite (starRingEnd ℂ)]

def weight (J : Type) [Fintype J] (r : ℝ) := ((Fintype.card J : ℝ) + r^2)⁻¹

def state (R : Space m J) (r : ℝ) : Space (m+1) J :=
  weight J r • compress (extend R) (attenuate 0 r) (1 : Matrix J J ℂ)

variable [Nonempty J]

omit [DecidableEq J] in
theorem weight_pos (r : ℝ) : 0 < weight J r := by unfold weight; positivity

theorem state_trace {R : Space m J} (ht : R.trace = 1) (r : ℝ) : (state R r).trace = 1 := by
  rw [state,compress_extend,trace_smul,extend_trace,trace_smul,ht,Complex.real_smul,
    smul_eq_mul,mul_one,weight,Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_natCast,
    Complex.ofReal_pow,inv_mul_cancel₀]
  have hh : 0 < (Fintype.card J : ℝ) + r^2 := by positivity
  exact_mod_cast hh.ne'

theorem state_pd {R : Space m J} (h : R.PosDef) {r : ℝ} (hr : 0 < r) :
    (state R r).PosDef := by
  rw [state,compress_extend]
  have hh : 0 < (r:ℂ)^2 := by exact_mod_cast pow_pos hr 2
  exact (extend_pd (h.smul hh)).smul (weight_pos _)

omit [Nonempty J] in
theorem state_pt (R : Space m J) (r : ℝ) : partialB (state R r) = state (partialB R) r := by
  rw [state,state,compress_extend,compress_extend]
  have hh {d : ℕ} (S : Space d J) (c : ℂ) : partialB (c • S) = c • partialB S := rfl
  rw [← Complex.coe_smul,← Complex.coe_smul,hh,extend_pt,hh]

omit [Nonempty J] in
theorem recover (R : Space m J) (r : ℝ) :
    compress (state R r) (dropFlag m) (1 : Matrix J J ℂ) =
      ((weight J r * r^2 : ℝ) : ℂ) • R := by
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [restriction,state,compress_extend]
  simp [Complex.real_smul,mul_assoc]

theorem early_local {R : Space m J} (hp : R.PosDef) (ht : R.trace = 1) (N : ℕ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ k ≤ N, Local (pile k (state R r)) := by
  have hc : ContinuousAt (weight J) 0 := by
    unfold weight
    exact (continuousAt_const.add (continuousAt_id.pow 2)).inv₀ (by simp)
  apply local_through (extend_pd hp) (at_zero R) hc (by simp [weight]) _ N
  exact fun r _ => state_trace ht r

theorem late_nonlocal {R : Space m J} (hp : R.PosDef) (ht : R.trace = 1)
    {T : Fin m × Fin m → J × J → ℂ} (hc : Contractive T) (hs : 1 < ‖pairing T (align R)‖)
    {r : ℝ} (hr : 0 < r) : Detected (state R r) := by
  have hv : 0 < weight J r * r^2 := mul_pos (weight_pos r) (pow_pos hr _)
  refine compressed_test (state_pd hp hr).isHermitian (dropFlag m) (1 : Matrix J J ℂ)
    hc hv ?_ ?_
  · rw [recover,trace_smul,ht,smul_eq_mul,mul_one]
  · rw [recover,pairing_scale,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hv]
    exact lt_mul_of_one_lt_right hv hs

end
end Theory.BellSigns.Erasure
