import math.BellActivation
import math.BellManyCopies

/-!
# Entangled states that filtered realignment never detects

Section 9 of the note: compositions of two PPT maps never pass the test of Theorem A.

`link X Y` joins an operator `X` on `K × E` and an operator `Y` on `L × E` through the pair of
middle systems `E`, `E`. If `X` and `Y` are Choi matrices of two maps, `link X Y` is the Choi
matrix of the composition of one map with the transpose of the other.

Main results:
* `energy_le_marg`: a PPT operator has Hilbert-Schmidt norm at most that of its marginal;
* `link_bound`: if `X` and `Y` are PPT, then `link X Y` satisfies the realignment criterion;
* `not_gain`: no local filter on any number of copies of `link X Y` violates it, so the
  hypothesis `Gain` of Theorem A fails;
* `not_gain_comp`: the same for the Choi matrix of a composition of two PPT maps;
* `undetected_state`: if that Choi matrix is not separable, its normalization is an entangled
  PPT state without `Gain`;
* `undetected_full_rank`: there is then also such a state that is positive definite with positive
  definite partial transpose.
-/

namespace Theory.BellSigns.Composition
open Finset Matrix UnsolvedTargets
open scoped BigOperators ComplexConjugate Kronecker ComplexOrder MatrixOrder
noncomputable section
set_option linter.unusedSectionVars false

variable {I J K L E : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype E]

/-! ## Definitions -/

/-- Partial transpose on the first system. -/
def turn (X : Matrix (K × E) (K × E) ℂ) : Matrix (K × E) (K × E) ℂ :=
  fun x y => X (y.1,x.2) (x.1,y.2)

/-- Marginal on the second system. -/
def marg (X : Matrix (K × E) (K × E) ℂ) : Matrix E E ℂ := fun e f => ∑ k, X (k,e) (k,f)

/-- Join two operators through their second systems. -/
def link (X : Matrix (K × E) (K × E) ℂ) (Y : Matrix (L × E) (L × E) ℂ) :
    Matrix (K × L) (K × L) ℂ :=
  fun x y => ∑ e, ∑ f, X (x.1,e) (y.1,f) * Y (x.2,e) (y.2,f)

/-- Positive with positive partial transpose. -/
def PPT (X : Matrix (K × E) (K × E) ℂ) : Prop := X.PosSemidef ∧ (turn X).PosSemidef

/-! ## A PPT operator is dominated by its marginal -/

theorem energy_cast (X : Matrix I J ℂ) : (energy X : ℂ) = ∑ i, ∑ j, X i j * conj (X i j) := by
  simp only [energy,Complex.ofReal_sum,Complex.ofReal_pow,Complex.mul_conj']

/-- `‖X‖₂ ≤ ‖tr_K X‖₂`. The difference is half a sum of squares built from factorizations
of `X` and of its partial transpose. -/
theorem energy_le_marg {X : Matrix (K × E) (K × E) ℂ} (h : PPT X) :
    energy X ≤ energy (marg X) := by
  classical
  obtain ⟨C,hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.1.nonneg
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.2.nonneg
  have eC (x y : K × E) : ∑ r, conj (C r x) * C r y = X x y := by
    conv_rhs => rw [hC]
    simp [Matrix.mul_apply,Matrix.star_eq_conjTranspose]
  have eB (x y : K × E) : ∑ r, conj (B r x) * B r y = X (y.1,x.2) (x.1,y.2) := by
    change _ = turn X x y
    conv_rhs => rw [hB]
    simp [Matrix.mul_apply,Matrix.star_eq_conjTranspose]
  have herm (x y : K × E) : conj (X x y) = X y x := h.1.1.apply y x
  let a (k k' : K) (r s : K × E) : ℂ := ∑ e, C r (k,e) * conj (B s (k',e))
  have gram (k k' l l' : K) : ∑ r, ∑ s, a k k' r s * conj (a l l' r s) =
      ∑ e, ∑ f, X (l,f) (k,e) * X (l',e) (k',f) := by
    have e1 (r s : K × E) : a k k' r s * conj (a l l' r s) =
        ∑ e, ∑ f, (conj (C r (l,f)) * C r (k,e)) * (conj (B s (k',e)) * B s (l',f)) := by
      simp only [a,map_sum,map_mul,Complex.conj_conj,sum_mul_sum]
      exact sum_congr rfl fun e _ => sum_congr rfl fun f _ => by ring
    simp_rw [e1]
    calc _ = ∑ e, ∑ f, ∑ r, ∑ s,
          (conj (C r (l,f)) * C r (k,e)) * (conj (B s (k',e)) * B s (l',f)) := by
          rw [sum_congr rfl fun r _ => sum_comm,sum_comm]
          refine sum_congr rfl fun e _ => ?_
          rw [sum_congr rfl fun r _ => sum_comm,sum_comm]
      _ = _ := by
          refine sum_congr rfl fun e _ => sum_congr rfl fun f _ => ?_
          rw [← sum_mul_sum,eC,eB]
  have d : ∑ k, ∑ k', ∑ r, ∑ s, a k k' r s * conj (a k k' r s) = (energy (marg X) : ℂ) := by
    simp_rw [gram]
    rw [energy_cast]
    calc _ = ∑ e, ∑ f, ∑ k, ∑ k', X (k,f) (k,e) * X (k',e) (k',f) := by
          rw [sum_congr rfl fun k _ => sum_comm,sum_comm]
          refine sum_congr rfl fun e _ => ?_
          rw [sum_congr rfl fun k _ => sum_comm,sum_comm]
      _ = _ := by
          refine sum_congr rfl fun e _ => sum_congr rfl fun f _ => ?_
          rw [← sum_mul_sum,mul_comm]
          simp only [marg,map_sum,herm]
  have c : ∑ k, ∑ k', ∑ r, ∑ s, a k k' r s * conj (a k' k r s) = (energy X : ℂ) := by
    simp_rw [gram]
    rw [energy_cast,Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun k' _ => sum_congr rfl fun f _ => ?_
    rw [herm,mul_comm]
  have pos : (0:ℝ) ≤ ∑ k, ∑ k', ∑ r, ∑ s, ‖a k k' r s - a k' k r s‖^2 := by positivity
  have total : ((∑ k, ∑ k', ∑ r, ∑ s, ‖a k k' r s - a k' k r s‖^2 : ℝ) : ℂ) =
      2 * (energy (marg X) : ℂ) - 2 * (energy X : ℂ) := by
    have e2 (k k' : K) (r s : K × E) : ((‖a k k' r s - a k' k r s‖^2 : ℝ) : ℂ) =
        a k k' r s * conj (a k k' r s) + a k' k r s * conj (a k' k r s)
          - (a k k' r s * conj (a k' k r s) + a k' k r s * conj (a k k' r s)) := by
      rw [Complex.ofReal_pow,← Complex.mul_conj',map_sub]
      ring
    simp only [Complex.ofReal_sum,e2,sum_sub_distrib,sum_add_distrib]
    have d' : ∑ k, ∑ k', ∑ r, ∑ s, a k' k r s * conj (a k' k r s) = (energy (marg X) : ℂ) := by
      rw [sum_comm,d]
    have c' : ∑ k, ∑ k', ∑ r, ∑ s, a k' k r s * conj (a k k' r s) = (energy X : ℂ) := by
      rw [sum_comm,c]
    rw [d,d',c,c']
    ring
  have total' : (∑ k, ∑ k', ∑ r, ∑ s, ‖a k k' r s - a k' k r s‖^2 : ℝ) =
      2 * energy (marg X) - 2 * energy X := by exact_mod_cast total
  linarith

/-! ## Realignment of a joined operator -/

theorem pairing_link (T : I × I → J × J → ℂ) (X : Matrix (I × E) (I × E) ℂ)
    (Y : Matrix (J × E) (J × E) ℂ) :
    pairing T (align (link X Y)) = ∑ e, ∑ f,
      pairing T (fun p q => X (p.1,e) (p.2,f) * Y (q.1,e) (q.2,f)) := by
  simp only [pairing,align,link,mul_sum]
  rw [sum_congr rfl fun p _ => sum_comm,sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_congr rfl fun p _ => sum_comm,sum_comm]

theorem mass_slices (X : Matrix (I × E) (I × E) ℂ) :
    ∑ e, ∑ f, mass (fun p : I × I => X (p.1,e) (p.2,f)) = energy X := by
  simp only [mass,energy,Fintype.sum_prod_type]
  rw [sum_congr rfl fun e _ => sum_comm,sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun e _ => ?_
  rw [sum_comm]

/-- Cauchy-Schwarz in the middle systems. -/
theorem pairing_le_energy {T : I × I → J × J → ℂ} (hT : Contractive T)
    (X : Matrix (I × E) (I × E) ℂ) (Y : Matrix (J × E) (J × E) ℂ) :
    ‖pairing T (align (link X Y))‖ ≤ (energy X + energy Y) / 2 := by
  rw [pairing_link,← mass_slices X,← mass_slices Y,← sum_add_distrib,sum_div]
  refine (norm_sum_le _ _).trans (sum_le_sum fun e _ => ?_)
  rw [← sum_add_distrib,sum_div]
  refine (norm_sum_le _ _).trans (sum_le_sum fun f _ => ?_)
  refine (hT.bilinear _ _).trans ?_
  rw [← size_sq,← size_sq]
  nlinarith [sq_nonneg (size (fun p : I × I => X (p.1,e) (p.2,f)) -
    size (fun q : J × J => Y (q.1,e) (q.2,f)))]

theorem trace_link (X : Matrix (I × E) (I × E) ℂ) (Y : Matrix (J × E) (J × E) ℂ) :
    (link X Y).trace = ∑ e, ∑ f, marg X e f * marg Y e f := by
  simp only [Matrix.trace,diag_apply,link,marg,Fintype.sum_prod_type,sum_mul_sum]
  rw [sum_congr rfl fun i _ => sum_comm,sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_congr rfl fun i _ => sum_comm,sum_comm]

/-! ## Changing the basis of the middle systems -/

/-- Act with `g` on the second system. -/
def act (g : Matrix E E ℂ) (X : Matrix (K × E) (K × E) ℂ) : Matrix (K × E) (K × E) ℂ :=
  fun x y => (g * Matrix.of (fun a b => X (x.1,a) (y.1,b)) * gᴴ) x.2 y.2

theorem act_apply (g : Matrix E E ℂ) (X : Matrix (K × E) (K × E) ℂ) (x y : K × E) :
    act g X x y = ∑ b, (∑ a, g x.2 a * X (x.1,a) (y.1,b)) * conj (g y.2 b) := by
  simp [act,Matrix.mul_apply]

theorem act_psd (g : Matrix E E ℂ) {X : Matrix (K × E) (K × E) ℂ} (h : X.PosSemidef) :
    (act g X).PosSemidef := by
  classical
  have e : act g X = ((1 : Matrix K K ℂ) ⊗ₖ g) * X * ((1 : Matrix K K ℂ) ⊗ₖ g)ᴴ := by
    ext ⟨k,e⟩ ⟨l,f⟩
    rw [act_apply]
    simp only [Matrix.mul_apply,Fintype.sum_prod_type,conjTranspose_apply,kroneckerMap_apply,
      Matrix.one_apply,ite_mul,one_mul,zero_mul,sum_ite_irrel,sum_const_zero,sum_ite_eq,mem_univ,
      if_true,apply_ite star,star_zero,mul_ite,mul_zero,Complex.star_def]
  rw [e]
  exact h.mul_mul_conjTranspose_same _

theorem turn_act (g : Matrix E E ℂ) (X : Matrix (K × E) (K × E) ℂ) :
    turn (act g X) = act g (turn X) := rfl

theorem act_ppt (g : Matrix E E ℂ) {X : Matrix (K × E) (K × E) ℂ} (h : PPT X) :
    PPT (act g X) := ⟨act_psd g h.1,turn_act g X ▸ act_psd g h.2⟩

theorem marg_act (g : Matrix E E ℂ) (X : Matrix (K × E) (K × E) ℂ) :
    marg (act g X) = g * marg X * gᴴ := by
  have e : marg X = ∑ k, Matrix.of (fun a b => X (k,a) (k,b)) := by
    ext a b; simp [marg,Matrix.sum_apply]
  rw [e,Matrix.mul_sum,Matrix.sum_mul]
  ext a b
  simp [marg,act,Matrix.sum_apply]

/-- `link` in terms of the two blocks. -/
theorem link_blocks (X : Matrix (I × E) (I × E) ℂ) (Y : Matrix (J × E) (J × E) ℂ)
    (x y : I × J) : link X Y x y =
      ((Matrix.of fun a b => X (x.1,a) (y.1,b)) * (Matrix.of fun a b => Y (x.2,a) (y.2,b))ᵀ).trace := by
  simp [link,Matrix.trace,Matrix.mul_apply]

theorem link_act {g h : Matrix E E ℂ} [DecidableEq E] (e : gᵀ * h = 1)
    (X : Matrix (I × E) (I × E) ℂ) (Y : Matrix (J × E) (J × E) ℂ) :
    link (act g X) (act h Y) = link X Y := by
  ext x y
  rw [link_blocks,link_blocks]
  set P := Matrix.of fun a b => X (x.1,a) (y.1,b)
  set Q := Matrix.of fun a b => Y (x.2,a) (y.2,b)
  change ((g * P * gᴴ) * (h * Q * hᴴ)ᵀ).trace = _
  have e1 : hᵀ * g = 1 := by simpa using congrArg Matrix.transpose e
  have e2 : gᴴ * hᴴᵀ = 1 := by
    have := congrArg (fun M : Matrix E E ℂ => M.map conj) e
    simp only [Matrix.map_mul] at this
    simpa [conjTranspose,Matrix.transpose_map] using this
  calc _ = (g * (P * (gᴴ * hᴴᵀ) * Qᵀ) * hᵀ).trace := by
        simp only [transpose_mul,Matrix.mul_assoc]
    _ = (hᵀ * g * (P * Qᵀ)).trace := by
        rw [e2,Matrix.mul_one,Matrix.trace_mul_comm,← Matrix.mul_assoc]
    _ = _ := by rw [e1,Matrix.one_mul]

/-- Two positive definite matrices become equal under `S ↦ g S g†`, `Q ↦ g⁻† Q g⁻¹`. -/
theorem balance [DecidableEq E] {S Q : Matrix E E ℂ} (hS : S.PosDef) (hQ : Q.PosDef) :
    ∃ g k : Matrix E E ℂ, k * g = 1 ∧ g * S * gᴴ = kᴴ * Q * k := by
  obtain ⟨B,hB,rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    hS.isStrictlyPositive
  rw [Matrix.star_eq_conjTranspose] at *
  have hM : (B * Q * Bᴴ).PosDef := hQ.mul_mul_conjTranspose_same
    (Matrix.vecMul_injective_of_isUnit hB)
  set m := CFC.sqrt (B * Q * Bᴴ) with hm
  have mm : m * m = B * Q * Bᴴ := CFC.sqrt_mul_sqrt_self _ hM.posSemidef.nonneg
  have m0 : 0 ≤ m := CFC.sqrt_nonneg _
  set n := CFC.sqrt m with hn
  have nn : n * n = m := CFC.sqrt_mul_sqrt_self _ m0
  have n0 : 0 ≤ n := CFC.sqrt_nonneg _
  have nh : nᴴ = n := n0.posSemidef.1
  have un : IsUnit n := by
    have : IsUnit (n * n * (n * n)) := by rw [nn,mm]; exact hM.isUnit
    exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left this)
  have dn := (Matrix.isUnit_iff_isUnit_det _).mp un
  have dB := (Matrix.isUnit_iff_isUnit_det _).mp hB
  have dB' : IsUnit (Bᴴ).det := by rw [det_conjTranspose]; exact dB.star
  refine ⟨n * (Bᴴ)⁻¹,Bᴴ * n⁻¹,?_,?_⟩
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc n⁻¹,nonsing_inv_mul _ dn,Matrix.one_mul,
      mul_nonsing_inv _ dB']
  · have l : n * (Bᴴ)⁻¹ * (Bᴴ * B) * (n * (Bᴴ)⁻¹)ᴴ = n * n := by
      rw [conjTranspose_mul,nh,conjTranspose_nonsing_inv,conjTranspose_conjTranspose]
      calc _ = n * ((Bᴴ)⁻¹ * Bᴴ) * (B * B⁻¹) * n := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [nonsing_inv_mul _ dB',mul_nonsing_inv _ dB]; simp
    have r : (Bᴴ * n⁻¹)ᴴ * Q * (Bᴴ * n⁻¹) = n * n := by
      rw [conjTranspose_mul,conjTranspose_nonsing_inv,nh,conjTranspose_conjTranspose]
      calc _ = n⁻¹ * (B * Q * Bᴴ) * n⁻¹ := by simp only [Matrix.mul_assoc]
        _ = (n⁻¹ * n) * n * n * (n * n⁻¹) := by rw [← mm,← nn]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [nonsing_inv_mul _ dn,mul_nonsing_inv _ dn]; simp
    rw [l,r]

/-! ## The bound -/

theorem marg_psd {X : Matrix (K × E) (K × E) ℂ} (h : X.PosSemidef) : (marg X).PosSemidef := by
  have e : marg X = ∑ k, X.submatrix (fun e => (k,e)) (fun e => (k,e)) := by
    ext a b; simp [marg,Matrix.sum_apply]
  rw [e]
  exact posSemidef_sum _ fun k _ => h.submatrix _

/-- The bound when both marginals are invertible. -/
theorem link_bound_pd {T : I × I → J × J → ℂ} (hT : Contractive T)
    {X : Matrix (I × E) (I × E) ℂ} {Y : Matrix (J × E) (J × E) ℂ} (hX : PPT X) (hY : PPT Y)
    (sX : (marg X).PosDef) (sY : (marg Y).PosDef) :
    ‖pairing T (align (link X Y))‖ ≤ (link X Y).trace.re := by
  classical
  obtain ⟨g,k,hk,he⟩ := balance sX sY.transpose
  have hg : gᵀ * kᵀ = 1 := by rw [← transpose_mul,hk,transpose_one]
  rw [← link_act hg X Y]
  have m : marg (act kᵀ Y) = (marg (act g X))ᵀ := by
    rw [marg_act,marg_act,he]
    simp only [transpose_mul,transpose_transpose,Matrix.mul_assoc]
    rfl
  have hS : (marg (act g X)).IsHermitian := (marg_psd (act_ppt g hX).1).1
  have t : (link (act g X) (act kᵀ Y)).trace = (energy (marg (act g X)) : ℂ) := by
    rw [trace_link,m,energy_cast]
    refine sum_congr rfl fun e _ => sum_congr rfl fun f _ => ?_
    rw [transpose_apply]
    congr 1
    exact (hS.apply f e).symm
  have eY : energy (marg (act kᵀ Y)) = energy (marg (act g X)) := by
    rw [m]; simp only [energy,transpose_apply]; exact sum_comm
  have := pairing_le_energy hT (act g X) (act kᵀ Y)
  rw [t,Complex.ofReal_re]
  linarith [energy_le_marg (act_ppt g hX),energy_le_marg (act_ppt kᵀ hY)]

theorem ppt_shift [DecidableEq K] [DecidableEq E] {X : Matrix (K × E) (K × E) ℂ} (h : PPT X)
    {t : ℝ} (ht : 0 ≤ t) : PPT (X + (t:ℂ) • 1) := by
  have p : ((t:ℂ) • (1 : Matrix (K × E) (K × E) ℂ)).PosSemidef :=
    PosSemidef.one.smul (Complex.zero_le_real.mpr ht)
  refine ⟨h.1.add p,?_⟩
  have e : turn (X + (t:ℂ) • 1) = turn X + (t:ℂ) • 1 := by
    ext ⟨k,e⟩ ⟨l,f⟩
    simp only [turn,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,Prod.mk.injEq]
    congr 3
    simp [eq_comm]
  rw [e]
  exact h.2.add p

theorem marg_shift [DecidableEq K] [DecidableEq E] [Nonempty K] {X : Matrix (K × E) (K × E) ℂ}
    (h : X.PosSemidef) {t : ℝ} (ht : 0 < t) : (marg (X + (t:ℂ) • 1)).PosDef := by
  have e : marg (X + (t:ℂ) • 1) = marg X + ((Fintype.card K * t : ℝ) : ℂ) • 1 := by
    ext a b
    by_cases hab : a = b <;>
      simp [marg,sum_add_distrib,hab]
  rw [e]
  have c : (0:ℝ) < Fintype.card K * t := by have := Fintype.card_pos (α := K); positivity
  exact PosDef.posSemidef_add (marg_psd h) (PosDef.one.smul (Complex.zero_lt_real.mpr c))

/-- **A pair of PPT operators joined through their second systems satisfies the realignment
criterion.** In trace-norm form, `‖R(link X Y)‖₁ ≤ tr (link X Y)`. -/
theorem link_bound {T : I × I → J × J → ℂ} (hT : Contractive T)
    {X : Matrix (I × E) (I × E) ℂ} {Y : Matrix (J × E) (J × E) ℂ} (hX : PPT X) (hY : PPT Y) :
    ‖pairing T (align (link X Y))‖ ≤ (link X Y).trace.re := by
  classical
  cases isEmpty_or_nonempty I
  · simp [pairing,Matrix.trace]
  cases isEmpty_or_nonempty J
  · simp [pairing,Matrix.trace]
  let P (t : ℝ) := link (X + (t:ℂ) • 1) (Y + (t:ℂ) • 1)
  have c1 : Continuous fun t : ℝ => ‖pairing T (align (P t))‖ := by
    simp only [P,pairing,align,link,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    fun_prop
  have c2 : Continuous fun t : ℝ => (P t).trace.re := by
    simp only [P,Matrix.trace,diag_apply,link,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    fun_prop
  have z : P 0 = link X Y := by simp [P]
  have main : ∀ t ∈ Set.Ioi (0:ℝ), ‖pairing T (align (P t))‖ ≤ (P t).trace.re := fun t ht =>
    link_bound_pd hT (ppt_shift hX (le_of_lt ht)) (ppt_shift hY (le_of_lt ht))
      (marg_shift hX.1 ht) (marg_shift hY.1 ht)
  have cl := le_on_closure main c1.continuousOn c2.continuousOn
    (show (0:ℝ) ∈ closure (Set.Ioi 0) by rw [closure_Ioi]; exact Set.self_mem_Ici)
  simpa only [z] using cl

/-! ## Copies and local filters keep the form -/

/-- Act with a filter on the first system. -/
def sift (A : Matrix I K ℂ) (X : Matrix (K × E) (K × E) ℂ) : Matrix (I × E) (I × E) ℂ :=
  fun x y => (A * Matrix.of (fun a b => X (a,x.2) (b,y.2)) * Aᴴ) x.1 y.1

theorem sift_apply (A : Matrix I K ℂ) (X : Matrix (K × E) (K × E) ℂ) (x y : I × E) :
    sift A X x y = ∑ b, ∑ a, A x.1 a * X (a,x.2) (b,y.2) * conj (A y.1 b) := by
  simp [sift,Matrix.mul_apply,sum_mul]

theorem sift_psd (A : Matrix I K ℂ) {X : Matrix (K × E) (K × E) ℂ} (h : X.PosSemidef) :
    (sift A X).PosSemidef := by
  classical
  have e : sift A X = (A ⊗ₖ (1 : Matrix E E ℂ)) * X * (A ⊗ₖ (1 : Matrix E E ℂ))ᴴ := by
    ext ⟨k,e⟩ ⟨l,f⟩
    rw [sift_apply]
    simp only [Matrix.mul_apply,Fintype.sum_prod_type,conjTranspose_apply,kroneckerMap_apply,
      Matrix.one_apply,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true,
      apply_ite star,star_zero,Complex.star_def,sum_mul]
  rw [e]
  exact h.mul_mul_conjTranspose_same _

theorem turn_sift (A : Matrix I K ℂ) (X : Matrix (K × E) (K × E) ℂ) :
    turn (sift A X) = sift (A.map conj) (turn X) := by
  ext x y
  simp only [turn,sift_apply,Matrix.map_apply,Complex.conj_conj]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

theorem sift_ppt (A : Matrix I K ℂ) {X : Matrix (K × E) (K × E) ℂ} (h : PPT X) :
    PPT (sift A X) := ⟨sift_psd A h.1,turn_sift A X ▸ sift_psd _ h.2⟩

theorem pile_ppt (b : ℕ) {X : Matrix (K × E) (K × E) ℂ} (h : PPT X) : PPT (pile b X) := by
  classical
  exact ⟨pile_psd h.1 b,(pile_psd h.2 b : (pile b (turn X)).PosSemidef)⟩

theorem pile_link (b : ℕ) (X : Matrix (K × E) (K × E) ℂ) (Y : Matrix (L × E) (L × E) ℂ) :
    pile b (link X Y) = link (pile b X) (pile b Y) := by
  classical
  ext x y
  simp only [pile_apply,link,← prod_mul_distrib]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.prod_sum]

theorem compress_link (A : Matrix I K ℂ) (B : Matrix J L ℂ)
    (X : Matrix (K × E) (K × E) ℂ) (Y : Matrix (L × E) (L × E) ℂ) :
    compress (link X Y) A B = link (sift A X) (sift B Y) := by
  let U (e f : E) : Matrix K K ℂ := Matrix.of fun a b => X (a,e) (b,f)
  let V (e f : E) : Matrix L L ℂ := Matrix.of fun a b => Y (a,e) (b,f)
  have h : link X Y = ∑ e, ∑ f, U e f ⊗ₖ V e f := by
    ext x y
    simp [link,U,V,Matrix.sum_apply]
  have h' : link (sift A X) (sift B Y) = ∑ e, ∑ f, (A * U e f * Aᴴ) ⊗ₖ (B * V e f * Bᴴ) := by
    ext x y
    simp [link,sift,U,V,Matrix.sum_apply]
  rw [h',compress,h]
  simp only [Matrix.mul_sum,Matrix.sum_mul,conjTranspose_kronecker,← mul_kronecker_mul]

/-- **No local filter on any number of copies helps.** If `X` and `Y` are PPT, the hypothesis of
Theorem A fails for `link X Y`. -/
theorem not_gain {X : Matrix (K × E) (K × E) ℂ} {Y : Matrix (L × E) (L × E) ℂ}
    (hX : PPT X) (hY : PPT Y) : ¬ Gain (link X Y) := by
  classical
  rintro ⟨b,-,I,J,_,_,A,B,T,v,hT,-,hs,hv⟩
  rw [pile_link,compress_link] at hs hv
  have := link_bound hT (sift_ppt A (pile_ppt b hX)) (sift_ppt B (pile_ppt b hY))
  rw [hs,Complex.ofReal_re] at this
  exact absurd hv (not_lt.mpr this)

/-! ## Compositions of PPT maps -/

/-- Choi matrix of a map, input system first. -/
def choi [DecidableEq K] (F : Matrix K K ℂ → Matrix L L ℂ) : Matrix (K × L) (K × L) ℂ :=
  fun x y => F (Matrix.single x.1 y.1 1) x.2 y.2

/-- Exchange the two systems. -/
def swapped (X : Matrix (K × L) (K × L) ℂ) : Matrix (L × K) (L × K) ℂ :=
  X.submatrix Prod.swap Prod.swap

theorem swapped_ppt {X : Matrix (K × L) (K × L) ℂ} (h : PPT X) : PPT (swapped X) := by
  refine ⟨h.1.submatrix _,?_⟩
  have e : turn (swapped X) = (turn X)ᵀ.submatrix Prod.swap Prod.swap := rfl
  rw [e]
  exact h.2.transpose.submatrix _

theorem choi_comp [DecidableEq K] [DecidableEq E] (F : Matrix K K ℂ → Matrix E E ℂ)
    (G : Matrix E E ℂ →ₗ[ℂ] Matrix L L ℂ) :
    choi (fun X => G (F X)) = link (choi F) (swapped (choi G)) := by
  ext x y
  have h (M : Matrix E E ℂ) : G M = ∑ e, ∑ f, M e f • G (Matrix.single e f 1) := by
    conv_lhs => rw [matrix_eq_sum_single M]
    simp only [map_sum]
    refine sum_congr rfl fun e _ => sum_congr rfl fun f _ => ?_
    rw [← map_smul,Matrix.smul_single,smul_eq_mul,mul_one]
  simp only [choi,link,swapped]
  rw [h]
  simp [Matrix.sum_apply,choi]

/-- The Choi matrix of a composition of two PPT maps never satisfies the hypothesis of
Theorem A. -/
theorem not_gain_comp [DecidableEq K] [DecidableEq E] {F : Matrix K K ℂ → Matrix E E ℂ}
    {G : Matrix E E ℂ →ₗ[ℂ] Matrix L L ℂ} (hF : PPT (choi F)) (hG : PPT (choi G)) :
    ¬ Gain (choi fun X => G (F X)) := by
  rw [choi_comp]
  exact not_gain hF (swapped_ppt hG)

theorem gain_smul {R : Matrix (K × L) (K × L) ℂ} {c : ℝ} (hc : 0 < c)
    (h : Gain ((c:ℂ) • R)) : Gain R := by
  obtain ⟨b,hb,I,J,_,_,A,B,T,v,hT,hv,hs,hu⟩ := h
  have e : pile b ((c:ℂ) • R) = ((c^b : ℝ) : ℂ) • pile b R := by
    ext x y
    simp [pile_apply,prod_mul_distrib]
  have e' : compress (pile b ((c:ℂ) • R)) A B = ((c^b : ℝ) : ℂ) • compress (pile b R) A B := by
    rw [e]; simp only [compress,Matrix.mul_smul,Matrix.smul_mul]
  have cb : 0 < c^b := pow_pos hc b
  have cz : ((c^b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr cb.ne'
  rw [e'] at hs hu
  refine ⟨b,hb,I,J,_,_,A,B,T,v/c^b,hT,div_pos hv cb,?_,?_⟩
  · rw [Matrix.trace_smul,smul_eq_mul] at hs
    rw [Complex.ofReal_div,← hs,mul_div_cancel_left₀ _ cz]
  · rw [pairing_scale,norm_mul,Complex.norm_real,Real.norm_of_nonneg cb.le] at hu
    rw [div_lt_iff₀ cb,mul_comm]
    exact hu

/-! ## Positivity and white noise -/

theorem link_psd {X : Matrix (K × E) (K × E) ℂ} {Y : Matrix (L × E) (L × E) ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) : (link X Y).PosSemidef := by
  classical
  let W : Matrix ((K × E) × (L × E)) (K × L) ℂ :=
    Matrix.of fun p q => if p.1.1 = q.1 ∧ p.2.1 = q.2 ∧ p.1.2 = p.2.2 then 1 else 0
  have e : link X Y = Wᴴ * (X ⊗ₖ Y) * W := by
    ext ⟨k,l⟩ ⟨k',l'⟩
    simp only [Matrix.mul_apply,conjTranspose_apply,kroneckerMap_apply,W,of_apply,link,
      Fintype.sum_prod_type,ite_and,apply_ite (star : ℂ → ℂ),star_one,star_zero,
      ite_mul,one_mul,zero_mul,mul_ite,mul_one,mul_zero,sum_ite_eq,sum_ite_eq',mem_univ,if_true,
      Finset.sum_ite_irrel,sum_const_zero]
    rw [sum_comm]
  rw [e]
  exact (hX.kronecker hY).conjTranspose_mul_mul_same W

theorem partialB_link (X : Matrix (K × E) (K × E) ℂ) (Y : Matrix (L × E) (L × E) ℂ) :
    partialB (link X Y) = link X (turn Y) := rfl

variable {G : Type} [Fintype G]

/-- Block sum over the second systems. -/
def join (X : Matrix (K × E) (K × E) ℂ) (X' : Matrix (K × G) (K × G) ℂ) :
    Matrix (K × (E ⊕ G)) (K × (E ⊕ G)) ℂ :=
  (fromBlocks X 0 0 X').submatrix (Equiv.prodSumDistrib K E G) (Equiv.prodSumDistrib K E G)

theorem join_psd {X : Matrix (K × E) (K × E) ℂ} {X' : Matrix (K × G) (K × G) ℂ}
    (h : X.PosSemidef) (h' : X'.PosSemidef) : (join X X').PosSemidef := by
  classical
  obtain ⟨A,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  obtain ⟨B,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h'.nonneg
  have e : fromBlocks (star A * A) 0 0 (star B * B) =
      (fromBlocks A 0 0 B)ᴴ * fromBlocks A 0 0 B := by
    simp [fromBlocks_conjTranspose,fromBlocks_multiply,star_eq_conjTranspose]
  rw [join,e]
  exact (posSemidef_conjTranspose_mul_self _).submatrix _

theorem turn_join (X : Matrix (K × E) (K × E) ℂ) (X' : Matrix (K × G) (K × G) ℂ) :
    turn (join X X') = join (turn X) (turn X') := by
  ext ⟨k,e⟩ ⟨k',f⟩
  rcases e with e | e <;> rcases f with f | f <;> simp [turn,join]

theorem join_ppt {X : Matrix (K × E) (K × E) ℂ} {X' : Matrix (K × G) (K × G) ℂ}
    (h : PPT X) (h' : PPT X') : PPT (join X X') :=
  ⟨join_psd h.1 h'.1,turn_join X X' ▸ join_psd h.2 h'.2⟩

theorem link_join (X : Matrix (K × E) (K × E) ℂ) (X' : Matrix (K × G) (K × G) ℂ)
    (Y : Matrix (L × E) (L × E) ℂ) (Y' : Matrix (L × G) (L × G) ℂ) :
    link (join X X') (join Y Y') = link X Y + link X' Y' := by
  ext x y
  simp [link,join,Fintype.sum_sum_type]

theorem one_ppt [DecidableEq K] [DecidableEq E] : PPT (1 : Matrix (K × E) (K × E) ℂ) := by
  have e : turn (1 : Matrix (K × E) (K × E) ℂ) = 1 := by
    ext ⟨k,e⟩ ⟨k',f⟩
    simp [turn,Matrix.one_apply,eq_comm]
  exact ⟨PosSemidef.one,e ▸ PosSemidef.one⟩

theorem smul_ppt {X : Matrix (K × E) (K × E) ℂ} (h : PPT X) {c : ℝ} (hc : 0 ≤ c) :
    PPT ((c:ℂ) • X) := ⟨h.1.smul (Complex.zero_le_real.mpr hc),h.2.smul (Complex.zero_le_real.mpr hc)⟩

/-- Adding white noise to a join of two PPT operators does not make it detectable. -/
theorem not_gain_noise [DecidableEq K] [DecidableEq L] {X : Matrix (K × E) (K × E) ℂ}
    {Y : Matrix (L × E) (L × E) ℂ} (hX : PPT X) (hY : PPT Y) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ¬ Gain ((a:ℂ) • link X Y + (c:ℂ) • (1 : Matrix (K × L) (K × L) ℂ)) := by
  have e : (a:ℂ) • link X Y + (c:ℂ) • (1 : Matrix (K × L) (K × L) ℂ) =
      link (join ((a:ℂ) • X) ((c:ℂ) • (1 : Matrix (K × Unit) (K × Unit) ℂ)))
        (join Y (1 : Matrix (L × Unit) (L × Unit) ℂ)) := by
    rw [link_join]
    ext ⟨k,l⟩ ⟨k',l'⟩
    by_cases h : k = k' <;> by_cases h' : l = l' <;>
      simp [link,mul_sum,mul_assoc,h,h']
  rw [e]
  exact not_gain (join_ppt (smul_ppt hX ha) (smul_ppt one_ppt hc)) (join_ppt hY one_ppt)

/-- If a composition of two PPT maps has a Choi matrix that is not separable, its normalization
is an entangled PPT state that Theorem A does not reach at any block size. -/
theorem undetected_state {m n : ℕ} [DecidableEq E]
    {F : Mat (Fin m) → Matrix E E ℂ} {G : Matrix E E ℂ →ₗ[ℂ] Mat (Fin n)}
    (hF : PPT (choi F)) (hG : PPT (choi G)) (hs : ¬ Locc.Separable (choi fun X => G (F X))) :
    ∃ c : ℝ, 0 < c ∧ let ρ := (c:ℂ) • choi fun X => G (F X)
      density ρ ∧ (partialB ρ).PosSemidef ∧ ¬ Locc.Separable ρ ∧ ¬ Gain ρ := by
  have hp : (choi fun X => G (F X)).PosSemidef := by
    rw [choi_comp]; exact link_psd hF.1 (swapped_ppt hG).1
  have hq : (partialB (choi fun X => G (F X))).PosSemidef := by
    rw [choi_comp,partialB_link]; exact link_psd hF.1 (swapped_ppt hG).2
  set Z := choi fun X => G (F X) with hZ
  have hz : Z ≠ 0 := fun h => hs (h ▸ Locc.Separable.zero)
  have t := Theory.BellSigns.trace_positive hp hz
  have r := Theory.BellSigns.trace_real hp
  have c0 := Complex.zero_le_real.mpr (inv_nonneg.mpr t.le)
  refine ⟨Z.trace.re⁻¹,inv_pos.mpr t,⟨hp.smul c0,?_⟩,hq.smul c0,fun h => hs ?_,fun h => ?_⟩
  · rw [Matrix.trace_smul,smul_eq_mul]
    nth_rewrite 2 [r]
    rw [← Complex.ofReal_mul,inv_mul_cancel₀ t.ne',Complex.ofReal_one]
  · have := h.smul t.le
    rwa [smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ t.ne',Complex.ofReal_one,one_smul] at this
  · exact not_gain_comp hF hG (gain_smul (inv_pos.mpr t) h)

/-- The same with full rank: the class left open by Proposition 8.2 is not empty if some
composition of two PPT maps has a Choi matrix that is not separable. -/
theorem undetected_full_rank {m n : ℕ} [DecidableEq E]
    {F : Mat (Fin m) → Matrix E E ℂ} {G : Matrix E E ℂ →ₗ[ℂ] Mat (Fin n)}
    (hF : PPT (choi F)) (hG : PPT (choi G)) (hs : ¬ Locc.Separable (choi fun X => G (F X))) :
    ∃ ρ : Mat (Fin m × Fin n), density ρ ∧ ρ.PosDef ∧ (partialB ρ).PosDef ∧
      ¬ Locc.Separable ρ ∧ ¬ Gain ρ := by
  obtain ⟨c,hc,hd,hq,he,-⟩ := undetected_state hF hG hs
  set ρ := (c:ℂ) • choi fun X => G (F X) with hρ
  have hn : Nonempty (Fin m × Fin n) := by
    by_contra h
    let _ := not_nonempty_iff.mp h
    exact one_ne_zero (hd.2.symm.trans (by simp [trace]))
  have : Nonempty (Fin m) := ⟨hn.some.1⟩
  have : Nonempty (Fin n) := ⟨hn.some.2⟩
  obtain ⟨s,h0,h1,hw⟩ := whiten_entangled (fun h => he ((separable_iff_hull hd.2).mpr h))
  obtain ⟨p,t⟩ := whiten_density hd.1 hd.2 h0 h1
  have q := (whiten_density hq (show (partialB ρ).trace = 1 from hd.2) h0 h1).1
  have e : partialB (whiten ρ s) = whiten (partialB ρ) s := by
    ext ⟨i,j⟩ ⟨i',j'⟩
    by_cases h : i = i' <;> by_cases h' : j = j' <;>
      simp [partialB,whiten,Matrix.one_apply,h,h',eq_comm]
  refine ⟨whiten ρ s,⟨p.posSemidef,t⟩,p,e ▸ q,fun h => hw ((separable_iff_hull t).mp h),?_⟩
  have w : whiten ρ s = (((1-s)*c : ℝ) : ℂ) • link (choi F) (swapped (choi G)) +
      ((s*(Fintype.card (Fin m × Fin n) : ℝ)⁻¹ : ℝ) : ℂ) • 1 := by
    rw [whiten,hρ,choi_comp]
    ext i j
    simp only [Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
    push_cast
    ring
  rw [w]
  exact not_gain_noise hF (swapped_ppt hG) (mul_nonneg (sub_nonneg.mpr h1.le) hc.le)
    (mul_nonneg h0.le (inv_nonneg.mpr (Nat.cast_nonneg _)))

end
end Theory.BellSigns.Composition
