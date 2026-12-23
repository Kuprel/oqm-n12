import math.RankBound

/-!
# Two-qubit supports and states of rank at most three

`separable_of_marg_le_two`: a positive operator with marginals of rank at most two that filtered
realignment does not detect is separable. `separable_of_rank_le_three`: the same for operators of rank
at most three. `conclusion_of_small` and `two_qubits`: so N12 holds for these states.

A positive definite two-qubit operator has local filters that make both marginals scalar
(`min_filter`, `scalar_of_min`). Then the singular values of its correlation matrix decide both the
realignment criterion and separability (`separable_normal`). Operators without full rank follow by
adding white noise (`Good.add_one`, `separable_of_noise`).
-/

namespace Theory.BellSigns.RankBound
open Finset Matrix UnsolvedTargets
open scoped Kronecker ComplexOrder MatrixOrder
noncomputable section
set_option linter.unusedSectionVars false

section Criterion
variable {K L I J : Type} [Fintype K] [Fintype L] [Fintype I] [Fintype J] [DecidableEq K] [DecidableEq L]

/-- One copy satisfies the realignment criterion after every pair of local filters. -/
def Good (σ : Matrix (K × L) (K × L) ℂ) : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (A : Matrix I K ℂ) (B : Matrix J L ℂ) (T : I × I → J × J → ℂ),
    Contractive T → ‖pairing T (align (compress σ A B))‖ ≤ (compress σ A B).trace.re

theorem good_of_not_gain {σ : Matrix (K × L) (K × L) ℂ} (hσ : σ.PosSemidef) (h : ¬Gain σ) : Good σ := by
  intro I J _ _ A B T hT
  by_contra hc
  push Not at hc
  have p : (compress σ A B).PosSemidef := hσ.mul_mul_conjTranspose_same _
  have h0 := (Complex.nonneg_iff.mp p.trace_nonneg).1
  have hr : (compress σ A B).trace = ((compress σ A B).trace.re : ℂ) :=
    Complex.ext rfl (by simpa using (Complex.nonneg_iff.mp p.trace_nonneg).2.symm)
  let A' : Matrix I (Fin 1 → K) ℂ := Matrix.of fun i f => A i (f 0)
  let B' : Matrix J (Fin 1 → L) ℂ := Matrix.of fun i f => B i (f 0)
  have e : compress (pile 1 σ) A' B' = compress σ A B := by
    ext x y
    simp only [compress,Matrix.mul_apply,conjTranspose_apply,kroneckerMap_apply]
    let f : (Fin 1 → K) × (Fin 1 → L) ≃ K × L := (Equiv.funUnique _ _).prodCongr (Equiv.funUnique _ _)
    refine Fintype.sum_equiv f _ _ fun u => ?_
    congr 1
    refine Fintype.sum_equiv f _ _ fun v => ?_
    simp only [f,A',B',pile_apply,Matrix.of_apply,Fin.prod_univ_one]
    rfl
  refine h ⟨1,one_pos,I,J,inferInstance,inferInstance,A',B',T,(compress σ A B).trace.re,hT,?_,?_,?_⟩
  · refine h0.lt_of_ne fun z => ?_
    have : compress σ A B = 0 := p.trace_eq_zero_iff.mp (by rw [hr,← z,Complex.ofReal_zero])
    rw [this] at hc
    simp [pairing,align] at hc
  · rw [e]; exact hr
  · rw [e]; exact hc

theorem Good.filter {σ : Matrix (K × L) (K × L) ℂ} (h : Good σ) [DecidableEq I] [DecidableEq J]
    (C : Matrix I K ℂ) (D : Matrix J L ℂ) : Good (compress σ C D) := by
  intro I' J' _ _ A B T hT
  have e : compress (compress σ C D) A B = compress σ (A * C) (B * D) := by
    simp only [compress,mul_kronecker_mul,conjTranspose_mul,Matrix.mul_assoc]
  rw [e]
  exact h I' J' _ _ T hT

theorem size_gram (A : Matrix I K ℂ) : size (fun x : I × I => (A * Aᴴ) x.1 x.2) ≤ (A * Aᴴ).trace.re := by
  have t : (A * Aᴴ).trace.re = ∑ i, mass (A i) := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.re_sum,mass]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
  have h0 : 0 ≤ ∑ i, mass (A i) := sum_nonneg fun i _ => mass_nonneg _
  rw [t]
  refine Real.sqrt_le_iff.mpr ⟨h0,?_⟩
  rw [mass,Fintype.sum_prod_type,sq,sum_mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have c := cauchy (A i) (fun k => star (A j k))
  have m : mass (fun k => star (A j k)) = mass (A j) := by simp [mass]
  have e : (A * Aᴴ) i j = ∑ k, A i k * star (A j k) := by simp [Matrix.mul_apply]
  rw [e]
  calc _ ≤ (size (A i) * size (fun k => star (A j k)))^2 := by gcongr
    _ = _ := by rw [mul_pow,size_sq,size_sq,m]

theorem Good.add_one {σ : Matrix (K × L) (K × L) ℂ} (h : Good σ) {ε : ℝ} (hε : 0 ≤ ε) :
    Good (σ + (ε : ℂ) • 1) := by
  intro I J _ _ A B T hT
  have e : compress (σ + (ε : ℂ) • 1) A B = compress σ A B + (ε : ℂ) • ((A * Aᴴ) ⊗ₖ (B * Bᴴ)) := by
    simp only [compress,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
      conjTranspose_kronecker,← mul_kronecker_mul]
  have p : pairing T (align (compress (σ + (ε : ℂ) • 1) A B)) = pairing T (align (compress σ A B)) +
      ε * pairing T (fun x y => (A * Aᴴ) x.1 x.2 * (B * Bᴴ) y.1 y.2) := by
    rw [e]
    simp only [pairing,align,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,kroneckerMap_apply,mul_add,
      sum_add_distrib,mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have nA := (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose A).trace_nonneg)
  have nB := (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose B).trace_nonneg)
  have b := hT.bilinear (fun x : I × I => (A * Aᴴ) x.1 x.2) (fun y : J × J => (B * Bᴴ) y.1 y.2)
  have b2 := mul_le_mul (size_gram A) (size_gram B) (size_nonneg _) nA.1
  rw [p,e,Matrix.trace_add,Matrix.trace_smul,trace_kronecker,Complex.add_re,smul_eq_mul,
    Complex.re_ofReal_mul,Complex.mul_re,← nA.2,← nB.2,zero_mul,sub_zero]
  refine (norm_add_le _ _).trans (add_le_add (h I J A B T hT) ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hε]
  exact mul_le_mul_of_nonneg_left (b.trans b2) hε

/-- A positive matrix of rank at most two is supported on the range of an isometry from `ℂ²`. -/
theorem support_two {M : Matrix K K ℂ} (hM : M.PosSemidef) (hr : M.rank ≤ 2) :
    ∃ V : Matrix K (Fin 2) ℂ, V * Vᴴ * M = M := by
  let U : Matrix K K ℂ := hM.isHermitian.eigenvectorUnitary.1
  let e := hM.isHermitian.eigenvalues
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary
  have hs : M = U * diagonal (fun i => (e i : ℂ)) * Uᴴ := by
    have := hM.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hc : Fintype.card {i // e i ≠ 0} ≤ Fintype.card (Fin 2) := by
    rw [← hM.isHermitian.rank_eq_card_non_zero_eigs,Fintype.card_fin]; exact hr
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le hc
  let E : Matrix K (Fin 2) ℂ := Matrix.of fun i a => if h : e i ≠ 0 then (if φ ⟨i,h⟩ = a then 1 else 0) else 0
  have hE : E * Eᴴ = diagonal (fun i => if e i = 0 then 0 else 1) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [E,conjTranspose_apply,Matrix.of_apply]
    by_cases hi : e i = 0
    · by_cases hij : i = j <;> simp [hi,hij]
    by_cases hj : e j = 0
    · have hij : i ≠ j := fun h => hi (h ▸ hj)
      simp [hj,hij]
    simp only [ne_eq,hi,hj,not_false_eq_true,dif_pos,apply_ite star,star_one,star_zero,mul_ite,mul_one,
      mul_zero,Finset.sum_ite_eq,mem_univ,if_true,φ.injective.eq_iff,
      Subtype.mk.injEq,Matrix.diagonal_apply,if_false]
  refine ⟨U * E,?_⟩
  calc U * E * (U * E)ᴴ * M = U * (E * Eᴴ) * (Uᴴ * U) * diagonal (fun i => (e i : ℂ)) * Uᴴ := by
        conv_lhs => rw [hs]
        simp only [conjTranspose_mul,Matrix.mul_assoc]
    _ = M := by
        rw [hE,hU,Matrix.mul_one,Matrix.mul_assoc U,diagonal_mul_diagonal]
        conv_rhs => rw [hs]
        congr 3
        ext i
        split_ifs with h <;> simp [h]

/-- A positive operator is unchanged by a filter that fixes its marginal. -/
theorem filter_fix {σ : Matrix (K × L) (K × L) ℂ} (hσ : σ.PosSemidef) {P : Matrix K K ℂ}
    (h : P * margA σ = margA σ) : (P ⊗ₖ (1 : Matrix L L ℂ)) * σ = σ := by
  obtain ⟨R,_,_,G,-,e⟩ := factor hσ
  let g : Matrix (K × L) R ℂ := Matrix.of G
  have eg : σ = g * gᴴ := by rw [e]; ext x y; simp [g,Matrix.mul_apply]
  let Q := (1 - P) ⊗ₖ (1 : Matrix L L ℂ)
  have p : (Q * σ * Qᴴ).PosSemidef := hσ.mul_mul_conjTranspose_same Q
  have t : (Q * σ * Qᴴ).trace = ((1 - P) * margA σ * (1 - P)ᴴ).trace := by
    simp only [Q,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,conjTranspose_apply,kroneckerMap_apply,
      Fintype.sum_prod_type,margA,Matrix.of_apply,Matrix.one_apply,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,
      sum_ite_eq,mem_univ,if_true,apply_ite star,star_zero,mul_sum,sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k' _ => ?_
    rw [sum_comm]
  have z : (1 - P) * margA σ = 0 := by rw [Matrix.sub_mul,h,Matrix.one_mul,sub_self]
  rw [z,Matrix.zero_mul,Matrix.trace_zero] at t
  have z2 := p.trace_eq_zero_iff.mp t
  have z3 : (Q * g) * (Q * g)ᴴ = 0 := by
    rw [← z2,eg]; simp only [conjTranspose_mul,Matrix.mul_assoc]
  have z4 := Matrix.self_mul_conjTranspose_eq_zero.mp z3
  have z5 : Q * σ = 0 := by rw [eg,← Matrix.mul_assoc,z4,Matrix.zero_mul]
  have q : Q = 1 - P ⊗ₖ (1 : Matrix L L ℂ) := by
    ext x y
    by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2 = y.2 <;>
      simp [Q,kroneckerMap_apply,Matrix.one_apply,Prod.ext_iff,h1,h2]
  rw [q,Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at z5
  exact z5.symm
end Criterion

section NormalForm
/-- A positive `2 × 2` matrix whose trace cannot be lowered by filters of determinant one is scalar. -/
theorem scalar_of_min {M : Mat (Fin 2)} (hM : M.PosSemidef)
    (h : ∀ X : Mat (Fin 2), X.det = 1 → M.trace.re ≤ (X * M * Xᴴ).trace.re) :
    ∃ c : ℝ, 0 ≤ c ∧ M = (c : ℂ) • 1 := by
  have a0 := Complex.nonneg_iff.mp (hM.diag_nonneg (i := 0))
  have b0 := Complex.nonneg_iff.mp (hM.diag_nonneg (i := 1))
  have hz : M 1 0 = star (M 0 1) := by
    rw [← conjTranspose_apply,hM.isHermitian.eq]
  set a := (M 0 0).re with ha
  set b := (M 1 1).re with hb
  have ea : M 0 0 = (a : ℂ) := Complex.ext rfl (by simpa using a0.2.symm)
  have eb : M 1 1 = (b : ℂ) := Complex.ext rfl (by simpa using b0.2.symm)
  have q (w : ℂ) : 0 ≤ 2 * (w * star (M 0 1)).re + ‖w‖^2 * b := by
    have := h !![1,w;0,1] (by simp [Matrix.det_fin_two])
    simp only [Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,conjTranspose_apply,Matrix.of_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val',Matrix.cons_val_fin_one,hz,ea,eb] at this
    have n : w * (b:ℂ) * star w = ((‖w‖^2 * b : ℝ) : ℂ) := by
      rw [mul_right_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]; push_cast; ring
    have n2 : (M 0 1 * star w).re = (w * star (M 0 1)).re := by
      simp [Complex.mul_re]; ring
    simp only [star_one,mul_one,one_mul,zero_mul,zero_add,star_zero,mul_zero,add_mul,
      Complex.add_re,n,Complex.ofReal_re,n2] at this
    linarith
  have z0 : M 0 1 = 0 := by
    by_contra hne
    set z := M 0 1
    have hp : 0 < ‖z‖^2 := by positivity
    have hf : 0 < b + 1 := by linarith [b0.1]
    have h := q (-(((b + 1)⁻¹ : ℝ) : ℂ) * z)
    have e1 : (-(((b + 1)⁻¹ : ℝ) : ℂ) * z * star z).re = -((b + 1)⁻¹ * ‖z‖^2) := by
      rw [mul_assoc,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
        neg_mul,Complex.neg_re,← Complex.ofReal_mul,Complex.ofReal_re]
    have e2 : ‖-(((b + 1)⁻¹ : ℝ) : ℂ) * z‖^2 = (b + 1)⁻¹^2 * ‖z‖^2 := by
      rw [norm_mul,norm_neg,Complex.norm_real,mul_pow,Real.norm_eq_abs,sq_abs]
    rw [e1,e2] at h
    have t : 0 < (b + 1)⁻¹ := inv_pos.mpr hf
    have u : (b + 1)⁻¹ * b ≤ 1 := by
      rw [inv_mul_le_iff₀ hf]
      linarith
    nlinarith [mul_pos t hp,mul_le_mul_of_nonneg_left u (mul_pos t hp).le]
  have sq (x : ℝ) (hx : 0 < x) : a + b ≤ x * a + x⁻¹ * b := by
    have hs : (√x : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hx).ne'
    have := h !![(√x : ℂ),0;0,(√x : ℂ)⁻¹] (by simp [Matrix.det_fin_two,hs])
    have e1 : (√x : ℂ) * (√x : ℂ) = (x : ℂ) := by exact_mod_cast Real.mul_self_sqrt hx.le
    have s1 : star (√x : ℂ) = √x := Complex.conj_ofReal _
    simp only [Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,conjTranspose_apply,Matrix.of_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val',Matrix.cons_val_fin_one,ea,eb,z0,hz,
      star_zero,mul_zero,zero_mul,add_zero,zero_add,star_inv₀,s1] at this
    have e2 : (√x : ℂ) * a * √x = ((x * a : ℝ) : ℂ) := by push_cast; rw [← e1]; ring
    have e3 : (√x : ℂ)⁻¹ * b * (√x : ℂ)⁻¹ = ((x⁻¹ * b : ℝ) : ℂ) := by
      push_cast; rw [← e1,mul_inv]; ring
    rw [e2,e3] at this
    simpa only [Complex.add_re,Complex.ofReal_re] using this
  have ab : a = b := by
    rcases a0.1.eq_or_lt with ha0 | ha0
    · have := sq 2 two_pos
      rw [← ha0] at this ⊢
      linarith [b0.1]
    · have hs : 0 < a + b := by linarith [b0.1]
      have := sq ((a + b) / (2 * a)) (by positivity)
      have e1 : (a + b) / (2 * a) * a = (a + b) / 2 := by field_simp
      have e2 : ((a + b) / (2 * a))⁻¹ * b = 2 * a * b / (a + b) := by rw [inv_div]; ring
      rw [e1,e2] at this
      have : (a + b) / 2 ≤ 2 * a * b / (a + b) := by linarith
      rw [le_div_iff₀ hs] at this
      nlinarith [sq_nonneg (a - b)]
  refine ⟨a,a0.1,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ea,eb,z0,hz,ab]

theorem two_le_mass {A : Mat (Fin 2)} (h : A.det = 1) : 2 ≤ (A * Aᴴ).trace.re := by
  rw [Matrix.det_fin_two] at h
  have e : (A * Aᴴ).trace.re = ‖A 0 0‖^2 + ‖A 0 1‖^2 + (‖A 1 0‖^2 + ‖A 1 1‖^2) := by
    simp only [Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,conjTranspose_apply,Complex.star_def,
      Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.add_re,Complex.ofReal_re]
  have n : 1 ≤ ‖A 0 0‖ * ‖A 1 1‖ + ‖A 0 1‖ * ‖A 1 0‖ := by
    rw [← norm_mul,← norm_mul]
    calc (1:ℝ) = ‖A 0 0 * A 1 1 - A 0 1 * A 1 0‖ := by rw [h,norm_one]
      _ ≤ _ := norm_sub_le _ _
  rw [e]
  nlinarith [sq_nonneg (‖A 0 0‖ - ‖A 1 1‖),sq_nonneg (‖A 0 1‖ - ‖A 1 0‖)]

theorem trace_compress_one (A B : Mat (Fin 2)) :
    (compress (1 : Mat (Fin 2 × Fin 2)) A B).trace.re = (A * Aᴴ).trace.re * (B * Bᴴ).trace.re := by
  have nA := (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose A).trace_nonneg)
  rw [compress,Matrix.mul_one,conjTranspose_kronecker,← mul_kronecker_mul,trace_kronecker,Complex.mul_re,
    ← nA.2,zero_mul,sub_zero]

/-- A continuous function on pairs that grows with both factors attains its minimum. -/
theorem min_pair {E : Type} [TopologicalSpace E] {f : E × E → ℝ} {g : E → ℝ} {D : Set E} {l : ℝ} (hl : 0 < l)
    (low : ∀ A B, l * (g A * g B) ≤ f (A,B)) (g2 : ∀ A ∈ D, 2 ≤ g A) (cf : Continuous f)
    (cs : ∀ c, IsCompact {A | A ∈ D ∧ g A ≤ c}) {e : E} (he : e ∈ D) (ge : g e = 2) :
    ∃ A ∈ D, ∃ B ∈ D, ∀ X ∈ D, ∀ Y ∈ D, f (A,B) ≤ f (X,Y) := by
  set f0 := f (e,e) with hf0
  have l0 := low e e
  rw [ge,← hf0] at l0
  have s1 : e ∈ {A | A ∈ D ∧ g A ≤ f0 / (2 * l)} := by
    refine ⟨he,?_⟩
    rw [le_div_iff₀ (by positivity),ge]
    linarith
  obtain ⟨⟨A,B⟩,⟨hA,hB⟩,hm⟩ := ((cs (f0 / (2 * l))).prod (cs (f0 / (2 * l)))).exists_isMinOn
    ⟨(e,e),⟨s1,s1⟩⟩ cf.continuousOn
  have hm' := isMinOn_iff.mp hm
  refine ⟨A,hA.1,B,hB.1,fun X hX Y hY => ?_⟩
  have x2 := g2 X hX
  have y2 := g2 Y hY
  by_cases c1 : g X ≤ f0 / (2 * l)
  · by_cases c2 : g Y ≤ f0 / (2 * l)
    · exact hm' (X,Y) ⟨⟨hX,c1⟩,⟨hY,c2⟩⟩
    · have := (div_lt_iff₀ (by positivity)).mp (not_le.mp c2)
      refine (hm' (e,e) ⟨s1,s1⟩).trans (le_trans ?_ (low X Y))
      nlinarith [mul_pos hl (by linarith : 0 < g Y)]
  · have := (div_lt_iff₀ (by positivity)).mp (not_le.mp c1)
    refine (hm' (e,e) ⟨s1,s1⟩).trans (le_trans ?_ (low X Y))
    nlinarith [mul_pos hl (by linarith : 0 < g X)]

theorem gap_below {σ : Mat (Fin 2 × Fin 2)} (hσ : σ.PosDef) :
    ∃ l : ℝ, 0 < l ∧ (σ - (l:ℂ) • 1).PosSemidef := by
  let U : Mat (Fin 2 × Fin 2) := hσ.isHermitian.eigenvectorUnitary.1
  let e := hσ.isHermitian.eigenvalues
  have hU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hσ.isHermitian.eigenvectorUnitary
  have hs : σ = U * diagonal (fun i => (e i : ℂ)) * Uᴴ := by
    have := hσ.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  obtain ⟨i0,h0⟩ := Finite.exists_min e
  refine ⟨e i0,hσ.eigenvalues_pos i0,?_⟩
  have : σ - (e i0:ℂ) • 1 = U * diagonal (fun i => (e i : ℂ) - e i0) * Uᴴ := by
    have d : diagonal (fun i => (e i : ℂ) - e i0) = diagonal (fun i => (e i : ℂ)) - (e i0:ℂ) • (1 : Mat (Fin 2 × Fin 2)) := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [d,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hU']
    conv_lhs => rw [hs]
  rw [this]
  refine (PosSemidef.diagonal fun i => ?_).mul_mul_conjTranspose_same U
  rw [← Complex.ofReal_sub]
  exact Complex.zero_le_real.mpr (sub_nonneg.mpr (h0 i))

theorem gram_two (A : Mat (Fin 2)) : (A * Aᴴ).trace.re = ∑ i, ∑ j, ‖A i j‖^2 := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.re_sum,Complex.ofReal_re]

open scoped Matrix.Norms.Elementwise in
theorem det_compact (c : ℝ) : IsCompact {A : Mat (Fin 2) | A ∈ {A : Mat (Fin 2) | A.det = 1} ∧ (A * Aᴴ).trace.re ≤ c} := by
  refine (isCompact_closedBall (0 : Mat (Fin 2)) (c + 1)).of_isClosed_subset ?_ ?_
  · exact (isClosed_eq continuous_id.matrix_det continuous_const).inter (isClosed_le (Complex.continuous_re.comp
      (continuous_id.matrix_mul continuous_id.matrix_conjTranspose).matrix_trace) continuous_const)
  · intro A hA
    have k0 : 2 ≤ c := (two_le_mass hA.1).trans hA.2
    rw [Metric.mem_closedBall,dist_zero_right,Matrix.norm_le_iff (by linarith)]
    intro i j
    have t1 : ‖A i j‖^2 ≤ c := by
      refine le_trans ?_ hA.2
      rw [gram_two]
      exact (single_le_sum (f := fun j => ‖A i j‖^2) (fun _ _ => by positivity) (mem_univ j)).trans
        (single_le_sum (f := fun i => ∑ j, ‖A i j‖^2) (fun _ _ => by positivity) (mem_univ i))
    nlinarith [norm_nonneg (A i j),sq_nonneg (‖A i j‖ - 1)]

theorem compress_continuous (σ : Mat (Fin 2 × Fin 2)) :
    Continuous fun p : Mat (Fin 2) × Mat (Fin 2) => (compress σ p.1 p.2).trace.re := by
  unfold compress
  refine Complex.continuous_re.comp (Continuous.matrix_trace ?_)
  have : Continuous fun p : Mat (Fin 2) × Mat (Fin 2) => p.1 ⊗ₖ p.2 := by
    refine continuous_matrix fun i j => ?_
    simp only [kroneckerMap_apply]
    fun_prop
  exact (this.matrix_mul continuous_const).matrix_mul this.matrix_conjTranspose

/-- **Filter normal form** for two qubits: the trace attains its minimum over filters of determinant one. -/
theorem min_filter {σ : Mat (Fin 2 × Fin 2)} (hσ : σ.PosDef) :
    ∃ A B : Mat (Fin 2), A.det = 1 ∧ B.det = 1 ∧ ∀ X Y : Mat (Fin 2), X.det = 1 → Y.det = 1 →
      (compress σ A B).trace.re ≤ (compress σ X Y).trace.re := by
  obtain ⟨l,hl,hs⟩ := gap_below hσ
  have low (A B : Mat (Fin 2)) : l * ((A * Aᴴ).trace.re * (B * Bᴴ).trace.re) ≤ (compress σ A B).trace.re := by
    have p := (hs.mul_mul_conjTranspose_same (A ⊗ₖ B)).trace_nonneg
    have q := (Complex.nonneg_iff.mp p).1
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul] at q
    rw [← trace_compress_one]
    exact sub_nonneg.mp q
  obtain ⟨A,hA,B,hB,h⟩ := min_pair (E := Mat (Fin 2)) (f := fun p => (compress σ p.1 p.2).trace.re)
    (g := fun A => (A * Aᴴ).trace.re) (D := {A | A.det = 1}) hl low (fun A hA => two_le_mass hA)
    (compress_continuous σ) det_compact (e := 1) (by simp) (by simp)
  exact ⟨A,B,hA,hB,fun X Y hX hY => h X hX Y hY⟩
end NormalForm

section Spin
/-- The matrix `u · (σx, σy, σz)`. -/
def bloch (u : Fin 3 → ℝ) : Mat (Fin 2) :=
  !![(u 2 : ℂ), u 0 - Complex.I * u 1; u 0 + Complex.I * u 1, -(u 2 : ℂ)]

theorem bloch_star (u : Fin 3 → ℝ) : (bloch u)ᴴ = bloch u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bloch]
  ring

theorem bloch_sq (u : Fin 3 → ℝ) : bloch u * bloch u = ((∑ i, u i^2 : ℝ) : ℂ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bloch,Fin.sum_univ_three] <;> ring_nf <;> simp

theorem bloch_psd {u : Fin 3 → ℝ} {s : ℝ} (hs : 0 ≤ s) (h : ∑ i, u i^2 = s^2) :
    ((s:ℂ) • 1 + bloch u).PosSemidef := by
  rcases hs.eq_or_lt with h0 | h0
  · have hu (i) : u i = 0 := by
      rw [← h0] at h
      have := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp (h.trans (by norm_num)) i (mem_univ _)
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    have : bloch u = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [bloch,hu]
    rw [this,← h0]
    simpa using PosSemidef.zero
  · have e : (s:ℂ) • 1 + bloch u = (((2 * s)⁻¹ : ℝ) : ℂ) • (((s:ℂ) • 1 + bloch u) * ((s:ℂ) • 1 + bloch u)ᴴ) := by
      have t : (((s:ℂ) • (1 : Mat (Fin 2)) + bloch u) * ((s:ℂ) • 1 + bloch u)ᴴ) = (2 * s : ℂ) • ((s:ℂ) • 1 + bloch u) := by
        rw [conjTranspose_add,conjTranspose_smul,conjTranspose_one,bloch_star,Matrix.mul_add,Matrix.add_mul,
          Matrix.add_mul,bloch_sq,h]
        simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,Complex.star_def,Complex.conj_ofReal]
        push_cast
        module
      have hne : (s:ℂ) ≠ 0 := by exact_mod_cast h0.ne'
      rw [t,smul_smul]
      have : (((2 * s)⁻¹ : ℝ) : ℂ) * (2 * s) = 1 := by push_cast; field_simp
      rw [this,one_smul]
    rw [e]
    exact (posSemidef_self_mul_conjTranspose _).smul (Complex.zero_le_real.mpr (by positivity))

theorem bloch_neg (u : Fin 3 → ℝ) : bloch (-u) = -bloch u := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bloch] <;> ring

theorem bloch_pair {u v : Fin 3 → ℝ} {s : ℝ} (hs : 0 ≤ s) (hu : ∑ i, u i^2 = s^2) (hv : ∑ i, v i^2 = 1) :
    Locc.Separable ((s:ℂ) • 1 + bloch u ⊗ₖ bloch v) := by
  have hv' : ∑ i, v i^2 = 1^2 := by rw [hv,one_pow]
  have p := Locc.separable_product (bloch_psd hs hu) (bloch_psd zero_le_one hv')
  have q := Locc.separable_product (bloch_psd (u := -u) hs (by simpa using hu))
    (bloch_psd (u := -v) zero_le_one (by simpa using hv'))
  convert (p.add q).smul (c := 1/2) (by norm_num) using 1
  rw [bloch_neg,bloch_neg]
  ext x y
  simp only [Matrix.add_apply,Matrix.smul_apply,kroneckerMap_apply,Matrix.neg_apply,smul_eq_mul,
    ← one_kronecker_one (m := Fin 2) (n := Fin 2) (α := ℂ)]
  push_cast
  ring

/-- Singular values of a real matrix. -/
theorem svd (t : Matrix (Fin 3) (Fin 3) ℝ) : ∃ (O Y V : Matrix (Fin 3) (Fin 3) ℝ) (s : Fin 3 → ℝ),
    (∀ r, 0 ≤ s r) ∧ t = Y * Vᵀ ∧ (∀ r, ∑ i, Y i r^2 = s r^2) ∧ (∀ r, ∑ i, V i r^2 = 1) ∧
    ∑ i, ∑ j, O i j * t i j = ∑ r, s r ∧
    ∀ x : Fin 3 → ℝ, ∑ i, (∑ j, O i j * x j)^2 ≤ ∑ j, x j^2 := by
  have hH : (tᵀ * t).PosSemidef := by simpa using posSemidef_conjTranspose_mul_self t
  let V : Matrix (Fin 3) (Fin 3) ℝ := hH.isHermitian.eigenvectorUnitary.1
  let lam := hH.isHermitian.eigenvalues
  have hl (r) : 0 ≤ lam r := hH.eigenvalues_nonneg r
  have hV : Vᵀ * V = 1 := by
    have := Unitary.coe_star_mul_self hH.isHermitian.eigenvectorUnitary
    simpa [star_eq_conjTranspose] using this
  have hV' : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
  have hs : tᵀ * t = V * diagonal lam * Vᵀ := by
    have := hH.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [star_eq_conjTranspose] using this
  let Y := t * V
  have hY : Yᵀ * Y = diagonal lam := by
    calc Yᵀ * Y = Vᵀ * (tᵀ * t) * V := by simp only [Y,transpose_mul,Matrix.mul_assoc]
      _ = (Vᵀ * V) * diagonal lam * (Vᵀ * V) := by rw [hs]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV,Matrix.one_mul,Matrix.mul_one]
  have ht : t = Y * Vᵀ := by simp only [Y,Matrix.mul_assoc,hV',Matrix.mul_one]
  let s : Fin 3 → ℝ := fun r => √(lam r)
  have ss (r) : s r^2 = lam r := Real.sq_sqrt (hl r)
  let D : Matrix (Fin 3) (Fin 3) ℝ := diagonal fun r => (s r)⁻¹
  let O := Y * D * Vᵀ
  have col (r) : ∑ i, Y i r^2 = lam r := by
    have := congrFun (congrFun hY r) r
    simpa [Matrix.mul_apply,sq] using this
  refine ⟨O,Y,V,s,fun r => Real.sqrt_nonneg _,ht,fun r => by rw [col,ss],fun r => ?_,?_,fun x => ?_⟩
  · have := congrFun (congrFun hV r) r
    simpa [Matrix.mul_apply,sq] using this
  · have e : ∑ i, ∑ j, O i j * t i j = (Oᵀ * t).trace := by
      simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,transpose_apply]
      exact sum_comm
    have e2 : Oᵀ * t = V * (D * diagonal lam) * Vᵀ := by
      conv_lhs => rw [ht]
      calc Oᵀ * (Y * Vᵀ) = V * (D * (Yᵀ * Y)) * Vᵀ := by
            simp only [O,D,transpose_mul,transpose_transpose,diagonal_transpose,Matrix.mul_assoc]
        _ = _ := by rw [hY]
    rw [e,e2,Matrix.trace_mul_comm,← Matrix.mul_assoc,hV,Matrix.one_mul,diagonal_mul_diagonal,trace_diagonal]
    refine sum_congr rfl fun r _ => ?_
    rw [← ss,sq,← mul_assoc]
    by_cases h : s r = 0
    · simp [h]
    · rw [inv_mul_cancel₀ h,one_mul]
  · let y := Vᵀ *ᵥ x
    have n1 : ∑ j, x j^2 = ∑ r, y r^2 := by
      have a : ∑ r, y r^2 = y ⬝ᵥ y := by simp [dotProduct,sq]
      have b : ∑ j, x j^2 = x ⬝ᵥ x := by simp [dotProduct,sq]
      rw [a,b]
      simp only [y]
      rw [Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,Matrix.mulVec_mulVec,hV',Matrix.one_mulVec]
    have n2 : ∑ i, (∑ j, O i j * x j)^2 = ∑ r, (s r)⁻¹^2 * lam r * y r^2 := by
      have a : ∑ i, (∑ j, O i j * x j)^2 = (O *ᵥ x) ⬝ᵥ (O *ᵥ x) := by simp [dotProduct,sq,Matrix.mulVec]
      have b : O *ᵥ x = Y *ᵥ (D *ᵥ y) := by simp only [O,y,Matrix.mulVec_mulVec,Matrix.mul_assoc]
      rw [a,b,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,Matrix.mulVec_mulVec,hY]
      simp only [D,dotProduct,Matrix.mulVec_diagonal]
      exact sum_congr rfl fun r _ => by ring
    rw [n1,n2]
    refine sum_le_sum fun r _ => ?_
    rw [← ss]
    by_cases h : s r = 0
    · simp [h]; positivity
    · rw [← mul_pow,inv_mul_cancel₀ h,one_pow,one_mul]

/-- A real contraction is a contraction on complex vectors. -/
theorem complexify {O : Matrix (Fin 3) (Fin 3) ℝ}
    (h : ∀ x : Fin 3 → ℝ, ∑ i, (∑ j, O i j * x j)^2 ≤ ∑ j, x j^2) (d : Fin 3 → ℂ) :
    ∑ i, ‖∑ j, (O i j : ℂ) * d j‖^2 ≤ ∑ j, ‖d j‖^2 := by
  have a (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
  simp only [a,sum_add_distrib,Complex.re_sum,Complex.im_sum,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  exact add_le_add (h _) (h _)

/-- The realignment test built from a real contraction. -/
def spinTest (O : Matrix (Fin 3) (Fin 3) ℝ) (p q : Fin 2 × Fin 2) : ℂ :=
  2⁻¹ * ((1 : Mat (Fin 2)) p.2 p.1 * (1 : Mat (Fin 2)) q.2 q.1 +
    ∑ i, ∑ j, (O i j : ℂ) * (bloch (Pi.single i 1) p.2 p.1 * bloch (Pi.single j 1) q.2 q.1))

theorem spin_contract {O : Matrix (Fin 3) (Fin 3) ℝ}
    (h : ∀ x : Fin 3 → ℝ, ∑ i, (∑ j, O i j * x j)^2 ≤ ∑ j, x j^2) : Contractive (spinTest O) := by
  intro w
  let d : Fin 3 → ℂ := ![w (0,1) + w (1,0), Complex.I * w (0,1) - Complex.I * w (1,0), w (0,0) - w (1,1)]
  let z : Fin 3 → ℂ := fun i => ∑ j, (O i j : ℂ) * d j
  have hz := complexify h d
  let c := w (0,0) + w (1,1)
  have e (p) : ∑ q, spinTest O p q * w q =
      2⁻¹ * ((1 : Mat (Fin 2)) p.2 p.1 * c + ∑ i, bloch (Pi.single i 1) p.2 p.1 * z i) := by
    obtain ⟨a,b⟩ := p
    simp only [spinTest,z,c,d,Fintype.sum_prod_type,Fin.sum_univ_two,Fin.sum_univ_three,bloch,Pi.single_apply]
    fin_cases a <;> fin_cases b <;> simp <;> ring_nf <;> simp only [Complex.I_sq] <;> ring
  have e00 : ∑ q, spinTest O (0,0) q * w q = 2⁻¹ * (c + z 2) := by
    rw [e]; simp [Fin.sum_univ_three,bloch,Pi.single_apply]
  have e11 : ∑ q, spinTest O (1,1) q * w q = 2⁻¹ * (c - z 2) := by
    rw [e]; simp [Fin.sum_univ_three,bloch,Pi.single_apply]; ring
  have e01 : ∑ q, spinTest O (0,1) q * w q = 2⁻¹ * (z 0 + Complex.I * z 1) := by
    rw [e]; simp [Fin.sum_univ_three,bloch,Pi.single_apply]
  have e10 : ∑ q, spinTest O (1,0) q * w q = 2⁻¹ * (z 0 - Complex.I * z 1) := by
    rw [e]; simp [Fin.sum_univ_three,bloch,Pi.single_apply]; ring
  change ∑ i, ‖z i‖^2 ≤ _ at hz
  simp only [Fin.sum_univ_three,d,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at hz
  simp only [mass,Fintype.sum_prod_type,Fin.sum_univ_two] at e00 e01 e10 e11 ⊢
  rw [e00,e01,e10,e11]
  simp only [Complex.sq_norm,Complex.normSq_apply] at hz ⊢
  simp [c] at hz ⊢
  nlinarith [hz]
end Spin

section TwoQubits
variable {K L I : Type} [Fintype K] [Fintype L] [Fintype I] [DecidableEq K] [DecidableEq L]

/-- The three Pauli matrices. -/
abbrev spin (i : Fin 3) : Mat (Fin 2) := bloch (Pi.single i 1)

theorem bloch_sum (u : Fin 3 → ℝ) : bloch u = ∑ i, (u i : ℂ) • spin i := by
  ext i j
  rw [Matrix.sum_apply]
  fin_cases i <;> fin_cases j <;> simp [bloch,Fin.sum_univ_three,Pi.single_apply] <;> ring

theorem trace_test (σ : Mat (Fin 2 × Fin 2)) (X Y : Mat (Fin 2)) : (σ * (X ⊗ₖ Y)).trace =
    ∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2, X p.2 p.1 * Y q.2 q.1 * σ (p.1,q.1) (p.2,q.2) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,kroneckerMap_apply,Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  ring

theorem pauli (σ : Mat (Fin 2 × Fin 2)) : (4:ℂ) • σ = σ.trace • 1 +
    ∑ i, (σ * (spin i ⊗ₖ 1)).trace • (spin i ⊗ₖ (1 : Mat (Fin 2))) +
    ∑ j, (σ * (1 ⊗ₖ spin j)).trace • ((1 : Mat (Fin 2)) ⊗ₖ spin j) +
    ∑ i, ∑ j, (σ * (spin i ⊗ₖ spin j)).trace • (spin i ⊗ₖ spin j) := by
  have t : σ.trace = σ (0,0) (0,0) + σ (0,1) (0,1) + (σ (1,0) (1,0) + σ (1,1) (1,1)) := by
    simp [Matrix.trace,Fintype.sum_prod_type,Fin.sum_univ_two]
  simp only [trace_test,t]
  ext ⟨a,b⟩ ⟨a',b'⟩
  simp only [Matrix.add_apply,Matrix.smul_apply,kroneckerMap_apply,smul_eq_mul,Fin.sum_univ_three,
    Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.one_apply,spin,bloch,Pi.single_apply]
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;> simp <;> ring_nf <;>
    simp only [Complex.I_sq] <;> ring

theorem trace_margA (σ : Matrix (K × L) (K × L) ℂ) (X : Matrix K K ℂ) :
    (σ * (X ⊗ₖ (1 : Matrix L L ℂ))).trace = (margA σ * X).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,kroneckerMap_apply,Fintype.sum_prod_type,margA,
    Matrix.of_apply,Matrix.one_apply,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true,sum_mul]
  exact sum_congr rfl fun _ _ => sum_comm

theorem trace_margB (σ : Matrix (K × L) (K × L) ℂ) (Y : Matrix L L ℂ) :
    (σ * ((1 : Matrix K K ℂ) ⊗ₖ Y)).trace = (margB σ * Y).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,kroneckerMap_apply,Fintype.sum_prod_type,margB,
    Matrix.of_apply,Matrix.one_apply,ite_mul,mul_ite,one_mul,zero_mul,mul_zero,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm' (t' := univ) (s' := fun _ => univ) (by simp)]
  refine Eq.trans (sum_congr rfl fun k _ => ?_) sum_comm
  rw [sum_comm]
  exact sum_congr rfl fun l' _ => by simp

theorem spin_trace (i : Fin 3) : (spin i).trace = 0 := by simp [spin,bloch,Matrix.trace_fin_two]

theorem sep_sum {ι : Type} (s : Finset ι) {f : ι → Matrix (K × L) (K × L) ℂ}
    (h : ∀ i, Locc.Separable (f i)) : Locc.Separable (∑ i ∈ s, f i) :=
  Finset.sum_induction f Locc.Separable (fun _ _ => Locc.Separable.add) Locc.Separable.zero fun i _ => h i

/-- A two-qubit operator with scalar marginals that satisfies the realignment criterion is separable. -/
theorem separable_normal {σ : Mat (Fin 2 × Fin 2)} (hσ : σ.PosSemidef) (hg : Good σ) {c : ℝ}
    (hA : margA σ = (c:ℂ) • 1) (hB : margB σ = (c:ℂ) • 1) : Locc.Separable σ := by
  let t : Matrix (Fin 3) (Fin 3) ℝ := fun i j => (σ * (spin i ⊗ₖ spin j)).trace.re
  have ht (i j) : (σ * (spin i ⊗ₖ spin j)).trace = (t i j : ℂ) := by
    refine (Complex.conj_eq_iff_re.mp ?_).symm
    rw [← Complex.star_def,← trace_conjTranspose,conjTranspose_mul,conjTranspose_kronecker,bloch_star,
      bloch_star,hσ.isHermitian.eq,Matrix.trace_mul_comm]
  have tr : σ.trace = ((2 * c : ℝ) : ℂ) := by
    have := trace_margA σ 1
    rw [one_kronecker_one,Matrix.mul_one,Matrix.mul_one,hA] at this
    rw [this]; simp [Matrix.trace_smul]; ring
  have form : (4:ℂ) • σ = ((2 * c : ℝ) : ℂ) • 1 + ∑ i, ∑ j, (t i j : ℂ) • (spin i ⊗ₖ spin j) := by
    have p := pauli σ
    simp only [trace_margA,trace_margB,hA,hB,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul,spin_trace,
      smul_zero,zero_smul,sum_const_zero,add_zero,ht,tr] at p
    exact p
  obtain ⟨O,Y,V,s,h0,hY,h1,h2,h3,h4⟩ := svd t
  have bound : ∑ r, s r ≤ 2 * c := by
    have h := hg (Fin 2) (Fin 2) 1 1 (spinTest O) (spin_contract h4)
    have e : compress σ (1 : Mat (Fin 2)) (1 : Mat (Fin 2)) = σ := by simp [compress]
    rw [e,tr,Complex.ofReal_re] at h
    have p : pairing (spinTest O) (align σ) = ((2⁻¹ * (2 * c + ∑ r, s r) : ℝ) : ℂ) := by
      rw [← h3]
      push_cast
      simp only [← ht]
      have t1 := trace_test σ 1 1
      rw [one_kronecker_one,Matrix.mul_one,tr] at t1
      push_cast at t1
      rw [t1]
      simp only [trace_test,pairing,spinTest,align,mul_add,add_mul,sum_add_distrib,mul_sum,sum_mul]
      congr 1
      · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      · simp only [Fintype.sum_prod_type,Fin.sum_univ_two,Fin.sum_univ_three]
        ring
    rw [p,Complex.norm_real] at h
    have := (le_abs_self _).trans h
    linarith
  have sum : (4:ℂ) • σ = ((2 * c - ∑ r, s r : ℝ) : ℂ) • 1 +
      ∑ r, ((s r : ℂ) • 1 + bloch (fun i => Y i r) ⊗ₖ bloch (fun i => V i r)) := by
    rw [form,sum_add_distrib,← sum_smul,← add_assoc,← add_smul]
    congr 1
    · congr 1; push_cast; ring
    · have e (r : Fin 3) : bloch (fun i => Y i r) ⊗ₖ bloch (fun i => V i r) =
          ∑ i, ∑ j, ((Y i r * V j r : ℝ) : ℂ) • (spin i ⊗ₖ spin j) := by
        rw [bloch_sum,bloch_sum (fun i => V i r)]
        ext x y
        simp only [kroneckerMap_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,sum_mul_sum]
        push_cast
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      simp only [e]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_smul,← Complex.ofReal_sum]
      congr 2
      rw [hY,Matrix.mul_apply]
      rfl
  have one : Locc.Separable (1 : Mat (Fin 2 × Fin 2)) := by
    rw [← one_kronecker_one]; exact Locc.separable_product PosSemidef.one PosSemidef.one
  have all := (one.smul (sub_nonneg.mpr bound)).add
    (sep_sum univ fun r => bloch_pair (h0 r) (h1 r) (h2 r))
  rw [← sum] at all
  have := all.smul (c := 1/4) (by norm_num)
  rw [smul_smul] at this
  convert this using 1
  norm_num

theorem trace_compress_left (σ : Matrix (K × L) (K × L) ℂ) (X : Matrix K K ℂ) :
    (compress σ X (1 : Matrix L L ℂ)).trace = (X * margA σ * Xᴴ).trace := by
  rw [compress,conjTranspose_kronecker,conjTranspose_one,Matrix.trace_mul_comm,← Matrix.mul_assoc,
    ← mul_kronecker_mul,Matrix.one_mul,Matrix.trace_mul_comm,trace_margA,← Matrix.mul_assoc,
    Matrix.trace_mul_comm,← Matrix.mul_assoc]

theorem trace_compress_right (σ : Matrix (K × L) (K × L) ℂ) (Y : Matrix L L ℂ) :
    (compress σ (1 : Matrix K K ℂ) Y).trace = (Y * margB σ * Yᴴ).trace := by
  rw [compress,conjTranspose_kronecker,conjTranspose_one,Matrix.trace_mul_comm,← Matrix.mul_assoc,
    ← mul_kronecker_mul,Matrix.one_mul,Matrix.trace_mul_comm,trace_margB,← Matrix.mul_assoc,
    Matrix.trace_mul_comm,← Matrix.mul_assoc]

theorem margA_psd {σ : Matrix (K × L) (K × L) ℂ} (h : σ.PosSemidef) : (margA σ).PosSemidef := by
  have : margA σ = ∑ l, σ.submatrix (fun k => (k,l)) (fun k => (k,l)) := by
    ext i j; simp [margA,Matrix.sum_apply]
  rw [this]
  exact posSemidef_sum _ fun l _ => h.submatrix _

theorem margB_psd {σ : Matrix (K × L) (K × L) ℂ} (h : σ.PosSemidef) : (margB σ).PosSemidef := by
  have : margB σ = ∑ k, σ.submatrix (fun l => (k,l)) (fun l => (k,l)) := by
    ext i j; simp [margB,Matrix.sum_apply]
  rw [this]
  exact posSemidef_sum _ fun l _ => h.submatrix _

theorem separable_two_pd {σ : Mat (Fin 2 × Fin 2)} (hσ : σ.PosDef) (hg : Good σ) : Locc.Separable σ := by
  obtain ⟨A,B,hA,hB,hm⟩ := min_filter hσ
  let τ := compress σ A B
  have pτ : τ.PosSemidef := hσ.posSemidef.mul_mul_conjTranspose_same _
  have comp (X Y : Mat (Fin 2)) : compress τ X Y = compress σ (X * A) (Y * B) := by
    simp only [τ,compress,mul_kronecker_mul,conjTranspose_mul,Matrix.mul_assoc]
  have tA : (margA τ).trace = τ.trace := by
    have := trace_compress_left τ 1
    simpa [compress] using this.symm
  have tB : (margB τ).trace = τ.trace := by
    have := trace_compress_right τ 1
    simpa [compress] using this.symm
  obtain ⟨a,-,ha⟩ := scalar_of_min (margA_psd pτ) fun X hX => by
    rw [← trace_compress_left,tA,comp,Matrix.one_mul]
    exact hm _ _ (by rw [det_mul,hX,hA,one_mul]) hB
  obtain ⟨b,-,hb⟩ := scalar_of_min (margB_psd pτ) fun X hX => by
    rw [← trace_compress_right,tB,comp,Matrix.one_mul]
    exact hm _ _ hA (by rw [det_mul,hX,hB,one_mul])
  have ab : (a:ℂ) = b := by
    have := tA.trans tB.symm
    rw [ha,hb] at this
    simpa [Matrix.trace_smul] using this
  rw [← ab] at hb
  have s := separable_compress (separable_normal pτ (hg.filter A B) ha hb) A⁻¹ B⁻¹
  rw [comp,Matrix.nonsing_inv_mul _ (by rw [hA]; exact isUnit_one),
    Matrix.nonsing_inv_mul _ (by rw [hB]; exact isUnit_one)] at s
  simpa [compress] using s

open scoped Matrix.Norms.Elementwise in
/-- Separability survives the removal of a vanishing amount of white noise. -/
theorem separable_of_noise {m n : ℕ} {σ : Mat (Fin m × Fin n)} (hσ : σ.PosSemidef)
    (h : ∀ ε : ℝ, 0 < ε → Locc.Separable (σ + (ε:ℂ) • 1)) : Locc.Separable σ := by
  by_cases h0 : σ = 0
  · rw [h0]; exact Locc.Separable.zero
  have tp : 0 < σ.trace.re := trace_positive hσ h0
  have hr : σ.trace = (σ.trace.re : ℂ) :=
    Complex.ext rfl (by simpa using (Complex.nonneg_iff.mp hσ.trace_nonneg).2.symm)
  set τ := σ.trace.re
  let N : ℝ := Fintype.card (Fin m × Fin n)
  let f (ε : ℝ) : Mat (Fin m × Fin n) := (((τ + ε * N)⁻¹ : ℝ) : ℂ) • (σ + (ε:ℂ) • 1)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have mem (ε : ℝ) (hε : 0 < ε) : f ε ∈ convexHull ℝ (atoms (Fin m) (Fin n)) := by
    have p : 0 < τ + ε * N := by positivity
    refine (separable_iff_hull ?_).mp ((h ε hε).smul (inv_pos.mpr p).le)
    rw [Matrix.trace_smul,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_one,hr]
    have e : (τ:ℂ) + (ε:ℂ) • ((Fintype.card (Fin m × Fin n) : ℕ) : ℂ) = ((τ + ε * N : ℝ) : ℂ) := by
      simp [N]
    rw [e,smul_eq_mul,← Complex.ofReal_mul,inv_mul_cancel₀ p.ne',Complex.ofReal_one]
  have cont : ContinuousAt f 0 := by
    have c1 : ContinuousAt (fun ε : ℝ => (((τ + ε * N)⁻¹ : ℝ) : ℂ)) 0 := by
      refine Complex.continuous_ofReal.continuousAt.comp (ContinuousAt.inv₀ (by fun_prop) ?_)
      simpa using tp.ne'
    have c2 : ContinuousAt (fun ε : ℝ => σ + (ε:ℂ) • (1 : Mat (Fin m × Fin n))) 0 := by fun_prop
    exact c1.smul c2
  have lim := (compact_products (Fin m) (Fin n)).isClosed.mem_of_tendsto
    (cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => mem ε hε)
  have f0 : f 0 = ((τ⁻¹ : ℝ) : ℂ) • σ := by simp [f]
  rw [f0] at lim
  have s := ((separable_iff_hull (by
    rw [Matrix.trace_smul,hr,smul_eq_mul,← Complex.ofReal_mul,inv_mul_cancel₀ tp.ne',Complex.ofReal_one])).mpr
      lim).smul tp.le
  rwa [smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ tp.ne',Complex.ofReal_one,one_smul] at s

/-- For two qubits, satisfying the realignment criterion after all local filters means separability. -/
theorem separable_two {σ : Mat (Fin 2 × Fin 2)} (hσ : σ.PosSemidef) (hg : Good σ) : Locc.Separable σ := by
  refine separable_of_noise hσ fun ε hε => separable_two_pd ?_ (hg.add_one hε.le)
  exact PosDef.posSemidef_add hσ (PosDef.one.smul (Complex.zero_lt_real.mpr hε))

theorem filter_fix_right {σ : Matrix (K × L) (K × L) ℂ} (hσ : σ.PosSemidef) {Q : Matrix L L ℂ}
    (h : Q * margB σ = margB σ) : ((1 : Matrix K K ℂ) ⊗ₖ Q) * σ = σ := by
  have := filter_fix (σ := σ.submatrix Prod.swap Prod.swap) (hσ.submatrix _) (P := Q) h
  ext x y
  have e := congrFun (congrFun this x.swap) y.swap
  rw [Matrix.submatrix_apply,Prod.swap_swap,Prod.swap_swap] at e
  rw [← e,Matrix.mul_apply,Matrix.mul_apply]
  refine Fintype.sum_equiv (Equiv.prodComm K L) _ _ fun z => ?_
  change (1 : Matrix K K ℂ) x.1 z.1 * Q x.2 z.2 * σ z y = Q x.2 z.2 * (1 : Matrix K K ℂ) x.1 z.1 * σ z y
  ring

/-- **Two-qubit supports.** An operator with marginals of rank at most two that filtered realignment
does not detect is separable. -/
theorem separable_of_marg_le_two {ρ : Matrix (K × L) (K × L) ℂ} (hρ : ρ.PosSemidef) (hg : ¬Gain ρ)
    (hA : (margA ρ).rank ≤ 2) (hB : (margB ρ).rank ≤ 2) : Locc.Separable ρ := by
  obtain ⟨V,hV⟩ := support_two (margA_psd hρ) hA
  obtain ⟨W,hW⟩ := support_two (margB_psd hρ) hB
  have e1 : ((V * Vᴴ) ⊗ₖ (W * Wᴴ)) * ρ = ρ := by
    have : (V * Vᴴ) ⊗ₖ (W * Wᴴ) = ((V * Vᴴ) ⊗ₖ (1 : Matrix L L ℂ)) * ((1 : Matrix K K ℂ) ⊗ₖ (W * Wᴴ)) := by
      rw [← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
    rw [this,Matrix.mul_assoc,filter_fix_right hρ hW,filter_fix hρ hV]
  have hP : ((V * Vᴴ) ⊗ₖ (W * Wᴴ))ᴴ = (V * Vᴴ) ⊗ₖ (W * Wᴴ) := by
    simp [conjTranspose_kronecker]
  have e2 : ρ * ((V * Vᴴ) ⊗ₖ (W * Wᴴ)) = ρ := by
    have := congrArg conjTranspose e1
    rwa [conjTranspose_mul,hP,hρ.isHermitian.eq] at this
  have e3 : compress (compress ρ Vᴴ Wᴴ) V W = ρ := by
    calc _ = ((V * Vᴴ) ⊗ₖ (W * Wᴴ)) * ρ * ((V * Vᴴ) ⊗ₖ (W * Wᴴ)) := by
          simp only [compress,mul_kronecker_mul,conjTranspose_kronecker,conjTranspose_conjTranspose,Matrix.mul_assoc]
      _ = ρ := by rw [e1,e2]
  rw [← e3]
  exact separable_compress (separable_two (hρ.mul_mul_conjTranspose_same _)
    ((good_of_not_gain hρ hg).filter Vᴴ Wᴴ)) V W

/-- **States of rank at most three.** -/
theorem separable_of_rank_le_three {ρ : Matrix (K × L) (K × L) ℂ} (hρ : ρ.PosSemidef) (hg : ¬Gain ρ)
    (hr : ρ.rank ≤ 3) : Locc.Separable ρ := by
  by_cases h : ρ.rank ≤ max (margA ρ).rank (margB ρ).rank
  · exact separable_of_rank_le hρ hg h
  · rw [le_max_iff] at h
    exact separable_of_marg_le_two hρ hg (by omega) (by omega)

/-- **N12 for small states**: rank at most three, at most a local rank, or two-qubit supports. -/
theorem conclusion_of_small {m n : ℕ} {ρ : Mat (Fin m × Fin n)} (hρ : density ρ) (he : ¬Locc.Separable ρ)
    (h : ρ.rank ≤ max 3 (max (margA ρ).rank (margB ρ).rank) ∨ (margA ρ).rank ≤ 2 ∧ (margB ρ).rank ≤ 2) :
    Gain ρ ∧ Conclusion ρ := by
  have g : Gain ρ := by
    by_contra g
    refine he ?_
    rcases h with h | h
    · rcases le_max_iff.mp h with h | h
      · exact separable_of_rank_le_three hρ.1 g h
      · exact separable_of_rank_le hρ.1 g h
    · exact separable_of_marg_le_two hρ.1 g h.1 h.2
  exact ⟨g,manyCopyNonlocality_of_gain hρ g⟩

/-- **N12 for two qubits.** -/
theorem two_qubits {ρ : Mat (Fin 2 × Fin 2)} (hρ : density ρ) (he : ¬Locc.Separable ρ) : Conclusion ρ :=
  (conclusion_of_small hρ he (.inr ⟨rank_le_width _,rank_le_width _⟩)).2
end TwoQubits

end
end Theory.BellSigns.RankBound
