import math.DistillationGain

/-!
# States whose rank is at most a local rank

`separable_of_rank_le`: a positive operator on a pair that filtered realignment does not detect, and
whose rank is at most the rank of one of its marginals, is separable. `conclusion_of_rank_le`: so
every entangled state of such a rank is detected, and it is many-copy Bell nonlocal.

The proof uses no theorem on low-rank states. Write the operator as `∑ r, |g r⟩⟨g r|` and let `L l`
be the matrix with entries `g r (k,l)`. The reduction criterion after all local filters (`Red`), with
the first marginal normalized to a projection, forces
`L j * (L k)ᴴ * L l = L l * (L k)ᴴ * L j` (`commute_core`). So the blocks `L j * (L k)ᴴ` commute, and
a positive block matrix with commuting blocks is separable (`separable_of_commute`).
-/

namespace Theory.BellSigns.RankBound
open Finset Matrix UnsolvedTargets
open scoped Kronecker ComplexOrder MatrixOrder
noncomputable section
set_option linter.unusedSectionVars false

section Reduction
variable {K J R I : Type} [Fintype K] [Fintype J] [Fintype R]

/-- The entry of a filtered vector `(A ⊗ B) G`. -/
def entry (G : K × J → R → ℂ) (A : Matrix I K ℂ) (B : Matrix I J ℂ) (i j : I) (r : R) : ℂ :=
  ∑ k, ∑ l, A i k * B j l * G (k,l) r

/-- The reduction criterion after local filters, for the operator `∑ r, |G r⟩⟨G r|`. -/
def Red (G : K × J → R → ℂ) : Prop :=
  ∀ (I : Type) [Fintype I] (A : Matrix I K ℂ) (B : Matrix I J ℂ),
    ∑ r, ‖∑ i, entry G A B i i r‖^2 ≤ ∑ r, ∑ i, ∑ j, ‖entry G A B i j r‖^2

/-- An operator that filtered realignment does not detect satisfies the reduction criterion. -/
theorem red_of_not_gain (G : K × J → R → ℂ)
    (h : ¬Gain (Matrix.of fun x y => ∑ r, G x r * star (G y r))) : Red G := by
  classical
  intro I _ A B
  by_contra hc
  push Not at hc
  apply h
  set ρ : Matrix (K × J) (K × J) ℂ := Matrix.of fun x y => ∑ r, G x r * star (G y r)
  let A' : Matrix I (Fin 1 → K) ℂ := Matrix.of fun i f => A i (f 0)
  let B' : Matrix I (Fin 1 → J) ℂ := Matrix.of fun i f => B i (f 0)
  have e (x y : I × I) : compress (pile 1 ρ) A' B' x y =
      ∑ r, entry G A B x.1 x.2 r * star (entry G A B y.1 y.2 r) := by
    have e1 : compress (pile 1 ρ) A' B' x y = compress ρ A B x y := by
      simp only [compress,Matrix.mul_apply,conjTranspose_apply,kroneckerMap_apply]
      let f : (Fin 1 → K) × (Fin 1 → J) ≃ K × J := (Equiv.funUnique _ _).prodCongr (Equiv.funUnique _ _)
      refine Fintype.sum_equiv f _ _ fun u => ?_
      congr 1
      refine Fintype.sum_equiv f _ _ fun v => ?_
      simp only [f,A',B',pile_apply,Matrix.of_apply,Fin.prod_univ_one]
      rfl
    have e2 (x : I × I) (r : R) : entry G A B x.1 x.2 r = ∑ u, (A ⊗ₖ B) x u * G u r := by
      simp only [entry,Fintype.sum_prod_type,kroneckerMap_apply]
    rw [e1]
    simp only [e2,compress,Matrix.mul_apply,conjTranspose_apply,ρ,Matrix.of_apply,star_sum,star_mul',
      mul_sum,sum_mul]
    rw [sum_comm' (t' := univ) (s' := fun _ => univ) (by simp)]
    simp only [sum_comm (s := (univ : Finset R))]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun r _ => by ring
  let T : I × I → I × I → ℂ := fun a b => if a = b then 1 else 0
  have sq (z : ℂ) : z * star z = ((‖z‖^2 : ℝ) : ℂ) := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have ht : (compress (pile 1 ρ) A' B').trace =
      ((∑ r, ∑ i, ∑ j, ‖entry G A B i j r‖^2 : ℝ) : ℂ) := by
    simp only [Matrix.trace,Matrix.diag_apply,e,sq,Fintype.sum_prod_type]
    push_cast
    rw [sum_comm]
    simp only [sum_comm (γ := R)]
    exact sum_comm
  have hp : pairing T (align (compress (pile 1 ρ) A' B')) =
      ((∑ r, ‖∑ i, entry G A B i i r‖^2 : ℝ) : ℂ) := by
    simp only [pairing,T,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,if_true,align,e]
    rw [sum_comm]
    push_cast
    refine sum_congr rfl fun r _ => ?_
    have := sq (∑ i, entry G A B i i r)
    push_cast at this
    rw [← this,star_sum,sum_mul_sum,Fintype.sum_prod_type]
  have h0 : 0 ≤ ∑ r, ∑ i, ∑ j, ‖entry G A B i j r‖^2 := by positivity
  refine ⟨1,one_pos,I,I,inferInstance,inferInstance,A',B',T,_,?_,h0.lt_of_ne ?_,ht,?_⟩
  · intro v
    simp [T,mass]
  · intro z
    have hz (r i j) : entry G A B i j r = 0 := by
      have a := (sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp z.symm r (mem_univ _)
      have b := (sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp a i (mem_univ _)
      have c := (sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp b j (mem_univ _)
      simpa using c
    simp [hz] at hc
  · rw [hp,Complex.norm_real]
    exact hc.trans_le (le_abs_self _)
end Reduction

section Commuting
variable {K J : Type} [Fintype K] [Fintype J] [DecidableEq K] [DecidableEq J]

/-- Commuting Hermitian matrices have an orthonormal basis of common eigenvectors. -/
theorem common_basis {ι : Type} {T : ι → Matrix K K ℂ} (hT : ∀ i, (T i).IsHermitian)
    (hc : ∀ i j, T i * T j = T j * T i) :
    ∃ (b : OrthonormalBasis (Fin (Fintype.card K)) ℂ (EuclideanSpace ℂ K))
      (c : Fin (Fintype.card K) → ι → ℂ), ∀ a i, T i *ᵥ (b a).ofLp = c a i • (b a).ofLp := by
  classical
  let F (i : ι) : EuclideanSpace ℂ K →ₗ[ℂ] EuclideanSpace ℂ K := Matrix.toEuclideanLin (T i)
  have hF (i) : (F i).IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr (hT i)
  have hC : Pairwise (Function.onFun Commute F) := fun i j _ => by
    change F i * F j = F j * F i
    ext x : 1
    simp only [F,Module.End.mul_apply,Matrix.toLpLin_apply,Matrix.mulVec_mulVec,hc]
  let V (γ : ι → ℂ) : Submodule ℂ (EuclideanSpace ℂ K) := ⨅ j, Module.End.eigenspace (F j) (γ j)
  have hi : DirectSum.IsInternal V :=
    LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute hF hC
  have ho := LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hF
  have hi' := DirectSum.isInternal_ne_bot_iff.mpr hi
  have : Finite {γ // V γ ≠ ⊥} := WellFoundedGT.finite_ne_bot_of_iSupIndep hi.submodule_iSupIndep
  have := Fintype.ofFinite {γ // V γ ≠ ⊥}
  have ho' : OrthogonalFamily ℂ (fun γ : {γ // V γ ≠ ⊥} => V γ) fun γ => (V γ).subtypeₗᵢ :=
    ho.comp Subtype.val_injective
  have hn : Module.finrank ℂ (EuclideanSpace ℂ K) = Fintype.card K := finrank_euclideanSpace
  refine ⟨hi'.subordinateOrthonormalBasis hn ho',
    fun a => (hi'.subordinateOrthonormalBasisIndex hn a ho').1,fun a i => ?_⟩
  have h := hi'.subordinateOrthonormalBasis_subordinate hn a ho'
  have h2 := Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp h i)
  simpa [F,Matrix.toLpLin_apply] using congrArg WithLp.ofLp h2

/-- A positive block matrix whose blocks commute is separable. -/
theorem separable_of_commute {ρ : Matrix (K × J) (K × J) ℂ} (hρ : ρ.PosSemidef)
    {X : J → J → Matrix K K ℂ} (hX : ∀ k k' j j', ρ (k,j) (k',j') = X j j' k k')
    (hc : ∀ j k p q, X j k * X p q = X p q * X j k) : Locc.Separable ρ := by
  have hs (j k) : (X j k)ᴴ = X k j := by
    ext a b
    rw [conjTranspose_apply,← hX,← hX,← conjTranspose_apply,hρ.isHermitian.eq]
  let T : (J × J) × Bool → Matrix K K ℂ := fun i =>
    if i.2 then Complex.I • (X i.1.1 i.1.2 - X i.1.2 i.1.1) else X i.1.1 i.1.2 + X i.1.2 i.1.1
  have hT (i) : (T i).IsHermitian := by
    obtain ⟨⟨j,k⟩,b⟩ := i
    cases b
    · simp [T,IsHermitian,conjTranspose_add,hs,add_comm]
    · simp only [T,IsHermitian,if_true,conjTranspose_smul,conjTranspose_sub,hs,Complex.star_def,
        Complex.conj_I,neg_smul,← smul_neg,neg_sub]
  have hC (i j) : T i * T j = T j * T i := by
    obtain ⟨⟨a,b⟩,s⟩ := i
    obtain ⟨⟨p,q⟩,t⟩ := j
    cases s <;> cases t <;>
      simp only [T,if_true,Bool.false_eq_true,if_false,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,
        Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,hc a b,hc b a,smul_smul,smul_add,smul_sub] <;> abel
  obtain ⟨b,c,hb⟩ := common_basis hT hC
  let v (a : Fin (Fintype.card K)) : K → ℂ := (b a).ofLp
  let x (a : Fin (Fintype.card K)) (j k : J) : ℂ := (c a ((j,k),false) - Complex.I * c a ((j,k),true)) / 2
  have hx (a j k) : X j k *ᵥ v a = x a j k • v a := by
    have e : X j k = (2⁻¹ : ℂ) • (T ((j,k),false) - Complex.I • T ((j,k),true)) := by
      simp only [T,if_true,Bool.false_eq_true,if_false,smul_smul,Complex.I_mul_I]
      module
    rw [e,Matrix.smul_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,hb,hb]
    simp only [x,v,smul_smul,← sub_smul]
    congr 1; ring
  have h1 : ∑ a, vecMulVec (v a) (star (v a)) = 1 := by
    ext i j
    have := congrArg (fun z : EuclideanSpace ℂ K => z i) (b.sum_repr (EuclideanSpace.single j 1))
    simp only [b.repr_apply_apply,EuclideanSpace.inner_single_right,WithLp.ofLp_sum,WithLp.ofLp_smul,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul,one_mul] at this
    rw [Matrix.sum_apply]
    simp only [vecMulVec_apply,Pi.star_apply]
    rw [Matrix.one_apply]
    convert this using 1
    · exact sum_congr rfl fun a _ => by rw [mul_comm]; rfl
    · simp
  have hn (a) : star (v a) ⬝ᵥ v a = 1 := by
    have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (b a)
    rw [b.orthonormal.1 a,EuclideanSpace.inner_eq_star_dotProduct] at h2
    rw [dotProduct_comm]
    exact h2.trans (by simp)
  refine ⟨_,inferInstance,fun a => vecMulVec (v a) (star (v a)),fun a => Matrix.of (x a),
    fun a => posSemidef_vecMulVec_self_star _,fun a => ?_,?_⟩
  · let W : Matrix (K × J) J ℂ := Matrix.of fun y j => if y.2 = j then v a y.1 else 0
    have e : Matrix.of (x a) = Wᴴ * ρ * W := by
      ext j k
      have h2 : x a j k = star (v a) ⬝ᵥ (X j k *ᵥ v a) := by
        rw [hx,dotProduct_smul,hn,smul_eq_mul,mul_one]
      rw [Matrix.of_apply,h2]
      simp only [W,Matrix.mul_apply,conjTranspose_apply,Matrix.of_apply,Fintype.sum_prod_type,hX,
        mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true,apply_ite star,star_zero,ite_mul,zero_mul,
        dotProduct,Matrix.mulVec,mul_sum,sum_mul,Pi.star_apply]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    change (Matrix.of (x a)).PosSemidef
    rw [e]
    exact hρ.conjTranspose_mul_mul_same W
  · ext ⟨k,j⟩ ⟨k',j'⟩
    rw [hX,Matrix.sum_apply]
    have e : X j j' = ∑ a, x a j j' • vecMulVec (v a) (star (v a)) := by
      rw [← Matrix.mul_one (X j j'),← h1,Matrix.mul_sum]
      exact sum_congr rfl fun a _ => by rw [Matrix.mul_vecMulVec,hx,smul_vecMulVec]
    rw [e,Matrix.sum_apply]
    simp only [Matrix.smul_apply,smul_eq_mul,kroneckerMap_apply,Matrix.of_apply]
    exact sum_congr rfl fun _ _ => mul_comm _ _
end Commuting

section Core
variable {K J R : Type} [Fintype K] [Fintype J] [Fintype R] [DecidableEq K] [DecidableEq J] [DecidableEq R]

/-- The algebraic core. `hred` is the reduction criterion after the filters `B` of the second party. -/
theorem commute_core {L : J → Matrix K R ℂ} {P : Matrix K K ℂ} (hP : ∑ l, L l * (L l)ᴴ = P)
    (hL : ∀ l, P * L l = L l) (hc : (Fintype.card R : ℝ) ≤ P.trace.re)
    (hred : ∀ B : Matrix J J ℂ, (∑ i, (L i)ᴴ * (∑ j, (∑ l, B j l • L l) * (∑ l, B j l • L l)ᴴ) * L i -
      (∑ i, ∑ l, B i l • ((L i)ᴴ * L l)) * (∑ i, ∑ l, B i l • ((L i)ᴴ * L l))ᴴ).PosSemidef)
    (j k p q : J) : (L j * (L k)ᴴ) * (L p * (L q)ᴴ) = (L p * (L q)ᴴ) * (L j * (L k)ᴴ) := by
  set Γ : Matrix R R ℂ := ∑ l, (L l)ᴴ * L l with hΓ
  have hΓs : Γᴴ = Γ := by simp [Γ,conjTranspose_sum]
  have hN1 : ∑ i, (L i)ᴴ * P * L i = Γ := sum_congr rfl fun i _ => by rw [Matrix.mul_assoc,hL]
  have htr : Γ.trace = P.trace := by
    rw [hΓ,← hP,Matrix.trace_sum,Matrix.trace_sum]
    exact sum_congr rfl fun l _ => Matrix.trace_mul_comm _ _
  -- the vectors are orthonormal
  have g1 : Γ = 1 := by
    have h := hred 1
    simp only [Matrix.one_apply,ite_smul,one_smul,zero_smul,sum_ite_eq,mem_univ,if_true,hP,hN1] at h
    rw [← hΓ,hΓs] at h
    have t := (Complex.nonneg_iff.mp h.trace_nonneg).1
    have e : ((1 - Γ) * (1 - Γ)ᴴ).trace.re = (Fintype.card R : ℝ) - Γ.trace.re - (Γ - Γ * Γ).trace.re := by
      rw [conjTranspose_sub,conjTranspose_one,hΓs,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul]
      simp only [Matrix.trace_sub,Matrix.trace_one,Complex.sub_re,Complex.natCast_re]
    have z : (1 - Γ) * (1 - Γ)ᴴ = 0 := by
      have p := posSemidef_self_mul_conjTranspose (1 - Γ)
      refine p.trace_eq_zero_iff.mp (Complex.ext ?_ ?_)
      · refine le_antisymm ?_ (Complex.nonneg_iff.mp p.trace_nonneg).1
        rw [e,htr]
        simp only [Complex.zero_re]
        linarith
      · exact (Complex.nonneg_iff.mp p.trace_nonneg).2.symm
    exact (sub_eq_zero.mp (Matrix.self_mul_conjTranspose_eq_zero.mp z)).symm
  -- first order in the filter `1 + c |k⟩⟨j|`
  have dual (j k : J) : ∑ i, (L i)ᴴ * (L j * (L k)ᴴ) * L i = (L k)ᴴ * L j := by
    set E := ∑ i, (L i)ᴴ * (L j * (L k)ᴴ) * L i - (L k)ᴴ * L j with hE
    set F := ∑ i, (L i)ᴴ * (L j * (L j)ᴴ) * L i - ((L k)ᴴ * L j) * ((L k)ᴴ * L j)ᴴ
    have key (c : ℂ) : (c • E + star c • Eᴴ + (c * star c) • F).PosSemidef := by
      have h := hred (1 + Matrix.single k j c)
      have m (i : J) : ∑ l, (1 + Matrix.single k j c) i l • L l = L i + if k = i then c • L j else 0 := by
        simp only [Matrix.add_apply,add_smul,sum_add_distrib,Matrix.one_apply,ite_smul,one_smul,zero_smul,
          sum_ite_eq,mem_univ,if_true,Matrix.single_apply,ite_and]
        congr 1
        split_ifs <;> simp
      have s : ∑ i, (∑ l, (1 + Matrix.single k j c) i l • L l) *
          (∑ l, (1 + Matrix.single k j c) i l • L l)ᴴ =
          P + (c • (L j * (L k)ᴴ) + star c • (L k * (L j)ᴴ) + (c * star c) • (L j * (L j)ᴴ)) := by
        have m2 (i : J) : (∑ l, (1 + Matrix.single k j c) i l • L l) *
            (∑ l, (1 + Matrix.single k j c) i l • L l)ᴴ = L i * (L i)ᴴ + if k = i then
              c • (L j * (L i)ᴴ) + star c • (L i * (L j)ᴴ) + (c * star c) • (L j * (L j)ᴴ) else 0 := by
          rw [m]
          split_ifs
          · simp only [conjTranspose_add,conjTranspose_smul,Matrix.mul_add,Matrix.add_mul,
              Matrix.smul_mul,Matrix.mul_smul]
            module
          · simp
        simp only [m2,sum_add_distrib,hP,sum_ite_eq,mem_univ,if_true]
      have z : ∑ i, ∑ l, (1 + Matrix.single k j c) i l • ((L i)ᴴ * L l) = 1 + c • ((L k)ᴴ * L j) := by
        have : ∀ i, ∑ l, (1 + Matrix.single k j c) i l • ((L i)ᴴ * L l) =
            (L i)ᴴ * L i + if k = i then c • ((L i)ᴴ * L j) else 0 := fun i => by
          simp only [← Matrix.mul_smul,← Matrix.mul_sum,m,Matrix.mul_add]
          split_ifs <;> simp
        simp only [this,sum_add_distrib,sum_ite_eq,mem_univ,if_true]
        rw [← hΓ,g1]
      rw [s,z] at h
      convert h using 1
      have hs : Eᴴ = ∑ i, (L i)ᴴ * (L k * (L j)ᴴ) * L i - (L j)ᴴ * L k := by
        simp only [hE,conjTranspose_sub,conjTranspose_sum,conjTranspose_mul,conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      rw [hs]
      simp only [E,F,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,sum_add_distrib,hN1,g1,
        ← smul_sum,conjTranspose_add,conjTranspose_smul,conjTranspose_one,Matrix.mul_one,Matrix.one_mul,
        conjTranspose_mul,conjTranspose_conjTranspose]
      module
    have zero (x : R → ℂ) : star x ⬝ᵥ (E *ᵥ x) = 0 := by
      set e := star x ⬝ᵥ (E *ᵥ x) with he
      set f := (star x ⬝ᵥ (F *ᵥ x)).re
      have q (c : ℂ) : 0 ≤ 2 * (c * e).re + ‖c‖^2 * f := by
        have h := (key c).re_dotProduct_nonneg x
        have a : star x ⬝ᵥ (Eᴴ *ᵥ x) = star e := by
          rw [he,star_dotProduct,star_mulVec,conjTranspose_conjTranspose,← dotProduct_mulVec]
        rw [Matrix.add_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,
          dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_smul,a] at h
        have b : star c * star e = star (c * e) := (star_mul' _ _).symm
        have d : c * star c = ((‖c‖^2 : ℝ) : ℂ) := by
          rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
        rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,← he,b,d] at h
        simp only [map_add,RCLike.re_to_complex,Complex.star_def,Complex.conj_re,
          Complex.re_ofReal_mul] at h
        have g : ‖c‖^2 * (star x ⬝ᵥ F *ᵥ x).re = ‖c‖^2 * f := rfl
        linarith
      by_contra hne
      have hp : 0 < ‖e‖^2 := by positivity
      have hf : 0 < |f| + 1 := by positivity
      have h := q (-(((|f| + 1)⁻¹ : ℝ) : ℂ) * star e)
      have a : (-(((|f| + 1)⁻¹ : ℝ) : ℂ) * star e * e).re = -((|f| + 1)⁻¹ * ‖e‖^2) := by
        rw [mul_assoc,mul_comm (star e),Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
          neg_mul,Complex.neg_re,← Complex.ofReal_mul,Complex.ofReal_re]
      have b : ‖-(((|f| + 1)⁻¹ : ℝ) : ℂ) * star e‖^2 = (|f| + 1)⁻¹^2 * ‖e‖^2 := by
        rw [norm_mul,norm_neg,Complex.norm_real,norm_star,mul_pow,Real.norm_eq_abs,sq_abs]
      rw [a,b] at h
      have t : 0 < (|f| + 1)⁻¹ := inv_pos.mpr hf
      have u : (|f| + 1)⁻¹ * f ≤ 1 := by
        rw [inv_mul_le_iff₀ hf]
        linarith [le_abs_self f]
      nlinarith [mul_pos t hp,mul_le_mul_of_nonneg_left u (mul_pos t hp).le]
    have E0 : E = 0 := by
      have : Matrix.toEuclideanLin E = 0 := by
        rw [← inner_map_self_eq_zero]
        intro x
        have := zero x.ofLp
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        have h2 := congrArg star this
        rw [star_zero,star_dotProduct,star_star] at h2
        simpa [Matrix.toLpLin_apply,dotProduct_comm] using h2
      simpa using this
    exact sub_eq_zero.mp E0
  -- the exchange identity
  have swap (j k l : J) : L j * (L k)ᴴ * L l = L l * (L k)ᴴ * L j := by
    let D (x : J × J × J) := L x.1 * (L x.2.1)ᴴ * L x.2.2 - L x.2.2 * (L x.2.1)ᴴ * L x.1
    have t1 : ∑ j, ∑ k, ∑ l, ((L l)ᴴ * L k * (L j)ᴴ * (L j * (L k)ᴴ * L l)).trace = P.trace := by
      rw [sum_comm]
      have a (k) : ∑ j, ∑ l, ((L l)ᴴ * L k * (L j)ᴴ * (L j * (L k)ᴴ * L l)).trace =
          ∑ l, ((L l)ᴴ * (L k * (L k)ᴴ) * L l).trace := by
        rw [sum_comm]
        refine sum_congr rfl fun l _ => ?_
        rw [← Matrix.trace_sum]
        congr 1
        have : ∀ j, (L l)ᴴ * L k * (L j)ᴴ * (L j * (L k)ᴴ * L l) =
            (L l)ᴴ * L k * ((L j)ᴴ * L j) * ((L k)ᴴ * L l) := fun j => by simp only [Matrix.mul_assoc]
        simp only [this,← Matrix.sum_mul,← Matrix.mul_sum]
        rw [← hΓ,g1]
        simp only [Matrix.mul_one,Matrix.mul_assoc]
      simp only [a]
      rw [sum_comm]
      simp only [← Matrix.trace_sum,← Matrix.sum_mul,← Matrix.mul_sum,hP]
      rw [hN1,htr]
    have t2 : ∑ j, ∑ k, ∑ l, ((L l)ᴴ * L k * (L j)ᴴ * (L l * (L k)ᴴ * L j)).trace = P.trace := by
      have a (j k) : ∑ l, ((L l)ᴴ * L k * (L j)ᴴ * (L l * (L k)ᴴ * L j)).trace =
          ((L j)ᴴ * (L k * (L k)ᴴ) * L j).trace := by
        rw [← Matrix.trace_sum]
        have : ∀ l, (L l)ᴴ * L k * (L j)ᴴ * (L l * (L k)ᴴ * L j) =
            (L l)ᴴ * (L k * (L j)ᴴ) * L l * ((L k)ᴴ * L j) := fun l => by simp only [Matrix.mul_assoc]
        simp only [this,← Matrix.sum_mul,dual k j]
        simp only [Matrix.mul_assoc]
      simp only [a,← Matrix.trace_sum,← Matrix.sum_mul,← Matrix.mul_sum,hP]
      rw [hN1,htr]
    have total : ∑ x, (D x * (D x)ᴴ).trace = 0 := by
      have a (x : J × J × J) : (D x * (D x)ᴴ).trace =
          ((L x.2.2)ᴴ * L x.2.1 * (L x.1)ᴴ * (L x.1 * (L x.2.1)ᴴ * L x.2.2)).trace -
          ((L x.2.2)ᴴ * L x.2.1 * (L x.1)ᴴ * (L x.2.2 * (L x.2.1)ᴴ * L x.1)).trace -
          (((L x.1)ᴴ * L x.2.1 * (L x.2.2)ᴴ * (L x.1 * (L x.2.1)ᴴ * L x.2.2)).trace -
          ((L x.1)ᴴ * L x.2.1 * (L x.2.2)ᴴ * (L x.2.2 * (L x.2.1)ᴴ * L x.1)).trace) := by
        rw [Matrix.trace_mul_comm]
        simp only [D,conjTranspose_sub,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_sub,
          Matrix.sub_mul,Matrix.trace_sub,Matrix.mul_assoc]
        ring
      have r (f : J → J → J → ℂ) : ∑ j, ∑ k, ∑ l, f l k j = ∑ j, ∑ k, ∑ l, f j k l := by
        rw [sum_comm]
        conv_rhs => rw [sum_comm]
        exact sum_congr rfl fun k _ => sum_comm
      simp only [a,Fintype.sum_prod_type,sum_sub_distrib]
      rw [t1,t2,r (fun j k l => ((L l)ᴴ * L k * (L j)ᴴ * (L l * (L k)ᴴ * L j)).trace),t2,
        r (fun j k l => ((L l)ᴴ * L k * (L j)ᴴ * (L j * (L k)ᴴ * L l)).trace),t1]
      ring
    have each := (sum_eq_zero_iff_of_nonneg fun x _ =>
      (posSemidef_self_mul_conjTranspose (D x)).trace_nonneg).mp total (j,k,l) (mem_univ _)
    have := Matrix.self_mul_conjTranspose_eq_zero.mp
      ((posSemidef_self_mul_conjTranspose (D (j,k,l))).trace_eq_zero_iff.mp each)
    exact sub_eq_zero.mp this
  have swap' (j k l : J) : (L j)ᴴ * L k * (L l)ᴴ = (L l)ᴴ * L k * (L j)ᴴ := by
    have := congrArg conjTranspose (swap l k j)
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc] using this
  calc (L j * (L k)ᴴ) * (L p * (L q)ᴴ) = (L j * (L k)ᴴ * L p) * (L q)ᴴ := by simp only [Matrix.mul_assoc]
    _ = L p * ((L k)ᴴ * L j * (L q)ᴴ) := by rw [swap]; simp only [Matrix.mul_assoc]
    _ = L p * (L q)ᴴ * (L j * (L k)ᴴ) := by rw [swap']; simp only [Matrix.mul_assoc]
end Core

section LowRank
variable {K J R : Type} [Fintype K] [Fintype J] [Fintype R] [DecidableEq K] [DecidableEq J] [DecidableEq R]

/-- The reduction criterion for `L`, tested on the vectors `L x`. -/
theorem red_psd {L : J → Matrix K R ℂ} (h : Red fun x r => L x.2 x.1 r) (B : Matrix J J ℂ) :
    (∑ i, (L i)ᴴ * (∑ j, (∑ l, B j l • L l) * (∑ l, B j l • L l)ᴴ) * L i -
      (∑ i, ∑ l, B i l • ((L i)ᴴ * L l)) * (∑ i, ∑ l, B i l • ((L i)ᴴ * L l))ᴴ).PosSemidef := by
  set M : J → Matrix K R ℂ := fun j => ∑ l, B j l • L l with hM
  set Z := ∑ i, ∑ l, B i l • ((L i)ᴴ * L l) with hZ
  have eZ : Z = ∑ i, (L i)ᴴ * M i := by
    simp only [Z,M,Matrix.mul_sum,Matrix.mul_smul]
  have nn (x : R → ℂ) (N : Matrix R R ℂ) :
      star x ⬝ᵥ ((N * Nᴴ) *ᵥ x) = ((∑ r, ‖(star x ᵥ* N) r‖^2 : ℝ) : ℂ) := by
    rw [← Matrix.mulVec_mulVec,dotProduct_mulVec]
    have : Nᴴ *ᵥ x = star (star x ᵥ* N) := by rw [star_vecMul,star_star]
    rw [this,dotProduct]
    push_cast
    refine sum_congr rfl fun r _ => ?_
    rw [Pi.star_apply,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    push_cast; rfl
  have eS : ∑ i, (L i)ᴴ * (∑ j, M j * (M j)ᴴ) * L i = ∑ i, ∑ j, ((L i)ᴴ * M j) * ((L i)ᴴ * M j)ᴴ := by
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_sum,Matrix.sum_mul]
    refine sum_congr rfl fun j _ => ?_
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  change (∑ i, (L i)ᴴ * (∑ j, M j * (M j)ᴴ) * L i - Z * Zᴴ).PosSemidef
  rw [eS]
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · refine IsHermitian.sub ?_ (isHermitian_mul_conjTranspose_self Z)
    rw [IsHermitian,conjTranspose_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [conjTranspose_sum]
    exact sum_congr rfl fun j _ => isHermitian_mul_conjTranspose_self _
  · let A : Matrix J K ℂ := Matrix.of fun i k => (star x ᵥ* (L i)ᴴ) k
    have en (i j : J) (r : R) : entry (fun x r => L x.2 x.1 r) A B i j r =
        (star x ᵥ* ((L i)ᴴ * M j)) r := by
      rw [← Matrix.vecMul_vecMul]
      simp only [entry,vecMul,dotProduct,M,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_sum,A,Matrix.of_apply]
      exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
    have h1 := h J A B
    simp only [en] at h1
    have e2 (r : R) : ∑ i, (star x ᵥ* ((L i)ᴴ * M i)) r = (star x ᵥ* Z) r := by
      rw [eZ,Matrix.vecMul_sum,Finset.sum_apply]
    simp only [e2] at h1
    rw [Matrix.sub_mulVec,dotProduct_sub,nn,Matrix.sum_mulVec,dotProduct_sum]
    simp only [Matrix.sum_mulVec,dotProduct_sum,nn]
    rw [← Complex.ofReal_zero]
    simp only [← Complex.ofReal_sum,← Complex.ofReal_sub]
    refine Complex.real_le_real.mpr (sub_nonneg.mpr (h1.trans (le_of_eq ?_)))
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm

/-- A filter on the first party preserves the criterion. -/
theorem Red.filter {L : J → Matrix K R ℂ} (h : Red fun x r => L x.2 x.1 r) (C : Matrix K K ℂ) :
    Red fun x r => (C * L x.2) x.1 r := by
  intro I _ A B
  have e (i j : I) (r : R) : entry (fun x r => (C * L x.2) x.1 r) A B i j r =
      entry (fun x r => L x.2 x.1 r) (A * C) B i j r := by
    simp only [entry,Matrix.mul_apply,mul_sum,sum_mul]
    rw [sum_comm]
    simp only [sum_comm (s := (univ : Finset K)) (t := (univ : Finset J))]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [e]
  exact h I (A * C) B

/-- A positive matrix has a normalizing filter `A`, an inverse `C` on its support `P`. -/
theorem normalizer {M : Matrix K K ℂ} (hM : M.PosSemidef) :
    ∃ A C P : Matrix K K ℂ, A * M * Aᴴ = P ∧ P * A = A ∧ C * A = P ∧ (1 - P) * M = 0 ∧
      P.trace = M.rank := by
  let U : Matrix K K ℂ := hM.isHermitian.eigenvectorUnitary.1
  let e := hM.isHermitian.eigenvalues
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary
  have hU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hM.isHermitian.eigenvectorUnitary
  have hs : M = U * diagonal (fun i => (e i : ℂ)) * Uᴴ := by
    have := hM.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have h0 (i) : 0 ≤ e i := hM.eigenvalues_nonneg i
  have mm (f g : K → ℂ) : U * diagonal f * Uᴴ * (U * diagonal g * Uᴴ) = U * diagonal (fun i => f i * g i) * Uᴴ := by
    calc _ = U * diagonal f * (Uᴴ * U) * diagonal g * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU,Matrix.mul_one,Matrix.mul_assoc U,diagonal_mul_diagonal]
  refine ⟨U * diagonal (fun i => ((√(e i))⁻¹ : ℂ)) * Uᴴ,U * diagonal (fun i => (√(e i) : ℂ)) * Uᴴ,
    U * diagonal (fun i => if e i = 0 then 0 else 1) * Uᴴ,?_,?_,?_,?_,?_⟩
  · have : (U * diagonal (fun i => ((√(e i))⁻¹ : ℂ)) * Uᴴ)ᴴ = U * diagonal (fun i => ((√(e i))⁻¹ : ℂ)) * Uᴴ := by
      simp only [conjTranspose_mul,conjTranspose_conjTranspose,diagonal_conjTranspose,Matrix.mul_assoc]
      congr 3
      ext i; simp
    rw [this,hs,mm,mm]
    congr 3
    ext i
    split_ifs with h
    · simp [h]
    · have p : (√(e i) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr ((h0 i).lt_of_ne (Ne.symm h))).ne'
      have q : (e i : ℂ) = √(e i) * √(e i) := by exact_mod_cast (Real.mul_self_sqrt (h0 i)).symm
      rw [q]
      field_simp
  · rw [mm]
    congr 3
    ext i
    split_ifs with h <;> simp [h]
  · rw [mm]
    congr 3
    ext i
    split_ifs with h
    · simp [h]
    · have p : (√(e i) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr ((h0 i).lt_of_ne (Ne.symm h))).ne'
      exact mul_inv_cancel₀ p
  · rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero]
    conv_lhs => rw [hs]
    conv_rhs => rw [hs,mm]
    congr 3
    ext i
    split_ifs with h <;> simp [h]
  · rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,hU,Matrix.one_mul,trace_diagonal,
      hM.isHermitian.rank_eq_card_non_zero_eigs,Fintype.card_subtype]
    rw [Finset.card_filter]
    push_cast
    exact sum_congr rfl fun i _ => by by_cases h : e i = 0 <;> simp [h,e]

theorem separable_congr {ρ : Matrix (K × J) (K × J) ℂ} (h : Locc.Separable ρ) (C : Matrix K K ℂ) :
    Locc.Separable ((C ⊗ₖ (1 : Matrix J J ℂ)) * ρ * (C ⊗ₖ (1 : Matrix J J ℂ))ᴴ) := by
  obtain ⟨κ,_,α,β,hα,hβ,rfl⟩ := h
  refine ⟨κ,inferInstance,fun k => C * α k * Cᴴ,β,fun k => (hα k).mul_mul_conjTranspose_same C,hβ,?_⟩
  rw [Matrix.mul_sum,Matrix.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [conjTranspose_kronecker,conjTranspose_one,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one]

/-- The operator `∑ r, |L r⟩⟨L r|`. -/
def glue (L : J → Matrix K R ℂ) : Matrix (K × J) (K × J) ℂ :=
  Matrix.of fun x y => ∑ r, L x.2 x.1 r * star (L y.2 y.1 r)

/-- **The low-rank theorem**, for an operator with at most as many terms as the rank of its marginal. -/
theorem separable_of_red {L : J → Matrix K R ℂ} (h : Red fun x r => L x.2 x.1 r)
    (hr : Fintype.card R ≤ (∑ l, L l * (L l)ᴴ).rank) : Locc.Separable (glue L) := by
  set M := ∑ l, L l * (L l)ᴴ with hM
  have pM : M.PosSemidef := posSemidef_sum _ fun l _ => posSemidef_self_mul_conjTranspose _
  obtain ⟨A,C,P,h1,h2,h3,h4,h5⟩ := normalizer pM
  have hL (l : J) : P * L l = L l := by
    have z : ∑ l, ((1 - P) * L l) * ((1 - P) * L l)ᴴ = 0 := by
      have : ∀ l, ((1 - P) * L l) * ((1 - P) * L l)ᴴ = (1 - P) * (L l * (L l)ᴴ) * (1 - P)ᴴ := fun l => by
        simp only [conjTranspose_mul,Matrix.mul_assoc]
      simp only [this,← Matrix.sum_mul,← Matrix.mul_sum]
      rw [← hM,h4,Matrix.zero_mul]
    have := (sum_eq_zero_iff_of_nonneg fun l _ =>
      (posSemidef_self_mul_conjTranspose ((1 - P) * L l)).nonneg).mp z l (mem_univ _)
    have := Matrix.self_mul_conjTranspose_eq_zero.mp this
    rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at this
    exact this.symm
  let L' : J → Matrix K R ℂ := fun l => A * L l
  have hP : ∑ l, L' l * (L' l)ᴴ = P := by
    rw [← h1,hM,Matrix.mul_sum,Matrix.sum_mul]
    exact sum_congr rfl fun l _ => by simp only [L',conjTranspose_mul,Matrix.mul_assoc]
  have hc := commute_core hP (fun l => by simp only [L']; rw [← Matrix.mul_assoc,h2])
    (by rw [h5,Complex.natCast_re]; exact_mod_cast hr) (red_psd (h.filter A))
  have gl (L : J → Matrix K R ℂ) : glue L = (Matrix.of fun (x : K × J) r => L x.2 x.1 r) *
      (Matrix.of fun (x : K × J) r => L x.2 x.1 r)ᴴ := by
    ext x y; simp [glue,Matrix.mul_apply]
  have hs : Locc.Separable (glue L') := by
    refine separable_of_commute (X := fun j k => L' j * (L' k)ᴴ) ?_ (fun k k' j j' => ?_) hc
    · rw [gl]; exact posSemidef_self_mul_conjTranspose _
    · simp [glue,Matrix.mul_apply]
  convert separable_congr hs C
  rw [gl,gl]
  have : (Matrix.of fun (x : K × J) r => L x.2 x.1 r) =
      (C ⊗ₖ (1 : Matrix J J ℂ)) * (Matrix.of fun (x : K × J) r => L' x.2 x.1 r) := by
    ext ⟨k,l⟩ r
    have e : L l = C * L' l := by simp only [L']; rw [← Matrix.mul_assoc,h3,hL]
    rw [Matrix.of_apply]
    conv_lhs => rw [e]
    simp [Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,Matrix.one_apply]
  rw [this,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- The marginals of an operator on a pair. -/
def margA (ρ : Matrix (K × J) (K × J) ℂ) : Matrix K K ℂ := Matrix.of fun k k' => ∑ l, ρ (k,l) (k',l)
def margB (ρ : Matrix (K × J) (K × J) ℂ) : Matrix J J ℂ := Matrix.of fun l l' => ∑ k, ρ (k,l) (k,l')

/-- A positive matrix is a sum of as many rank-one terms as its rank. -/
theorem factor {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    ∃ (R : Type) (_ : Fintype R) (_ : DecidableEq R) (G : ι → R → ℂ), Fintype.card R = ρ.rank ∧
      ρ = Matrix.of fun x y => ∑ r, G x r * star (G y r) := by
  let U : Matrix ι ι ℂ := hρ.isHermitian.eigenvectorUnitary.1
  let e := hρ.isHermitian.eigenvalues
  refine ⟨{i // e i ≠ 0},inferInstance,inferInstance,fun x r => (√(e r) : ℂ) * U x r,
    hρ.isHermitian.rank_eq_card_non_zero_eigs.symm,?_⟩
  have hs : ρ = U * diagonal (fun i => (e i : ℂ)) * Uᴴ := by
    have := hρ.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  ext x y
  conv_lhs => rw [hs]
  rw [Matrix.of_apply,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,conjTranspose_apply]
  have f (i : ι) : U x i * (e i : ℂ) * star (U y i) = (√(e i) : ℂ) * U x i * star ((√(e i) : ℂ) * U y i) := by
    have q : (e i : ℂ) = √(e i) * √(e i) := by exact_mod_cast (Real.mul_self_sqrt (hρ.eigenvalues_nonneg i)).symm
    have s : star (√(e i) : ℂ) = √(e i) := Complex.conj_ofReal _
    rw [star_mul',s]
    conv_lhs => rw [q]
    ring
  simp only [f]
  rw [← Finset.sum_filter_of_ne (p := fun i => e i ≠ 0)]
  · exact Finset.sum_subtype _ (by simp) _
  · intro i _ h z
    exact h (by simp [z])

/-- **States of low rank.** A positive operator that filtered realignment does not detect is separable
if its rank is at most the rank of one of its marginals. -/
theorem separable_of_rank_le {ρ : Matrix (K × J) (K × J) ℂ} (hρ : ρ.PosSemidef) (hg : ¬Gain ρ)
    (hr : ρ.rank ≤ max (margA ρ).rank (margB ρ).rank) : Locc.Separable ρ := by
  obtain ⟨R,_,_,G,hR,rfl⟩ := factor hρ
  have red := red_of_not_gain G hg
  rw [← hR,le_max_iff] at hr
  rcases hr with hr | hr
  · refine separable_of_red (L := fun l => Matrix.of fun k r => G (k,l) r) red (hr.trans (le_of_eq ?_))
    congr 1
    ext k k'
    simp [margA,Matrix.sum_apply,Matrix.mul_apply]
  · have red' : Red fun (x : J × K) r => G (x.2,x.1) r := by
      intro I _ A B
      have e (i j : I) (r : R) : entry (fun (x : J × K) r => G (x.2,x.1) r) A B i j r = entry G B A j i r := by
        simp only [entry]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      simp only [e]
      refine (red I B A).trans (le_of_eq (sum_congr rfl fun r _ => sum_comm))
    have h := separable_of_red (L := fun k => Matrix.of fun l r => G (k,l) r) red' (hr.trans (le_of_eq ?_))
    · obtain ⟨κ,_,α,β,hα,hβ,e⟩ := h
      refine ⟨κ,inferInstance,β,α,hβ,hα,?_⟩
      ext x y
      have := congrFun (congrFun e x.swap) y.swap
      rw [Matrix.sum_apply] at this ⊢
      rw [Matrix.of_apply]
      refine Eq.trans ?_ (this.trans (sum_congr rfl fun k _ => ?_))
      · simp [glue]
      · simp [kroneckerMap_apply,mul_comm]
    · congr 1
      ext k k'
      simp [margB,Matrix.sum_apply,Matrix.mul_apply]

/-- **N12 for states of low rank.** -/
theorem conclusion_of_rank_le {m n : ℕ} {ρ : Mat (Fin m × Fin n)} (hρ : density ρ) (he : ¬Locc.Separable ρ)
    (hr : ρ.rank ≤ max (margA ρ).rank (margB ρ).rank) : Gain ρ ∧ Conclusion ρ := by
  have h : Gain ρ := by
    by_contra h
    exact he (separable_of_rank_le hρ.1 h hr)
  exact ⟨h,manyCopyNonlocality_of_gain hρ h⟩
end LowRank

end
end Theory.BellSigns.RankBound
