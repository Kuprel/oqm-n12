import math.BellRealignment

/-!
# Tensor powers in laboratory order

These formulas keep the local matrices rectangular, so a test may be
constructed in smaller spaces and pulled back to the original systems.
-/

namespace Theory.BellSigns
open Finset Matrix
open scoped BigOperators ComplexConjugate Kronecker ComplexOrder MatrixOrder
noncomputable section

variable {I J K L M N : Type}

def join (I J : Type) (k : ℕ) : ((Fin k → I) × (Fin k → J)) ≃ (Fin k → I × J) where
  toFun x a := (x.1 a,x.2 a)
  invFun x := (fun a => (x a).1,fun a => (x a).2)
  left_inv _ := rfl
  right_inv _ := rfl

def rep (k : ℕ) (A : Matrix I J ℂ) : Matrix (Fin k → I) (Fin k → J) ℂ :=
  Matrix.of (power A k)

def pile (k : ℕ) (R : Matrix (I × J) (K × L) ℂ) :
    Matrix ((Fin k → I) × (Fin k → J)) ((Fin k → K) × (Fin k → L)) ℂ :=
  (rep k R).submatrix (join I J k) (join K L k)

theorem pile_apply (k : ℕ) (R : Matrix (I × J) (K × L) ℂ)
    (x : (Fin k → I) × (Fin k → J)) (y : (Fin k → K) × (Fin k → L)) :
    pile k R x y = ∏ a, R (x.1 a,x.2 a) (y.1 a,y.2 a) := rfl

theorem pile_star (k : ℕ) (A : Matrix (I × J) (K × L) ℂ) :
    pile k Aᴴ = (pile k A)ᴴ := by
  ext i j
  simp only [pile_apply,conjTranspose_apply,star_prod]

theorem pile_kron (k : ℕ) (A : Matrix I K ℂ) (B : Matrix J L ℂ) :
    pile k (A ⊗ₖ B) = rep k A ⊗ₖ rep k B := by
  ext i j
  simp only [pile_apply,kroneckerMap_apply,prod_mul_distrib]
  rfl

theorem pile_align (k : ℕ) (R : Matrix (I × J) (I × J) ℂ) :
    align (pile k R) = grouped (align R) k := rfl

theorem pile_mul [Fintype K] [Fintype L] (k : ℕ) (A : Matrix (I × J) (K × L) ℂ)
    (B : Matrix (K × L) (M × N) ℂ) :
    pile k (A * B) = pile k A * pile k B := by
  ext i j
  simp only [pile_apply,Matrix.mul_apply,← prod_mul_distrib]
  rw [Fintype.prod_sum]
  exact (Fintype.sum_equiv (join K L k) _ _ fun _ => rfl).symm

variable [Fintype I] [Fintype J] [Fintype K] [Fintype L]

theorem pile_trace (k : ℕ) (R : Matrix (I × J) (I × J) ℂ) :
    (pile k R).trace = R.trace ^ k := by
  unfold trace
  simp only [diag_apply,pile_apply]
  rw [show (∑ i, R i i)^k = ∏ _ : Fin k, ∑ i, R i i by simp,Fintype.prod_sum]
  exact Fintype.sum_equiv (join I J k) _ _ fun _ => rfl

def compress (R : Matrix (K × L) (K × L) ℂ) (A : Matrix I K ℂ) (B : Matrix J L ℂ) :=
  (A ⊗ₖ B) * R * (A ⊗ₖ B)ᴴ

omit [Fintype I] [Fintype J] in
theorem pile_compress (R : Matrix (K × L) (K × L) ℂ)
    (A : Matrix I K ℂ) (B : Matrix J L ℂ) (k : ℕ) :
    pile k (compress R A B) = compress (pile k R) (rep k A) (rep k B) := by
  rw [compress,compress,pile_mul,pile_mul,pile_star,pile_kron]

def energy (A : Matrix I K ℂ) := ∑ i, ∑ j, ‖A i j‖ ^ 2

theorem energy_nonneg (A : Matrix I K ℂ) : 0 ≤ energy A := by unfold energy; positivity

theorem energy_rep (A : Matrix I K ℂ) (k : ℕ) : energy (rep k A) = (energy A)^k := by
  simp only [energy,rep,of_apply,power,norm_prod,← prod_pow]
  have e (x : Fin k → I) : (∑ y : Fin k → K, ∏ a, ‖A (x a) (y a)‖^2) =
      ∏ a, ∑ j, ‖A (x a) j‖^2 :=
    (Fintype.prod_sum (fun a : Fin k => fun j : K => ‖A (x a) j‖^2)).symm
  simp_rw [e]
  rw [← Fintype.prod_sum (fun _ : Fin k => fun i : I => ∑ j, ‖A i j‖^2)]
  simp

def small (A : Matrix I K ℂ) := 4 * Fintype.card I * energy A ≤ 1

theorem small_rep {A : Matrix I K ℂ} (ha : small A) {k : ℕ} (hk : 0 < k) :
    small (rep k A) := by
  unfold small
  rw [energy_rep,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  have hn := energy_nonneg A
  have hp : 4 ≤ (4:ℝ)^k := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 4 by norm_num) hk
  refine le_trans ?_ (pow_le_one₀ (show 0 ≤ 4 * Fintype.card I * energy A by positivity)
    ha (n := k))
  rw [mul_pow,mul_pow]
  gcongr

theorem small_scale (A : Matrix I K ℂ) : ∃ a : ℝ, 0 < a ∧ small ((a:ℂ) • A) := by
  let c := 4 * (Fintype.card I:ℝ) * energy A
  have hc : 0 ≤ c := by unfold c; have := energy_nonneg A; positivity
  let a := Real.sqrt (1/(c+1))
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a,ha,?_⟩
  have e : energy ((a:ℂ) • A) = a^2 * energy A := by
    simp only [energy,Matrix.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos ha,mul_pow,mul_sum]
  rw [small,e,mul_left_comm]
  change a ^ 2 * c ≤ 1
  rw [show a ^ 2 = 1/(c+1) from Real.sq_sqrt (by positivity),div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  linarith

omit [Fintype I] [Fintype J] in
theorem compress_scale (R : Matrix (K × L) (K × L) ℂ)
    (A : Matrix I K ℂ) (B : Matrix J L ℂ) (a b : ℝ) :
    compress R ((a:ℂ) • A) ((b:ℂ) • B) =
      (((a*b)^2 : ℝ) : ℂ) • compress R A B := by
  simp only [compress,smul_kronecker,kronecker_smul,conjTranspose_smul,
    Complex.star_def,map_mul,Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Complex.ofReal_pow,Complex.ofReal_mul]
  congr 1
  ring

theorem pairing_scale (R : Matrix (I × J) (I × J) ℂ)
    (T : I × I → J × J → ℂ) (c : ℂ) :
    pairing T (align (c • R)) = c * pairing T (align R) := by
  simp only [pairing,align,Matrix.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

end
end Theory.BellSigns

/-!
# Two-outcome measurements on the original registers

The compression is an algebraic way to choose the coefficients of a test.
Every trial uses a genuine two-outcome POVM, with no preliminary selection.
-/

namespace Theory.BellSigns
open Finset Matrix
open scoped BigOperators ComplexConjugate Kronecker ComplexOrder MatrixOrder
noncomputable section

variable {I J K L : Type}
variable [Fintype I] [Fintype J] [Fintype K] [Fintype L]

def Effect [DecidableEq K] (E : Matrix K K ℂ) := E.PosSemidef ∧ (1-E).PosSemidef

def Answers [DecidableEq K] [DecidableEq L] (R : Matrix (K × L) (K × L) ℂ) : Prop :=
  ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y), Nonempty X ∧ Nonempty Y ∧
    ∃ (E : X → Matrix K K ℂ) (F : Y → Matrix L L ℂ),
      (∀ x, Effect (E x)) ∧ (∀ y, Effect (F y)) ∧
      ¬ Mixture (fun x y => (R * (E x ⊗ₖ F y)).trace.re)

theorem rank_one_effect [DecidableEq K] {z : K → ℂ} (hz : mass z ≤ 1) :
    Effect (vecMulVec z (star z)) := by
  let P := vecMulVec z (star z)
  have hP : P.PosSemidef := posSemidef_vecMulVec_self_star z
  have e : star z ⬝ᵥ z = (mass z : ℂ) := by
    simp only [dotProduct,Pi.star_apply,Complex.star_def,Complex.conj_mul',mass,
      Complex.ofReal_sum,Complex.ofReal_pow]
  have hsq : P * P = (mass z : ℂ) • P := by
    rw [show P = _ from (rfl : P = vecMulVec z (star z)),vecMulVec_mul_vecMulVec,e,vecMulVec_smul]
  have h0 : 0 ≤ 1 - (mass z : ℂ) := sub_nonneg.mpr (by exact_mod_cast hz)
  refine ⟨hP,?_⟩
  have eq : 1 - P = (1 - P)ᴴ * (1 - P) + (1 - (mass z : ℂ)) • P := by
    rw [conjTranspose_sub,conjTranspose_one,hP.isHermitian.eq,Matrix.sub_mul,
      Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hsq,sub_smul,one_smul]
    abel
  change (1 - P).PosSemidef
  rw [eq]
  exact (posSemidef_conjTranspose_mul_self _).add (hP.smul h0)

def probe (A : Matrix I K ℂ) (x : Setting I) := Aᴴ * raw x * A

theorem probe_effect [DecidableEq K] {A : Matrix I K ℂ} (ha : small A) (x : Setting I) :
    Effect (probe A x) := by
  have he : probe A x = vecMulVec (Aᴴ *ᵥ wave x) (star (Aᴴ *ᵥ wave x)) := by
    rw [probe,raw,mul_vecMulVec,vecMulVec_mul,star_mulVec,conjTranspose_conjTranspose]
  rw [he]
  apply rank_one_effect
  have hw : mass (wave x) ≤ 4 * Fintype.card I := by
    calc
      _ ≤ ∑ _ : I, (2:ℝ)^2 :=
        sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (wave_le x i) 2
      _ = _ := by simp; ring
  have h (j : K) : ‖(Aᴴ *ᵥ wave x) j‖^2 ≤ (4 * Fintype.card I) * ∑ i, ‖A i j‖^2 := by
    have h' := pow_le_pow_left₀ (norm_nonneg _) (cauchy (fun i => Aᴴ j i) (wave x)) 2
    rw [mul_pow,size_sq,size_sq,mul_comm] at h'
    refine h'.trans (mul_le_mul hw ?_ (mass_nonneg _) (by positivity))
    simp [mass]
  unfold mass
  refine (sum_le_sum fun j _ => h j).trans ?_
  rw [← mul_sum,sum_comm]
  exact ha

theorem pullback (R : Matrix (K × L) (K × L) ℂ) (A : Matrix I K ℂ) (B : Matrix J L ℂ)
    (x : Setting I) (y : Setting J) :
    (R * (probe A x ⊗ₖ probe B y)).trace = born (compress R A B) x y := by
  rw [probe,probe,mul_kronecker_mul,mul_kronecker_mul,← conjTranspose_kronecker]
  rw [born,compress,Matrix.mul_assoc (A ⊗ₖ B) R,Matrix.mul_assoc (A ⊗ₖ B),trace_mul_comm (A ⊗ₖ B)]
  simp only [Matrix.mul_assoc]

theorem born_real {R : Matrix (I × J) (I × J) ℂ} (hR : R.IsHermitian)
    (x : Setting I) (y : Setting J) : ((born R x y).re : ℂ) = born R x y := by
  apply Complex.conj_eq_iff_re.mp
  rw [born,← Complex.star_def,← trace_conjTranspose,conjTranspose_mul,hR.eq,
    conjTranspose_kronecker]
  have he {α : Type} (z : Setting α) : (raw z)ᴴ = raw z := by
    simp [raw,conjTranspose_vecMulVec]
  rw [he,he,trace_mul_comm]

variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

theorem small_test {R : Matrix (K × L) (K × L) ℂ} (hR : R.IsHermitian)
    {A : Matrix I K ℂ} {B : Matrix J L ℂ} (ha : small A) (hb : small B)
    {T : I × I → J × J → ℂ} (ht : Contractive T)
    {v : ℝ} (hv : 0 < v) (hs : (compress R A B).trace = (v:ℂ))
    (hu : v < ‖pairing T (align (compress R A B))‖) :
    ∃ k : ℕ, 0 < k ∧ Answers (pile k R) := by
  obtain ⟨k,hk,h⟩ := obstruction ht _ hv hs hu
  let P := rep k A
  let Q := rep k B
  refine ⟨k,hk,Setting (Fin k → I), Setting (Fin k → J),inferInstance,inferInstance,
    inferInstance,inferInstance,probe P,probe Q,probe_effect (small_rep ha hk),
    probe_effect (small_rep hb hk),?_⟩
  apply h _ (pile_align k _) (pile_trace k _)
  intro x y
  change ((Matrix.trace (pile k R * (probe (rep k A) x ⊗ₖ probe (rep k B) y))).re : ℂ) = _
  rw [pullback,← pile_compress]
  apply born_real
  change (pile k (compress R A B))ᴴ = _
  rw [← pile_star,compress,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    hR.eq,Matrix.mul_assoc]

/-- A strict realignment witness after any single pair of rectangular linear
maps suffices. Their overall scale may be arbitrarily small. -/
theorem compressed_test {R : Matrix (K × L) (K × L) ℂ} (hR : R.IsHermitian)
    (A : Matrix I K ℂ) (B : Matrix J L ℂ)
    {T : I × I → J × J → ℂ} (ht : Contractive T)
    {v : ℝ} (hv : 0 < v) (hs : (compress R A B).trace = (v:ℂ))
    (hu : v < ‖pairing T (align (compress R A B))‖) :
    ∃ k : ℕ, 0 < k ∧ Answers (pile k R) := by
  obtain ⟨a,ha,ha'⟩ := small_scale A
  obtain ⟨b,hb,hb'⟩ := small_scale B
  refine small_test hR ha' hb' ht (v := (a*b)^2*v) (by positivity) ?_ ?_
  · rw [compress_scale,trace_smul,hs,smul_eq_mul,Complex.ofReal_mul]
  · rw [compress_scale,pairing_scale,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)]
    exact mul_lt_mul_of_pos_left hu (by positivity)

theorem direct_test {R : Matrix (I × J) (I × J) ℂ} (hR : R.IsHermitian) (hs : R.trace = 1)
    {T : I × I → J × J → ℂ} (ht : Contractive T) (hu : 1 < ‖pairing T (align R)‖) :
    ∃ k : ℕ, 0 < k ∧ Answers (pile k R) := by
  apply compressed_test hR (1 : Matrix I I ℂ) (1 : Matrix J J ℂ) ht zero_lt_one
  · simp [compress,hs]
  · simpa [compress] using hu

end
end Theory.BellSigns

/-!
# Blockwise tests

A filter may act on any fixed, finite block. The final measurement groups
all copies on one side. No communication between blocks or parties is used.
-/

namespace Theory.BellSigns
open Finset Matrix
open scoped BigOperators Kronecker ComplexOrder MatrixOrder
noncomputable section

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

omit [Fintype I] [Fintype K] in
theorem Effect.rename {A : Matrix K K ℂ} (ha : Effect A) (e : I ≃ K) :
    Effect (A.submatrix e e) := by
  refine ⟨ha.1.submatrix _,?_⟩
  have h := ha.2.submatrix e
  simpa only [submatrix_sub,Pi.sub_apply,submatrix_one_equiv] using h

theorem Answers.rename {R : Matrix (K × L) (K × L) ℂ} (h : Answers R)
    (e : I ≃ K) (f : J ≃ L) :
    Answers (R.submatrix (e.prodCongr f) (e.prodCongr f)) := by
  obtain ⟨X,Y,hX,hY,nX,nY,E,F,he,hf,h⟩ := h
  refine ⟨X,Y,hX,hY,nX,nY,fun x => (E x).submatrix e e, fun y => (F y).submatrix f f,
    fun x => (he x).rename e,fun y => (hf y).rename f,?_⟩
  have eq (x : X) (y : Y) :
      (R.submatrix (e.prodCongr f) (e.prodCongr f) *
        ((E x).submatrix e e ⊗ₖ (F y).submatrix f f)).trace =
        (R * (E x ⊗ₖ F y)).trace := by
    change (R.submatrix (e.prodCongr f) (e.prodCongr f) *
      (E x ⊗ₖ F y).submatrix (e.prodCongr f) (e.prodCongr f)).trace = _
    rw [submatrix_mul_equiv]
    exact Fintype.sum_equiv (e.prodCongr f) _ _ fun _ => rfl
  simp_rw [eq]
  exact h

def blocks (I : Type) (k b : ℕ) :
    (Fin (k*b) → I) ≃ (Fin k → Fin b → I) :=
  (finProdFinEquiv.symm.arrowCongr (Equiv.refl I)).trans (Equiv.curry _ _ _)

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem flatten (R : Matrix (I × J) (I × J) ℂ) (k b : ℕ) :
    (pile k (pile b R)).submatrix ((blocks I k b).prodCongr (blocks J k b))
      ((blocks I k b).prodCongr (blocks J k b)) = pile (k*b) R := by
  ext i j
  simp only [submatrix_apply,pile_apply]
  rw [← Fintype.prod_prod_type']
  exact Fintype.prod_equiv finProdFinEquiv _ _ fun _ => rfl

def Detected (R : Matrix (K × L) (K × L) ℂ) := ∃ k : ℕ, 0 < k ∧ Answers (pile k R)

theorem Detected.blocks {R : Matrix (K × L) (K × L) ℂ} {b : ℕ} (hb : 0 < b)
    (h : Detected (pile b R)) : Detected R := by
  obtain ⟨k,hk,ht⟩ := h
  refine ⟨k*b,Nat.mul_pos hk hb,?_⟩
  rw [← flatten]
  exact ht.rename _ _

/-- Strict violation of the computable cross-norm criterion after a local
compression on a finite block. No value is required for a failed branch. -/
def Gain (R : Matrix (K × L) (K × L) ℂ) : Prop :=
  ∃ b : ℕ, 0 < b ∧ ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J)
    (A : Matrix I (Fin b → K) ℂ) (B : Matrix J (Fin b → L) ℂ)
    (T : I × I → J × J → ℂ) (v : ℝ),
    let σ := compress (pile b R) A B
    Contractive T ∧ 0 < v ∧ σ.trace = (v:ℂ) ∧ v < ‖pairing T (align σ)‖

theorem Gain.detected {R : Matrix (K × L) (K × L) ℂ} (hR : R.IsHermitian)
    (h : Gain R) : Detected R := by
  classical
  obtain ⟨b,hb,I,J,hI,hJ,A,B,T,v,ht,hv,hs,hu⟩ := h
  have hh : (pile b R).IsHermitian := by
    rw [IsHermitian,← pile_star,hR.eq]
  exact Detected.blocks hb (compressed_test hh A B ht hv hs hu)

end
end Theory.BellSigns
