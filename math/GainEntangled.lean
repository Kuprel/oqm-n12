import math.BellCompression
import math.Separable

/-!
# A strict realignment gain rules out separability

For a separable state every local compression of every number of copies is separable, and a
contraction paired with the realignment of a separable state never exceeds its trace.
-/

namespace Theory.BellSigns
open Finset Matrix
open scoped Kronecker ComplexOrder MatrixOrder

namespace GainSep

/-- A positive matrix is a Gram matrix. -/
theorem psd_gram {n : Type} [Fintype n] {P : Matrix n n ℂ} (hP : P.PosSemidef) :
    ∃ X : Matrix n n ℂ, P = Xᴴ * X := by
  classical
  obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg
  exact ⟨X, hX⟩

/-- The trace of a Gram matrix is the energy of its factor. -/
theorem gram_trace {m n : Type} [Fintype m] [Fintype n] (X : Matrix m n ℂ) :
    (Xᴴ * X).trace = (energy X : ℂ) := by
  simp only [trace, diag_apply, mul_apply, conjTranspose_apply, Complex.star_def,
    Complex.conj_mul', energy, Complex.ofReal_sum, Complex.ofReal_pow]
  exact sum_comm

/-- The entries of a Gram matrix, read as one vector, are bounded by its trace. -/
theorem gram_size {m n : Type} [Fintype m] [Fintype n] (X : Matrix m n ℂ) :
    size (fun x : n × n => (Xᴴ * X) x.1 x.2) ≤ energy X := by
  have h (i j : n) :
      ‖(Xᴴ * X) i j‖ ^ 2 ≤ (∑ r, ‖X r i‖ ^ 2) * ∑ r, ‖X r j‖ ^ 2 := by
    have h' := pow_le_pow_left₀ (norm_nonneg _) (cauchy (fun r => Xᴴ i r) (fun r => X r j)) 2
    rw [mul_pow, size_sq, size_sq] at h'
    simpa only [mul_apply, mass, conjTranspose_apply, norm_star] using h'
  have hm : mass (fun x : n × n => (Xᴴ * X) x.1 x.2) ≤ (∑ i, ∑ r, ‖X r i‖ ^ 2) ^ 2 := by
    unfold mass
    rw [Fintype.sum_prod_type, sq, sum_mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => h i j
  have he : energy X = ∑ i, ∑ r, ‖X r i‖ ^ 2 := by
    unfold energy
    exact sum_comm
  rw [he]
  exact (Real.sqrt_le_sqrt hm).trans_eq (Real.sqrt_sq (by positivity))

/-- A positive matrix has real trace, and its entries, read as one vector, have norm at most
its trace. -/
theorem psd_size {n : Type} [Fintype n] {P : Matrix n n ℂ} (hP : P.PosSemidef) :
    ∃ t : ℝ, P.trace = t ∧ size (fun x : n × n => P x.1 x.2) ≤ t := by
  obtain ⟨X, rfl⟩ := psd_gram hP
  exact ⟨energy X, gram_trace X, gram_size X⟩

/-- The tensor product of a finite family of matrices. -/
noncomputable def tens {m n : Type} {b : ℕ} (X : Fin b → Matrix m n ℂ) :
    Matrix (Fin b → m) (Fin b → n) ℂ :=
  Matrix.of fun u v => ∏ a, X a (u a) (v a)

theorem tens_gram {m n : Type} [Fintype m] {b : ℕ} (X : Fin b → Matrix m n ℂ) :
    tens (fun a => (X a)ᴴ * X a) = (tens X)ᴴ * tens X := by
  ext u v
  simp only [tens, of_apply, mul_apply, conjTranspose_apply, star_prod, ← prod_mul_distrib]
  exact Fintype.prod_sum (fun a r => star (X a r (u a)) * X a r (v a))

/-- A tensor product of positive matrices is positive. -/
theorem tens_psd {n : Type} [Fintype n] {b : ℕ} {P : Fin b → Matrix n n ℂ}
    (hP : ∀ a, (P a).PosSemidef) : (tens P).PosSemidef := by
  choose X hX using fun a => psd_gram (hP a)
  rw [show P = fun a => (X a)ᴴ * X a from funext hX, tens_gram]
  exact posSemidef_conjTranspose_mul_self _

/-- Several copies of a separable state form a separable state. -/
theorem separable_pile {M N : Type} [Fintype M] [Fintype N] {R : Matrix (M × N) (M × N) ℂ}
    (h : Theory.Locc.Separable R) (b : ℕ) : Theory.Locc.Separable (pile b R) := by
  obtain ⟨κ, _, α, β, hα, hβ, rfl⟩ := h
  refine ⟨Fin b → κ, inferInstance, fun f => tens fun a => α (f a),
    fun f => tens fun a => β (f a), fun f => tens_psd fun a => hα (f a),
    fun f => tens_psd fun a => hβ (f a), ?_⟩
  ext x y
  simp only [pile_apply, Matrix.sum_apply, kroneckerMap_apply, tens, of_apply, ← prod_mul_distrib]
  exact Fintype.prod_sum (fun a k => α k (x.1 a) (y.1 a) * β k (x.2 a) (y.2 a))

/-- A local compression of a separable state is separable. -/
theorem separable_compress {I J M N : Type} [Fintype I] [Fintype J] [Fintype M] [Fintype N]
    {R : Matrix (M × N) (M × N) ℂ} (h : Theory.Locc.Separable R)
    (A : Matrix I M ℂ) (B : Matrix J N ℂ) : Theory.Locc.Separable (compress R A B) := by
  obtain ⟨κ, _, α, β, hα, hβ, rfl⟩ := h
  refine ⟨κ, inferInstance, fun k => A * α k * Aᴴ, fun k => B * β k * Bᴴ,
    fun k => (hα k).mul_mul_conjTranspose_same A,
    fun k => (hβ k).mul_mul_conjTranspose_same B, ?_⟩
  rw [compress, Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]

/-- A contraction paired with the realignment of a separable state is at most its trace. -/
theorem pairing_le_of_separable {I J : Type} [Fintype I] [Fintype J]
    {σ : Matrix (I × J) (I × J) ℂ} (h : Theory.Locc.Separable σ)
    {T : I × I → J × J → ℂ} (ht : Contractive T) :
    ∃ t : ℝ, σ.trace = t ∧ ‖pairing T (align σ)‖ ≤ t := by
  obtain ⟨κ, _, P, Q, hP, hQ, rfl⟩ := h
  choose p hp hp' using fun k => psd_size (hP k)
  choose q hq hq' using fun k => psd_size (hQ k)
  refine ⟨∑ k, p k * q k, ?_, ?_⟩
  · rw [trace_sum, Complex.ofReal_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [trace_kronecker, hp, hq, Complex.ofReal_mul]
  · have e : pairing T (align (∑ k, P k ⊗ₖ Q k)) =
        ∑ k, pairing T (fun x y => P k x.1 x.2 * Q k y.1 y.2) := by
      simp only [pairing, align, Matrix.sum_apply, kroneckerMap_apply, mul_sum]
      calc _ = ∑ x, ∑ k, ∑ y, T x y * (P k x.1 x.2 * Q k y.1 y.2) :=
            sum_congr rfl fun x _ => sum_comm
        _ = _ := sum_comm
    rw [e]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
    exact (ht.bilinear (fun x => P k x.1 x.2) (fun y => Q k y.1 y.2)).trans
      (mul_le_mul (hp' k) (hq' k) (size_nonneg _) ((size_nonneg _).trans (hp' k)))

end GainSep

open GainSep

variable {K L : Type} [Fintype K] [Fintype L]

theorem not_separable_of_gain {R : Matrix (K × L) (K × L) ℂ} (h : Gain R) : ¬ Theory.Locc.Separable R := by
  intro hR
  obtain ⟨b, -, I, J, _, _, A, B, T, v, ht, -, hs, hu⟩ := h
  have hs' : (compress (pile b R) A B).trace = (v : ℂ) := hs
  have hu' : v < ‖pairing T (align (compress (pile b R) A B))‖ := hu
  obtain ⟨t, htr, hle⟩ :=
    pairing_le_of_separable (separable_compress (separable_pile hR b) A B) ht
  rw [hs'] at htr
  have hvt : v = t := by exact_mod_cast htr
  linarith

end Theory.BellSigns
