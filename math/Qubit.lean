import Mathlib

/-!
# Step 4: the ball is a qubit

Step 2 of the page says the states of a bit fill a solid ball, and Step 3 says the ball has
three dimensions. This file checks that the three-dimensional ball is the familiar quantum bit.

* `ρ x y z` is the 2×2 complex matrix `(1 + x σx + y σy + z σz) / 2`.
* `hermitian_trace_one`: every Hermitian matrix of trace one is `ρ x y z` for exactly one point.
* `ρ_posSemidef_iff`: the matrix is a state (positive semidefinite) exactly when the point lies
  in the unit ball.
* `ρ_pure_iff`: the pure states are the surface of the ball.
* `born_rule`: the trace rule of quantum theory is the ball's rule `(1 + n·r) / 2`.
* `ρ_eigenvalues_iff`: the eigenvalues of `ρ x y z` are `(1 ± |r|) / 2`, and both occur.
* `U_rotates`, `U_two_pi`: the unitary matrices `U θ = exp (-i θ σz / 2)` turn the ball about
  the z axis by the angle `θ`, and a full turn is the matrix `-1`. Only this family of turns
  is checked here, not every unitary matrix.
* `schrodinger_forced`: a differentiable family of reversible changes obeys the Schrödinger
  equation with a Hermitian `H`.
* `schrodinger_solution`: for a Hermitian `H`, `exp(-i t H)` is such a family.
-/

namespace Theory.Qubit

open Matrix
open scoped ComplexOrder

noncomputable section

/-- The Pauli matrix `σx`. -/
def σx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The Pauli matrix `σy`. -/
def σy : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- The Pauli matrix `σz`. -/
def σz : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The matrix that belongs to the point `(x, y, z)`: one half of `1 + x σx + y σy + z σz`. -/
def ρ (x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1/2 : ℂ) • (1 + (x:ℂ) • σx + (y:ℂ) • σy + (z:ℂ) • σz)

/-- The four entries of `ρ x y z`, written out. -/
theorem ρ_eq (x y z : ℝ) :
    ρ x y z = !![((1 + z) / 2 : ℂ), ((x - y * Complex.I) / 2 : ℂ);
                 ((x + y * Complex.I) / 2 : ℂ), ((1 - z) / 2 : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ρ, σx, σy, σz] <;> ring

/-- The top left entry of `ρ x y z`. -/
private lemma ρ_00 (x y z : ℝ) : ρ x y z 0 0 = ((1 + z) / 2 : ℂ) :=
  congrFun (congrFun (ρ_eq x y z) 0) 0

/-- The top right entry of `ρ x y z`. -/
private lemma ρ_01 (x y z : ℝ) : ρ x y z 0 1 = ((x - y * Complex.I) / 2 : ℂ) :=
  congrFun (congrFun (ρ_eq x y z) 0) 1

/-- The bottom left entry of `ρ x y z`. -/
private lemma ρ_10 (x y z : ℝ) : ρ x y z 1 0 = ((x + y * Complex.I) / 2 : ℂ) :=
  congrFun (congrFun (ρ_eq x y z) 1) 0

/-- The bottom right entry of `ρ x y z`. -/
private lemma ρ_11 (x y z : ℝ) : ρ x y z 1 1 = ((1 - z) / 2 : ℂ) :=
  congrFun (congrFun (ρ_eq x y z) 1) 1

/-- The square of a real number, seen as a complex number, has the expected real part. -/
private lemma re_ofReal_sq (t : ℝ) : ((t : ℂ) ^ 2).re = t ^ 2 := by
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- The square of a real number, seen as a complex number, has no imaginary part. -/
private lemma im_ofReal_sq (t : ℝ) : ((t : ℂ) ^ 2).im = 0 := by
  rw [← Complex.ofReal_pow, Complex.ofReal_im]

/-- The matrix of a point is Hermitian. This is the first condition on a density matrix. -/
theorem ρ_isHermitian (x y z : ℝ) : (ρ x y z).IsHermitian := by
  rw [Matrix.IsHermitian, ρ_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff]

/-- The matrix of a point has trace one. The chances of all outcomes add up to one. -/
theorem ρ_trace (x y z : ℝ) : (ρ x y z).trace = 1 := by
  rw [ρ_eq]
  simp [Matrix.trace, Fin.sum_univ_two]
  ring

/-- Different points give different matrices. -/
theorem ρ_injective {x y z x' y' z' : ℝ} (h : ρ x y z = ρ x' y' z') :
    x = x' ∧ y = y' ∧ z = z' := by
  rw [ρ_eq, ρ_eq] at h
  have h00 := congrFun (congrFun h 0) 0
  have h10 := congrFun (congrFun h 1) 0
  simp [Complex.ext_iff] at h00 h10
  exact ⟨h10.1, h10.2, h00⟩

/-- Every Hermitian 2×2 matrix of trace one is the matrix of exactly one point `(x, y, z)`.
So three real numbers describe the bit, as Step 3 of the page counted. -/
theorem hermitian_trace_one (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.IsHermitian)
    (htr : M.trace = 1) : ∃! r : ℝ × ℝ × ℝ, M = ρ r.1 r.2.1 r.2.2 := by
  have h00 : star (M 0 0) = M 0 0 := by
    have := congrFun (congrFun hM 0) 0
    simpa [Matrix.conjTranspose_apply] using this
  have h11 : star (M 1 1) = M 1 1 := by
    have := congrFun (congrFun hM 1) 1
    simpa [Matrix.conjTranspose_apply] using this
  have h01 : star (M 1 0) = M 0 1 := by
    have := congrFun (congrFun hM 0) 1
    simpa [Matrix.conjTranspose_apply] using this
  have htr' : M 0 0 + M 1 1 = 1 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using htr
  simp only [Complex.ext_iff, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im] at h00 h11 h01 htr'
  refine ⟨(2 * (M 1 0).re, 2 * (M 1 0).im, (M 0 0).re - (M 1 1).re), ?_, ?_⟩
  · show M = ρ (2 * (M 1 0).re) (2 * (M 1 0).im) ((M 0 0).re - (M 1 1).re)
    rw [ρ_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff] <;> constructor <;> linarith
  · rintro ⟨x, y, z⟩ hxyz
    have hxyz' : M = ρ x y z := hxyz
    have key : ρ x y z = ρ (2 * (M 1 0).re) (2 * (M 1 0).im) ((M 0 0).re - (M 1 1).re) := by
      rw [← hxyz']
      rw [ρ_eq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff] <;> constructor <;> linarith
    obtain ⟨hx, hy, hz⟩ := ρ_injective key
    simp [hx, hy, hz]

/-- The determinant of the matrix of a point is a quarter of `1 - x² - y² - z²`. -/
theorem ρ_det (x y z : ℝ) :
    (ρ x y z).det = (((1 - x ^ 2 - y ^ 2 - z ^ 2) / 4 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two, ρ_00, ρ_01, ρ_10, ρ_11]
  push_cast
  linear_combination ((y : ℂ) ^ 2 / 4) * Complex.I_sq

/-- For a point in the unit ball this real quadratic expression is never negative. It is twice
the quadratic form of `ρ x y z`, written in real and imaginary parts. -/
private lemma quad_nonneg (x y z a1 a2 b1 b2 : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1) :
    0 ≤ (1 + z) * (a1 ^ 2 + a2 ^ 2) + (1 - z) * (b1 ^ 2 + b2 ^ 2)
        + 2 * (x * (a1 * b1 + a2 * b2) + y * (a1 * b2 - a2 * b1)) := by
  have hz : -1 ≤ z := by nlinarith [sq_nonneg x, sq_nonneg y]
  rcases eq_or_lt_of_le hz with hz' | hz'
  · have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    subst hx hy
    rw [← hz']
    nlinarith [sq_nonneg b1, sq_nonneg b2]
  · have hpos : 0 < 1 + z := by linarith
    have key : (1 + z) * ((1 + z) * (a1 ^ 2 + a2 ^ 2) + (1 - z) * (b1 ^ 2 + b2 ^ 2)
          + 2 * (x * (a1 * b1 + a2 * b2) + y * (a1 * b2 - a2 * b1)))
        = ((1 + z) * a1 + x * b1 + y * b2) ^ 2 + ((1 + z) * a2 + x * b2 - y * b1) ^ 2
          + (1 - x ^ 2 - y ^ 2 - z ^ 2) * (b1 ^ 2 + b2 ^ 2) := by ring
    have hrhs : 0 ≤ ((1 + z) * a1 + x * b1 + y * b2) ^ 2 + ((1 + z) * a2 + x * b2 - y * b1) ^ 2
          + (1 - x ^ 2 - y ^ 2 - z ^ 2) * (b1 ^ 2 + b2 ^ 2) := by
      have h1 : 0 ≤ 1 - x ^ 2 - y ^ 2 - z ^ 2 := by linarith
      positivity
    rw [← key] at hrhs
    exact nonneg_of_mul_nonneg_right hrhs hpos

/-- The quadratic form of `ρ x y z`, computed: it is a real number, half of the expression
in `quad_nonneg`. -/
private lemma ρ_quadForm (x y z : ℝ) (v : Fin 2 → ℂ) :
    star v ⬝ᵥ (ρ x y z *ᵥ v)
      = ((((1 + z) * ((v 0).re ^ 2 + (v 0).im ^ 2) + (1 - z) * ((v 1).re ^ 2 + (v 1).im ^ 2)
          + 2 * (x * ((v 0).re * (v 1).re + (v 0).im * (v 1).im)
            + y * ((v 0).re * (v 1).im - (v 0).im * (v 1).re))) / 2 : ℝ) : ℂ) := by
  rw [ρ_eq]
  apply Complex.ext <;>
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, re_ofReal_sq, im_ofReal_sq] <;> ring

/-- A point gives a quantum state (a positive semidefinite matrix) exactly when it lies in the
solid unit ball. This is the page's claim that the ball of Step 2 is the set of states of a
qubit. -/
theorem ρ_posSemidef_iff (x y z : ℝ) :
    (ρ x y z).PosSemidef ↔ x ^ 2 + y ^ 2 + z ^ 2 ≤ 1 := by
  constructor
  · intro h
    have hdet := h.det_nonneg
    rw [ρ_det, Complex.zero_le_real] at hdet
    linarith
  · intro h
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (ρ_isHermitian x y z) fun v => ?_
    rw [ρ_quadForm, Complex.zero_le_real]
    have := quad_nonneg x y z (v 0).re (v 0).im (v 1).re (v 1).im h
    linarith

/-- The characteristic equation of the matrix of a point. Its trace is 1 and its determinant
is `(1 - x² - y² - z²) / 4`, so `ρ² - ρ + (1 - x² - y² - z²) / 4 = 0`. -/
theorem ρ_characteristic (x y z : ℝ) :
    ρ x y z * ρ x y z - ρ x y z
      + (((1 - x ^ 2 - y ^ 2 - z ^ 2) / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ρ_00, ρ_01, ρ_10, ρ_11] <;>
    first
      | linear_combination (-(y : ℂ) ^ 2 / 4) * Complex.I_sq
      | ring

/-- Every eigenvalue of the matrix of a point solves the characteristic equation. -/
theorem ρ_eigenvalue (x y z : ℝ) (v : Fin 2 → ℂ) (hv : v ≠ 0) (lam : ℂ)
    (h : ρ x y z *ᵥ v = lam • v) :
    lam ^ 2 - lam + (((1 - x ^ 2 - y ^ 2 - z ^ 2) / 4 : ℝ) : ℂ) = 0 := by
  have h2 : (ρ x y z * ρ x y z) *ᵥ v = (lam ^ 2) • v := by
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, h, smul_smul, sq]
  have hc := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M *ᵥ v) (ρ_characteristic x y z)
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.zero_mulVec, h2, h] at hc
  have h3 : (lam ^ 2 - lam + (((1 - x ^ 2 - y ^ 2 - z ^ 2) / 4 : ℝ) : ℂ)) • v = 0 := by
    rw [add_smul, sub_smul]
    exact hc
  rcases smul_eq_zero.mp h3 with h4 | h4
  · exact h4
  · exact absurd h4 hv

/-- **The two eigenvalues are `(1 + s) / 2` and `(1 - s) / 2`**, where `s` is the length of
the point: `s² = x² + y² + z²`. These are the two roots of the characteristic equation.
Neither root is negative exactly when `s ≤ 1`, which is the page's reading of the ball. -/
theorem eigenvalue_roots (s lam : ℝ) :
    lam ^ 2 - lam + (1 - s ^ 2) / 4 = 0 ↔ lam = (1 + s) / 2 ∨ lam = (1 - s) / 2 := by
  constructor
  · intro h
    have h2 : (lam - (1 + s) / 2) * (lam - (1 - s) / 2) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · left
      linarith
    · right
      linarith
  · rintro (h | h) <;> subst h <;> ring

/-- A real root of the characteristic equation is an eigenvalue: some nonzero vector `v` has
`ρ v = lam v`. -/
private lemma ρ_has_eigenvector (x y z lam : ℝ)
    (h : lam ^ 2 - lam + (1 - (x ^ 2 + y ^ 2 + z ^ 2)) / 4 = 0) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ρ x y z *ᵥ v = (lam : ℂ) • v := by
  have hC : (lam : ℂ) ^ 2 - lam + (1 - ((x : ℂ) ^ 2 + (y : ℂ) ^ 2 + (z : ℂ) ^ 2)) / 4 = 0 := by
    exact_mod_cast h
  have hdet : (ρ x y z - (lam : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), ρ_00, ρ_01, ρ_10, ρ_11,
      smul_eq_mul, mul_one, mul_zero, sub_zero]
    linear_combination hC + ((y : ℂ) ^ 2 / 4) * Complex.I_sq
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv0
  exact hv0

/-- **The eigenvalues of a state are `(1 + |r|) / 2` and `(1 - |r|) / 2`.** Here
`|r| = √(x² + y² + z²)` is the length of the point. A complex number `lam` is an eigenvalue of
`ρ x y z` (some nonzero vector `v` has `ρ v = lam v`) exactly when it is one of these two
numbers. So every eigenvalue has this form, and both values occur. This joins
`ρ_eigenvalue` and `eigenvalue_roots` into one statement. -/
theorem ρ_eigenvalues_iff (x y z : ℝ) (lam : ℂ) :
    (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ρ x y z *ᵥ v = lam • v) ↔
      lam = (((1 + √(x ^ 2 + y ^ 2 + z ^ 2)) / 2 : ℝ) : ℂ)
        ∨ lam = (((1 - √(x ^ 2 + y ^ 2 + z ^ 2)) / 2 : ℝ) : ℂ) := by
  have hs : √(x ^ 2 + y ^ 2 + z ^ 2) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 :=
    Real.sq_sqrt (by positivity)
  constructor
  · rintro ⟨v, hv, h⟩
    have hc := ρ_eigenvalue x y z v hv lam h
    have hsC : ((√(x ^ 2 + y ^ 2 + z ^ 2) : ℝ) : ℂ) ^ 2
        = (x : ℂ) ^ 2 + (y : ℂ) ^ 2 + (z : ℂ) ^ 2 := by
      exact_mod_cast hs
    have h2 : (lam - (((1 + √(x ^ 2 + y ^ 2 + z ^ 2)) / 2 : ℝ) : ℂ))
        * (lam - (((1 - √(x ^ 2 + y ^ 2 + z ^ 2)) / 2 : ℝ) : ℂ)) = 0 := by
      push_cast at hc ⊢
      linear_combination hc - hsC / 4
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact Or.inl (sub_eq_zero.mp h3)
    · exact Or.inr (sub_eq_zero.mp h3)
  · intro hl
    have hroot : ∀ t : ℝ, (t = (1 + √(x ^ 2 + y ^ 2 + z ^ 2)) / 2
        ∨ t = (1 - √(x ^ 2 + y ^ 2 + z ^ 2)) / 2) →
        t ^ 2 - t + (1 - (x ^ 2 + y ^ 2 + z ^ 2)) / 4 = 0 := by
      intro t ht
      rw [← hs]
      exact (eigenvalue_roots _ t).mpr ht
    rcases hl with rfl | rfl
    · exact ρ_has_eigenvector x y z _ (hroot _ (Or.inl rfl))
    · exact ρ_has_eigenvector x y z _ (hroot _ (Or.inr rfl))

/-- A state is pure (the matrix is a projection) exactly when the point lies on the surface of
the ball. Mixed states are the inside. -/
theorem ρ_pure_iff (x y z : ℝ) :
    ρ x y z * ρ x y z = ρ x y z ↔ x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
  rw [ρ_eq]
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] at h00
    nlinarith [h00]
  · intro h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;>
      constructor <;> nlinarith [h]

/-- The Born rule. The trace of the product of two state matrices is `(1 + r·n) / 2`, the rule
that Step 2 of the page read off from the shape of the ball. When the second point is on the
surface, this is the chance that a measurement along it says yes. -/
theorem born_rule (x y z a b c : ℝ) :
    (ρ x y z * ρ a b c).trace = (((1 + (x * a + y * b + z * c)) / 2 : ℝ) : ℂ) := by
  rw [ρ_eq, ρ_eq]
  apply Complex.ext <;>
    simp [Matrix.trace, Fin.sum_univ_two] <;> ring

/-! ### Turns of the ball about the z axis are unitary matrices -/

/-- The phase `exp (i w)`. -/
private def ph (w : ℝ) : ℂ := Complex.exp ((w : ℂ) * Complex.I)

/-- Phases multiply when their angles add. -/
private lemma ph_add (a b : ℝ) : ph (a + b) = ph a * ph b := by
  unfold ph
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The phase of the angle zero is one. -/
private lemma ph_zero : ph 0 = 1 := by
  simp [ph]

/-- Conjugating a phase reverses its angle. -/
private lemma star_ph (w : ℝ) : star (ph w) = ph (-w) := by
  unfold ph
  rw [← starRingEnd_apply, ← Complex.exp_conj]
  congr 1
  simp

/-- Euler's formula for the phase. -/
private lemma ph_eq (w : ℝ) :
    ph w = Complex.cos (w : ℂ) + Complex.sin (w : ℂ) * Complex.I := by
  unfold ph
  exact Complex.exp_mul_I _

/-- Euler's formula for the phase of the opposite angle. -/
private lemma ph_neg_eq (w : ℝ) :
    ph (-w) = Complex.cos (w : ℂ) - Complex.sin (w : ℂ) * Complex.I := by
  rw [ph_eq, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
  ring

/-- The phase of a half turn is `-1`. -/
private lemma ph_pi : ph Real.pi = -1 := by
  unfold ph
  exact Complex.exp_pi_mul_I

/-- The phase of a half turn the other way is also `-1`. -/
private lemma ph_neg_pi : ph (-Real.pi) = -1 := by
  rw [← star_ph, ph_pi, star_neg, star_one]

/-- Two 2×2 matrices are equal when their four entries are equal. -/
private lemma ext2 {M N : Matrix (Fin 2) (Fin 2) ℂ} (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

/-- An entry of a product of two 2×2 matrices, written out. -/
private lemma mul2 (M N : Matrix (Fin 2) (Fin 2) ℂ) (i k : Fin 2) :
    (M * N) i k = M i 0 * N 0 k + M i 1 * N 1 k := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

/-- The unitary matrix that turns the ball about the z axis by the angle `θ`. -/
def U (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (-(θ / 2) * Complex.I), 0; 0, Complex.exp ((θ / 2) * Complex.I)]

/-- The top left entry of `U θ`. -/
private lemma U_00 (θ : ℝ) : U θ 0 0 = ph (-(θ / 2)) := by
  simp [U, ph]

/-- The top right entry of `U θ`. -/
private lemma U_01 (θ : ℝ) : U θ 0 1 = 0 := by
  simp [U]

/-- The bottom left entry of `U θ`. -/
private lemma U_10 (θ : ℝ) : U θ 1 0 = 0 := by
  simp [U]

/-- The bottom right entry of `U θ`. -/
private lemma U_11 (θ : ℝ) : U θ 1 1 = ph (θ / 2) := by
  simp [U, ph]

/-- Turning by a sum of angles is the same as turning twice. -/
theorem U_add (θ φ : ℝ) : U (θ + φ) = U θ * U φ := by
  apply ext2
  · simp only [mul2, U_00, U_01, U_10, mul_zero, add_zero]
    rw [← ph_add]
    congr 1
    ring
  · simp only [mul2, U_00, U_01, U_11, mul_zero, zero_mul, add_zero]
  · simp only [mul2, U_00, U_10, U_11, mul_zero, zero_mul, add_zero]
  · simp only [mul2, U_01, U_10, U_11, mul_zero, zero_add]
    rw [← ph_add]
    congr 1
    ring

/-- Turning by the angle zero does nothing. -/
theorem U_zero : U 0 = 1 := by
  apply ext2
  · rw [U_00]
    simp [ph_zero]
  · rw [U_01]
    simp
  · rw [U_10]
    simp
  · rw [U_11]
    simp [ph_zero]

/-- The conjugate transpose of a turn is the turn by the opposite angle. -/
theorem U_conjTranspose (θ : ℝ) : (U θ)ᴴ = U (-θ) := by
  apply ext2
  · simp only [Matrix.conjTranspose_apply, U_00, star_ph]
    congr 1
    ring
  · simp only [Matrix.conjTranspose_apply, U_01, U_10, star_zero]
  · simp only [Matrix.conjTranspose_apply, U_01, U_10, star_zero]
  · simp only [Matrix.conjTranspose_apply, U_11, star_ph]
    congr 1
    ring

/-- Each turn is a unitary matrix. It is a reversible change of the qubit. -/
theorem U_unitary (θ : ℝ) : (U θ)ᴴ * U θ = 1 := by
  rw [U_conjTranspose, ← U_add, neg_add_cancel, U_zero]

/-- The unitary matrix `U θ` acts on states as a rotation of the ball about the z axis by the
angle `θ`: the state matrix `ρ` becomes `U θ ρ (U θ)ᴴ`. Only this one family of turns is
covered. That every `2 × 2` unitary matrix acts on the ball as a rotation is not proved
here. -/
theorem U_rotates (θ x y z : ℝ) :
    U θ * ρ x y z * (U θ)ᴴ
      = ρ (x * Real.cos θ - y * Real.sin θ) (x * Real.sin θ + y * Real.cos θ) z := by
  have h_ab : ph (-(θ / 2)) * ph (θ / 2) = 1 := by
    rw [← ph_add, neg_add_cancel, ph_zero]
  have h_aa : ph (-(θ / 2)) * ph (-(θ / 2))
      = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.ofReal_cos, Complex.ofReal_sin, ← ph_neg_eq, ← ph_add]
    congr 1
    ring
  have h_bb : ph (θ / 2) * ph (θ / 2)
      = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.ofReal_cos, Complex.ofReal_sin, ← ph_eq, ← ph_add]
    congr 1
    ring
  apply ext2
  · simp only [mul2, Matrix.conjTranspose_apply, U_00, U_01, ρ_00, ρ_01, ρ_10, ρ_11,
      star_ph, star_zero, neg_neg, mul_zero, zero_mul, add_zero]
    linear_combination ((1 + (z : ℂ)) / 2) * h_ab
  · simp only [mul2, Matrix.conjTranspose_apply, U_00, U_01, U_10, U_11, ρ_00, ρ_01, ρ_10, ρ_11,
      star_ph, star_zero, mul_zero, zero_mul, add_zero, zero_add,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
    linear_combination (((x : ℂ) - (y : ℂ) * Complex.I) / 2) * h_aa
      + ((y : ℂ) * (Real.sin θ : ℂ) / 2) * Complex.I_sq
  · simp only [mul2, Matrix.conjTranspose_apply, U_00, U_01, U_10, U_11, ρ_00, ρ_01, ρ_10, ρ_11,
      star_ph, star_zero, neg_neg, mul_zero, zero_mul, add_zero, zero_add,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
    linear_combination (((x : ℂ) + (y : ℂ) * Complex.I) / 2) * h_bb
      + ((y : ℂ) * (Real.sin θ : ℂ) / 2) * Complex.I_sq
  · simp only [mul2, Matrix.conjTranspose_apply, U_10, U_11, ρ_00, ρ_01, ρ_10, ρ_11,
      star_ph, star_zero, mul_zero, zero_mul, zero_add]
    linear_combination ((1 - (z : ℂ)) / 2) * h_ab

/-- A full turn of the ball brings every state back, yet the matrix that does it is `-1` and
not `1`. Step 7 of the page uses this sign. It is why spin one half needs two full turns. -/
theorem U_two_pi : U (2 * Real.pi) = -1 := by
  have e1 : -(2 * Real.pi / 2) = -Real.pi := by ring
  have e2 : 2 * Real.pi / 2 = Real.pi := by ring
  apply ext2
  · rw [U_00, e1, ph_neg_pi]
    simp
  · rw [U_01]
    simp
  · rw [U_10]
    simp
  · rw [U_11, e2, ph_pi]
    simp

/-! ### Steady rotation is the Schrödinger equation -/

/-- The Schrödinger equation is forced. Take any family `U t` of reversible changes, one for
each time, that composes like time (`U (s + t) = U s * U t`), keeps probabilities
(`star (U t) * U t = 1`), and has a rate of change at time zero. Then there is a Hermitian `H`
with `dU/dt = -(i H) U` at every time. That is the Schrödinger equation `i dU/dt = H U`,
in units where `ħ = 1`.

The setting is any complex normed star algebra with continuous star, for example the complex
`n × n` matrices. -/
theorem schrodinger_forced {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℂ A]
    [StarModule ℂ A] [ContinuousStar A]
    (U : ℝ → A) (G : A) (hgroup : ∀ s t, U (s + t) = U s * U t)
    (hunit : ∀ t, star (U t) * U t = 1) (hderiv : HasDerivAt U G 0) :
    ∃ H : A, star H = H ∧ ∀ t, HasDerivAt U (-(Complex.I • H) * U t) t := by
  have hU0 : U 0 = 1 := by
    have h1 : U 0 = U 0 * U 0 := by
      have h := hgroup 0 0
      rwa [add_zero] at h
    calc U 0 = (star (U 0) * U 0) * U 0 := by rw [hunit 0, one_mul]
      _ = star (U 0) * (U 0 * U 0) := by rw [mul_assoc]
      _ = star (U 0) * U 0 := by rw [← h1]
      _ = 1 := hunit 0
  have hstar : star G + G = 0 := by
    have h1 : HasDerivAt (fun t => star (U t) * U t) (star G * U 0 + star (U 0) * G) 0 :=
      hderiv.star.mul hderiv
    have h2 : (fun t => star (U t) * U t) = fun _ => (1 : A) := funext hunit
    rw [h2] at h1
    have h3 := h1.unique (hasDerivAt_const (0 : ℝ) (1 : A))
    rw [hU0, star_one, mul_one, one_mul] at h3
    exact h3
  have hG : star G = -G := eq_neg_of_add_eq_zero_left hstar
  refine ⟨Complex.I • G, ?_, fun t => ?_⟩
  · rw [star_smul, hG]
    simp
  · have h0 : HasDerivAt U G (t - t) := by
      rw [sub_self]
      exact hderiv
    have h1 : HasDerivAt (fun s => U (s - t)) G t := HasDerivAt.comp_sub_const t t h0
    have h2 : HasDerivAt (fun s => U (s - t) * U t) (G * U t) t := h1.mul_const (U t)
    have h3 : (fun s => U (s - t) * U t) = U := by
      funext s
      rw [← hgroup, sub_add_cancel]
    rw [h3] at h2
    have h4 : -(Complex.I • (Complex.I • G)) * U t = G * U t := by
      rw [smul_smul, Complex.I_mul_I]
      simp
    rw [h4]
    exact h2

/-- The Schrödinger equation has the expected solution. For a Hermitian `H` in a complete
complex normed star algebra (for example the complex `n × n` matrices), the family
`U t = exp (-(i t H))` composes like time, keeps probabilities, and has rate of change
`-(i H)` at time zero. So the hypotheses of `schrodinger_forced` can be met, with any `H`. -/
theorem schrodinger_solution {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℂ A]
    [StarModule ℂ A] [ContinuousStar A] [CompleteSpace A] (H : A) (hH : star H = H) :
    (∀ s t : ℝ, NormedSpace.exp ((s + t) • (-(Complex.I • H)))
        = NormedSpace.exp (s • (-(Complex.I • H))) * NormedSpace.exp (t • (-(Complex.I • H)))) ∧
    (∀ t : ℝ, star (NormedSpace.exp (t • (-(Complex.I • H))))
        * NormedSpace.exp (t • (-(Complex.I • H))) = 1) ∧
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • (-(Complex.I • H)))) (-(Complex.I • H)) 0 := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hstarX : star (-(Complex.I • H)) = -(-(Complex.I • H)) := by
    rw [star_neg, star_smul, hH]
    simp
  refine ⟨fun s t => ?_, fun t => ?_, ?_⟩
  · rw [add_smul]
    exact NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left s).smul_right t)
  · rw [NormedSpace.star_exp, star_smul, hstarX, star_trivial, smul_neg,
      ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_left, neg_add_cancel,
      NormedSpace.exp_zero]
  · have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-(Complex.I • H)) (0 : ℝ)
    rw [zero_smul, NormedSpace.exp_zero, mul_one] at h
    exact h

end

end Theory.Qubit
