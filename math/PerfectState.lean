import math.BellActivation
import math.OpenUndetected
import math.PerfectKernel
import math.PerfectPencil
import math.PerfectPoints

/-!
# Undetected states that are many-copy Bell nonlocal

* `certain_state`: a state on `6 × 10` with positive partial transpose that Theorem A does not
  detect on any number of copies, while finitely many copies win a finite game with certainty that
  no classical strategy always wins;
* `open_set`: an open set of states of full rank, with positive definite partial transpose, that
  Theorem A does not detect and that are many-copy Bell nonlocal.
-/

namespace Theory.BellSigns.Perfect
open Finset Matrix UnsolvedTargets Theory.BellSigns.Composition Entangled
open scoped Kronecker ComplexOrder MatrixOrder Topology
noncomputable section

/-! ## The kernel -/

theorem cast5 : GaussianInt.toComplex 5 = 5 := map_ofNat _ 5
theorem cast6 : GaussianInt.toComplex 6 = 6 := map_ofNat _ 6

/-- At each of the fifteen points the pencil has a kernel vector. -/
theorem pencil_kernel {n v : ℂ} (h0 : v ≠ 0) (hn : n^3 - 23*n^2 + 36*n - 10 = 0)
    (hv : v^5 = fifth n) : ∃ z : Fin 5 → ℂ, z ≠ 0 ∧ at_ (point (n,v)) *ᵥ z = 0 := by
  have n0 : n ≠ 0 := by rintro rfl; norm_num at hn
  have hI := Complex.I_sq
  unfold fifth at hv
  refine ⟨![-(3-Complex.I)*n^2*v^2,10*n^2*v,-(n^2)*(10-(3-Complex.I)*n),
    -(v^4)*(8-6*Complex.I-(3-Complex.I)*n),2*(4-3*Complex.I)*n*v^3],fun e => ?_,?_⟩
  · have := congrFun e 1
    simp [n0,h0] at this
  · have e : at_ (point (n,v)) = !![
        n+v^2+Complex.I*(v^2-n)*Complex.I,2*v,n+v^2-Complex.I*(v^2-n)*Complex.I,0,0;
        n+v^2-Complex.I*(v^2-n)*Complex.I,0,0,n+v^2+Complex.I*(v^2-n)*Complex.I,2*v;
        0,n+v^2+Complex.I*(v^2-n)*Complex.I,2*v,n+v^2-Complex.I*(v^2-n)*Complex.I,0;
        0,0,n+v^2+Complex.I*(v^2-n)*Complex.I,2*v,n+v^2-Complex.I*(v^2-n)*Complex.I;
        12*v,n+v^2-Complex.I*(v^2-n)*Complex.I,0,0,n+v^2+Complex.I*(v^2-n)*Complex.I;
        0,(n+v^2)*(-4+3*Complex.I)+Complex.I*(v^2-n)*(3+4*Complex.I),0,0,
          (n+v^2)*5+Complex.I*(v^2-n)*(5*Complex.I)] := by
      ext r s
      fin_cases r <;> fin_cases s <;>
        simp [at_,pen,penz,point,Fin.sum_univ_three,GaussianInt.toComplex_def',cast5,cast6] <;> ring
    rw [e]
    set I := Complex.I
    ext r
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_five]
    fin_cases r <;> simp [-mul_eq_zero]
    · linear_combination (-n^4*I + 3*n^4 - 10*n^3 + n^2*v^4*I - 3*n^2*v^4 + 10*n^2*v^2)*hI
    · linear_combination (n^3*v^2*I - 3*n^3*v^2 - n*v^6*I + 3*n*v^6 - 6*n*v^4*I + 8*n*v^4 +
        6*v^6*I - 8*v^6)*hI
    · linear_combination (-2*v*(3-I))*hn + (-2*v*(8-6*I-(3-I)*n))*hv + (-8*n^3*v - n^2*v^4*I +
        3*n^2*v^4 + 10*n^2*v^3 - 18*n^2*v + n*v^6*I - 3*n*v^6 + 6*n*v^4*I - 8*n*v^4 + 38*n*v -
        6*v^6*I + 8*v^6 - 12*v)*hI
    · linear_combination (2*(3-I)*(n-1))*hn + (2*((11-7*I)*n-8+6*I))*hv + (n^4*I - 3*n^4 -
        n^3*v^2*I + 3*n^3*v^2 + 24*n^3 - 6*n^2*v^3*I + 8*n^2*v^3 - 10*n^2*v^2 - 54*n^2 +
        6*n*v^5*I - 8*n*v^5 + 50*n - 12)*hI
    · linear_combination (10*n^3*v + 6*n^2*v^3*I - 18*n^2*v^3 - 6*n*v^5*I + 8*n*v^5)*hI
    · linear_combination (-40*n^3*v + 30*n^2*v^3*I - 30*n*v^5*I + 40*n*v^5)*hI

theorem sample_det : (!![0,1,0,0,0; 0,0,0,0,1; 0,0,1,0,0; 0,0,0,1,0; 6,0,0,0,0] :
    Matrix (Fin 5) (Fin 5) ℂ).det ≠ 0 := by
  intro t
  obtain ⟨z,hz,hm⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr t
  refine hz (funext fun i => ?_)
  have q (r) := congrFun hm r
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_five] at q
  have q0 := q 0; have q1 := q 1; have q2 := q 2; have q3 := q 3; have q4 := q 4
  simp at q0 q1 q2 q3 q4
  fin_cases i <;> simp [q0,q1,q2,q3,q4]

theorem link_ne_zero : link opX opY ≠ 0 := by
  intro h
  rw [link_gram] at h
  have d := congrFun (congrFun h (0,0)) (0,0)
  have e : ((∑ r, ((wgs r.1 * wgs r.2 : ℕ):ℝ) * ‖tie r (0,0)‖^2 : ℝ) : ℂ) = 0 := by
    rw [← show gram (fun r : (Fin 2 → Fin 6) × (Fin 3 → Fin 6) => wgs r.1 * wgs r.2) tie (0,0) (0,0)
      = 0 from d]
    simp only [gram]
    push_cast
    refine sum_congr rfl fun r _ => ?_
    rw [mul_assoc,mul_assoc,Complex.star_def,Complex.conj_mul']
    ring
  have z := (sum_eq_zero_iff_of_nonneg fun r _ => by positivity).mp (Complex.ofReal_eq_zero.mp e)
    (![0,1],![2,3,4]) (mem_univ _)
  have w : wgs ![(0:Fin 6),1] * wgs ![(2:Fin 6),3,4] ≠ 0 := by decide
  have t0 : tie (![0,1],![2,3,4]) (0,0) = 0 := by
    simpa [w] using (mul_eq_zero.mp z).resolve_left (by exact_mod_cast w)
  have t := tie_eval ![1,0,0] ![1,0,0] (![0,1],![2,3,4])
  have l : ∑ a, ∑ b, mon2 (![1,0,0] : Fin 3 → ℂ) a * mon3 (![1,0,0] : Fin 3 → ℂ) b *
      tie (![0,1],![2,3,4]) (a,b) = 0 := by
    refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · rw [ha,hb,t0,mul_zero]
      · have : mon3 (![1,0,0] : Fin 3 → ℂ) b = 0 := by
          fin_cases b <;> first | exact absurd rfl hb | simp [mon3]
        rw [this]; simp
    · have : mon2 (![1,0,0] : Fin 3 → ℂ) a = 0 := by
        fin_cases a <;> first | exact absurd rfl ha | simp [mon2]
      rw [this]; simp
  rw [l] at t
  have m : (Matrix.of fun t s => at_ (Fin.append (fun _ : Fin 2 => (![1,0,0] : Fin 3 → ℂ))
      (fun _ : Fin 3 => ![1,0,0]) t) (Fin.append ![0,1] ![2,3,4] t) s) =
      !![0,1,0,0,0; 0,0,0,0,1; 0,0,1,0,0; 0,0,0,1,0; (6:ℂ),0,0,0,0] := by
    ext t s
    fin_cases t <;> fin_cases s <;>
      simp [at_,pen,penz,Fin.sum_univ_three,Fin.append,Fin.addCases,cast6]
  rw [m] at t
  exact sample_det t.symm

theorem link_smul (c : ℂ) : link (c • opX) opY = c • link opX opY := by
  ext x y; simp [link,mul_sum,mul_assoc]

/-- The normalization of the join wins a finite game with certainty. -/
theorem exists_state : ∃ c : ℝ, 0 < c ∧ let ρ := (c:ℂ) • link opX opY
    density ρ ∧ ¬ Locc.Separable ρ ∧ Wins ρ := by
  have hp : (link opX opY).PosSemidef := link_psd opX_ppt.1 opY_ppt.1
  have t := Theory.BellSigns.trace_positive hp link_ne_zero
  have r := Theory.BellSigns.trace_real hp
  have hd : density ((((link opX opY).trace.re⁻¹ : ℝ) : ℂ) • link opX opY) := by
    refine ⟨hp.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr t.le)),?_⟩
    rw [Matrix.trace_smul,smul_eq_mul]
    nth_rewrite 2 [r]
    rw [← Complex.ofReal_mul,inv_mul_cancel₀ t.ne',Complex.ofReal_one]
  obtain ⟨P,hP,hc⟩ := exists_points
  have k (j) : ((((link opX opY).trace.re⁻¹ : ℝ) : ℂ) • link opX opY) *ᵥ
      (fun x => mon2 (point (P j)) x.1 * mon3 (point (P j)) x.2) = 0 := by
    obtain ⟨z,hz,h⟩ := pencil_kernel (hP j).1 (hP j).2.1 (hP j).2.2
    rw [Matrix.smul_mulVec,link_kernel hz h,smul_zero]
  exact ⟨_,inv_pos.mpr t,hd,entangled_of_kernel hd _ _ k hc,wins_of_kernel hd _ _ k hc⟩

/-- **A state that Theorem A never detects and that wins a finite game with certainty.** -/
theorem certain_state : ∃ ρ : Mat (Fin 6 × Fin 10), density ρ ∧ (partialB ρ).PosSemidef ∧
    ¬ Locc.Separable ρ ∧ ¬ Gain ρ ∧ Wins ρ := by
  obtain ⟨c,hc,hd,hs,hw⟩ := exists_state
  have hX := smul_ppt opX_ppt hc.le
  refine ⟨_,hd,?_,hs,?_,hw⟩
  · rw [← link_smul,partialB_link]
    exact link_psd hX.1 opY_ppt.2
  · rw [← link_smul]
    exact not_gain hX opY_ppt

/-- **An open set of undetected states that are many-copy Bell nonlocal.** Every state in it has
full rank and a positive definite partial transpose. -/
theorem open_set : ∃ U : Set (Mat (Fin 6 × Fin 10)), IsOpen U ∧ (∃ ρ ∈ U, density ρ) ∧
    ∀ ρ ∈ U, density ρ → ρ.PosDef ∧ (partialB ρ).PosDef ∧ ¬ Locc.Separable ρ ∧ ¬ Gain ρ ∧
      Conclusion ρ := by
  obtain ⟨c,hc,hd,hs,hw⟩ := exists_state
  set ρ := (c:ℂ) • link opX opY with hρ
  have hh : ρ ∉ convexHull ℝ (atoms (Fin 6) (Fin 10)) := fun h =>
    hs ((separable_iff_hull hd.2).mpr h)
  have n1 : ∀ᶠ σ in 𝓝 ρ, Conclusion σ ∧ σ ∉ convexHull ℝ (atoms (Fin 6) (Fin 10)) :=
    hw.near.and ((compact_products (Fin 6) (Fin 10)).isClosed.isOpen_compl.eventually_mem hh)
  have cw : Continuous (whiten ρ) := by unfold whiten; fun_prop
  have n2 : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ σ in 𝓝 (whiten ρ s),
      Conclusion σ ∧ σ ∉ convexHull ℝ (atoms (Fin 6) (Fin 10)) := by
    have t := cw.tendsto 0
    rw [whiten_zero] at t
    exact (t.eventually n1.eventually_nhds).filter_mono nhdsWithin_le_nhds
  have n3 : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), s < 1 :=
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num) : ∀ᶠ s : ℝ in 𝓝 0, s < 1).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨s,h2,h1,h0⟩ := (n2.and (n3.and self_mem_nhdsWithin)).exists
  replace h0 : 0 < s := h0
  have w : whiten ρ s = link (((((1-s)*c : ℝ)) : ℂ) • opX) opY +
      ((s*(Fintype.card (Fin 6 × Fin 10) : ℝ)⁻¹ : ℝ) : ℂ) • 1 := by
    rw [whiten,hρ,link_smul]
    ext i j
    simp only [Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
    push_cast
    ring
  have h3 := open_undetected (smul_ppt opX_ppt (mul_nonneg (sub_nonneg.mpr h1.le) hc.le)) opY_ppt
    (show 0 < s*(Fintype.card (Fin 6 × Fin 10) : ℝ)⁻¹ by positivity)
  rw [← w] at h3
  obtain ⟨U,hU,hO,hm⟩ := mem_nhds_iff.mp (h2.and h3)
  obtain ⟨p,t⟩ := whiten_density hd.1 hd.2 h0 h1
  refine ⟨U,hO,⟨_,hm,p.posSemidef,t⟩,fun σ hσ dσ => ?_⟩
  obtain ⟨⟨a,b⟩,e⟩ := hU hσ
  obtain ⟨e1,e2,e3⟩ := e dσ.1.isHermitian
  exact ⟨e1,e2,fun h => b ((separable_iff_hull dσ.2).mp h),e3,a⟩

end
end Theory.BellSigns.Perfect
