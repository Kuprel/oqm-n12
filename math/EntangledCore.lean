import math.EntangledCheck

/-!
# An entangled composition, part 2: the arithmetic core

`core`: if a complex conic times a complex cubic is a combination of six given integer forms of
degree five, and the conic is not zero at `(1,0,0)`, then the cubic is zero. The assumptions on the
six forms are that they vanish at four points at infinity, that they vanish modulo 7001 at the
eleven points of `EntangledCheck`, and that six integer points separate them modulo 7001.

The proof takes a valuation ring of `ℂ` in which 7001 is not a unit, makes the two forms integral
with an entry equal to one, and reduces to the residue field.
-/

namespace Theory.BellSigns.Entangled
open Finset

/-- A valuation ring of `ℂ` in which 7001 is not a unit. -/
theorem exists_place : ∃ O : ValuationSubring ℂ, (7001:ℂ) ∈ O.nonunits := by
  let A : Subring ℂ := (Int.castRingHom ℂ).range
  let x : A := ⟨7001,⟨7001,by simp⟩⟩
  have hI : Ideal.span {x} ≠ ⊤ := by
    intro h
    obtain ⟨⟨_,n,rfl⟩,e⟩ := Ideal.mem_span_singleton'.mp ((Ideal.eq_top_iff_one _).mp h)
    have e' : ((n * 7001 : ℤ) : ℂ) = ((1:ℤ):ℂ) := by
      have := congrArg Subtype.val e
      simpa [x] using this
    have := Int.cast_injective e'
    omega
  obtain ⟨O,-,h⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  exact ⟨O,h ⟨x,Ideal.mem_span_singleton_self x,rfl⟩⟩

/-- Rescale a nonzero vector to be integral with an entry equal to one. -/
theorem primitive (O : ValuationSubring ℂ) {n : ℕ} (v : Fin n → ℂ) (h : v ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ u : Fin n → O, (∀ i, v i = c * u i) ∧ ∃ i, u i = 1 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  obtain ⟨i,-,hi⟩ := exists_max_image univ (fun i => O.valuation (v i)) ⟨j,mem_univ j⟩
  have hv : v i ≠ 0 := by
    intro e
    have := hi j (mem_univ j)
    rw [e,map_zero,le_zero_iff,map_eq_zero] at this
    exact hj this
  refine ⟨v i,hv,fun k => ⟨v k / v i,?_⟩,fun k => (mul_div_cancel₀ _ hv).symm,i,?_⟩
  · rw [← O.valuation_le_one_iff,map_div₀]
    exact div_le_one_of_le₀ (hi k (mem_univ k)) zero_le
  · exact Subtype.ext (div_self hv)

section
variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
theorem map_mon2 (x : Fin 3 → R) (i : Fin 6) : f (mon2 x i) = mon2 (fun j => f (x j)) i := by
  fin_cases i <;> simp [mon2]
theorem map_mon3 (x : Fin 3 → R) (i : Fin 10) : f (mon3 x i) = mon3 (fun j => f (x j)) i := by
  fin_cases i <;> simp [mon3]
end

/-- Integer points at infinity. -/
def far : Fin 4 → Fin 3 → ℤ := ![![0,1,0],![1,0,0],![1,-1,0],![1,1,0]]
/-- Six points that separate the maximal minors mod 7001. -/
def six : Fin 6 → Fin 3 → ℤ :=
  ![![0,0,1],![-1,0,1],![0,-1,1],![0,1,1],![1,0,1],![-2,0,1]]

/-- The arithmetic core. `g` stands for the six maximal minors. If a conic times a cubic is a
combination of them, and the conic does not vanish at `(1,0,0)`, then the cubic is zero. -/
theorem core (g : (Fin 3 → ℤ) → Fin 6 → ℤ) (hfar : ∀ j s, g (far j) s = 0)
    (hpts : ∀ x ∈ pts, ∀ s, (7001:ℤ) ∣ g ![(x.1:ℤ),x.2.1,x.2.2] s)
    (L : Fin 6 → Fin 6 → ℤ)
    (hsix : ∀ i s, (7001:ℤ) ∣ ∑ j, L i j * g (six j) s - if i = s then 1 else 0)
    (a : Fin 6 → ℂ) (b : Fin 10 → ℂ) (t : Fin 6 → ℂ)
    (h : ∀ x : Fin 3 → ℤ, (∑ i, a i * mon2 (fun j => (x j:ℂ)) i) *
      (∑ i, b i * mon3 (fun j => (x j:ℂ)) i) = ∑ s, t s * (g x s:ℂ)) (ha : a 0 ≠ 0) : b = 0 := by
  classical
  by_contra hb
  obtain ⟨O,hO⟩ := exists_place
  obtain ⟨c,hc,u,hu,i0,hi0⟩ := primitive O a (fun e => ha (by simp [e]))
  obtain ⟨d,hd,v,hv,j0,hj0⟩ := primitive O b hb
  let A (x : Fin 3 → ℤ) : O := ∑ i, u i * mon2 (fun j => (x j:O)) i
  let B (x : Fin 3 → ℤ) : O := ∑ i, v i * mon3 (fun j => (x j:O)) i
  let π := IsLocalRing.residue O
  have p0 : π 7001 = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff]
    exact (O.mem_nonunits_iff_exists_mem_maximalIdeal.mp hO).2
  have pz (n : ℤ) (q : (7001:ℤ) ∣ n) : π (n:O) = 0 := by
    obtain ⟨m,rfl⟩ := q
    push_cast
    rw [map_mul,p0,zero_mul]
  have eA (x) : ∑ i, a i * mon2 (fun j => (x j:ℂ)) i = c * (A x:ℂ) := by
    simp only [A,AddSubmonoidClass.coe_finsetSum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have := map_mon2 O.subtype (fun j => (x j:O)) i
    simp only [ValuationSubring.coe_subtype,MulMemClass.coe_mul] at this ⊢
    rw [this,hu]
    simp [mul_assoc]
  have eB (x) : ∑ i, b i * mon3 (fun j => (x j:ℂ)) i = d * (B x:ℂ) := by
    simp only [B,AddSubmonoidClass.coe_finsetSum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have := map_mon3 O.subtype (fun j => (x j:O)) i
    simp only [ValuationSubring.coe_subtype,MulMemClass.coe_mul] at this ⊢
    rw [this,hv]
    simp [mul_assoc]
  -- integral coefficients
  obtain ⟨w,hw⟩ : ∃ w : Fin 6 → O, ∀ x, A x * B x = ∑ s, w s * (g x s:O) := by
    by_cases ht : t = 0
    · refine ⟨0,fun x => Subtype.ext ?_⟩
      have := h x
      rw [eA,eB,ht] at this
      simpa [hc,hd] using this
    · obtain ⟨e,he,z,hz,k,hk⟩ := primitive O t ht
      have rel (x) : (c*d) * ((A x:ℂ) * B x) = e * ∑ s, (z s:ℂ) * (g x s:ℂ) := by
        have := h x
        rw [eA,eB] at this
        rw [mul_sum]
        simp only [hz,mul_assoc] at this ⊢
        linear_combination this
      by_cases q : e / (c*d) ∈ O
      · refine ⟨fun s => ⟨_,q⟩ * z s,fun x => Subtype.ext ?_⟩
        have := rel x
        simp only [MulMemClass.coe_mul,AddSubmonoidClass.coe_finsetSum,mul_assoc,← mul_sum]
        rw [div_mul_eq_mul_div,eq_div_iff (mul_ne_zero hc hd)]
        push_cast
        linear_combination this
      · exfalso
        have q' : (c*d)/e ∈ O := by
          have := (O.mem_or_inv_mem (e/(c*d))).resolve_left q
          rwa [inv_div] at this
        let y : O := ⟨_,q'⟩
        have y0 : π y = 0 := by
          rw [IsLocalRing.residue_eq_zero_iff,IsLocalRing.mem_maximalIdeal]
          intro hy
          obtain ⟨y',hy'⟩ := hy.exists_right_inv
          apply q
          have e1 : (c*d)/e * (y':ℂ) = 1 := congrArg Subtype.val hy'
          have : e/(c*d) = y' := by
            rw [div_eq_iff (mul_ne_zero hc hd)]
            field_simp at e1
            linear_combination -e1
          rw [this]; exact y'.2
        have rel' (x) : y * (A x * B x) = ∑ s, z s * (g x s:O) := by
          refine Subtype.ext ?_
          simp only [MulMemClass.coe_mul,AddSubmonoidClass.coe_finsetSum,y]
          rw [div_mul_eq_mul_div,rel x,mul_div_cancel_left₀ _ he]
          simp
        have z0 (x) : ∑ s, π (z s) * π (g x s:O) = 0 := by
          have := congrArg π (rel' x)
          rw [map_mul,y0,zero_mul,map_sum] at this
          simpa only [map_mul] using this.symm
        have : π (z k) = 0 := by
          have e1 : ∑ s, π (z s) * π ((∑ j, L k j * g (six j) s : ℤ):O) = 0 := by
            push_cast
            simp only [map_sum,map_mul,mul_sum]
            rw [sum_comm]
            refine sum_eq_zero fun j _ => ?_
            have := congrArg (π (L k j:O) * ·) (z0 (six j))
            simp only [mul_sum,mul_zero] at this
            rw [← this]
            exact sum_congr rfl fun s _ => by ring
          have e2 (s) : π ((∑ j, L k j * g (six j) s : ℤ):O) = if k = s then 1 else 0 := by
            have := pz _ (hsix k s)
            rw [Int.cast_sub,map_sub,sub_eq_zero] at this
            rw [this]; split_ifs <;> simp
          simp only [e2] at e1
          simpa using e1
        rw [hk,map_one] at this
        exact one_ne_zero this
  -- reduction
  have : CharP (IsLocalRing.ResidueField O) 7001 :=
    (CharP.charP_iff_prime_eq_zero (by norm_num)).mpr
      (by exact_mod_cast (map_ofNat π 7001).symm.trans p0)
  have rA (x) : π (A x) =
      ∑ i, π (u i) * mon2 (fun j => ((x j:ℤ):IsLocalRing.ResidueField O)) i := by
    simp only [A,map_sum,map_mul,map_mon2,map_intCast]
  have rB (x) : π (B x) =
      ∑ i, π (v i) * mon3 (fun j => ((x j:ℤ):IsLocalRing.ResidueField O)) i := by
    simp only [B,map_sum,map_mul,map_mon3,map_intCast]
  have zp : ∀ x ∈ pts, (∑ i, π (u i) * mon2 (cst x) i) * (∑ i, π (v i) * mon3 (cst x) i) = 0 := by
    intro x hx
    have e : (cst x : Fin 3 → IsLocalRing.ResidueField O) =
        fun j => (((![(x.1:ℤ),x.2.1,x.2.2] : Fin 3 → ℤ) j : ℤ) : IsLocalRing.ResidueField O) := by
      ext j; fin_cases j <;> simp [cst]
    rw [e,← rA,← rB,← map_mul,hw,map_sum]
    refine sum_eq_zero fun s _ => ?_
    rw [map_mul,pz _ (hpts x hx s),mul_zero]
  have ef (j) : (cst (ends j) : Fin 3 → IsLocalRing.ResidueField O) = fun i =>
      ((far j i:ℤ):IsLocalRing.ResidueField O) := by
    have q : (7001 : IsLocalRing.ResidueField O) = 0 := prime_zero
    ext i
    fin_cases j <;> fin_cases i <;> simp [cst,ends,far]
    linear_combination q
  have hf (j) : A (far j) = 0 ∨ B (far j) = 0 := by
    rw [← mul_eq_zero,hw]
    simp [hfar]
  have cA (j) (e : A (far j) = 0) : ∑ i, π (u i) * mon2 (cst (ends j)) i = 0 := by
    rw [ef,← rA,e,map_zero]
  have cB (j) (e : A (far j) ≠ 0) : ∑ i, π (v i) * mon3 (cst (ends j)) i = 0 := by
    rw [ef,← rB,(hf j).resolve_left e,map_zero]
  have u0 : u 0 ≠ 0 := by
    intro e; apply ha; rw [hu,e]; simp
  have A1 : A (far 1) ≠ 0 := by
    simpa [A,far,mon2,Fin.sum_univ_succ] using u0
  have done {S T : List (Fin 4)} (q : pattern S T = true) (hS : ∀ j ∈ S, A (far j) = 0)
      (hT : ∀ j ∈ T, A (far j) ≠ 0) : False := by
    rcases pattern_sound q (fun i => π (u i)) (fun i => π (v i)) (fun j hj => cA j (hS j hj))
      (fun j hj => cB j (hT j hj)) zp with e | e
    · have := congrFun e i0
      simp [hi0] at this
    · have := congrFun e j0
      simp [hj0] at this
  by_cases h0 : A (far 0) = 0 <;> by_cases h2 : A (far 2) = 0 <;> by_cases h3 : A (far 3) = 0
  · apply u0
    have : (2:O) * u 0 = 0 := by
      simp [A,far,mon2,Fin.sum_univ_succ] at h0 h2 h3
      linear_combination h2 + h3 - 2 * h0
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  · exact done pattern_02 (by simp [h0,h2]) (by simp [A1,h3])
  · exact done pattern_03 (by simp [h0,h3]) (by simp [A1,h2])
  · exact done pattern_0 (by simp [h0]) (by simp [A1,h2,h3])
  · exact done pattern_23 (by simp [h2,h3]) (by simp [A1,h0])
  · exact done pattern_2 (by simp [h2]) (by simp [A1,h0,h3])
  · exact done pattern_3 (by simp [h3]) (by simp [A1,h0,h2])
  · exact done pattern_none (by simp) (by simp [A1,h0,h2,h3])

end Theory.BellSigns.Entangled
