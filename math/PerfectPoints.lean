import math.EntangledCore

/-!
# Fifteen points of the plane that no conic and cubic cover

The points belong to the solutions `(n,v)` of `n³ - 23n² + 36n - 10 = 0`, `v⁵ = fifth n`, and are
`point (n,v)`. `exists_points`: a conic and a cubic that together vanish at all of them cannot both
be nonzero.

The proof reduces modulo a place of `ℂ` over 7001 at which `i` becomes 1198. The residues of the
points are `seeds`, every residue lifts (`lift_root`), and the statement for the residues is the
finite check `chk` of `EntangledCheck`, evaluated by the Lean kernel (`seeds_check`).
-/

namespace Theory.BellSigns.Perfect
open Finset Entangled Polynomial

/-! ## A place of the complex numbers -/

theorem toComplex_shift : GaussianInt.toComplex ⟨-1198,1⟩ = Complex.I - 1198 := by
  rw [GaussianInt.toComplex_def]; push_cast; ring

/-- A valuation ring of `ℂ` with residue characteristic 7001 in which `i` reduces to 1198. -/
theorem exists_place_i : ∃ O : ValuationSubring ℂ,
    (7001:ℂ) ∈ O.nonunits ∧ Complex.I - 1198 ∈ O.nonunits := by
  let A : Subring ℂ := GaussianInt.toComplex.range
  let x : A := ⟨7001,⟨7001,map_ofNat _ _⟩⟩
  let y : A := ⟨Complex.I - 1198,⟨⟨-1198,1⟩,toComplex_shift⟩⟩
  have hI : Ideal.span {x,y} ≠ ⊤ := by
    intro h
    obtain ⟨⟨_,a,rfl⟩,⟨_,b,rfl⟩,e⟩ := Ideal.mem_span_pair.mp ((Ideal.eq_top_iff_one _).mp h)
    have e' : GaussianInt.toComplex (a * 7001 + b * ⟨-1198,1⟩) = GaussianInt.toComplex 1 := by
      have := congrArg Subtype.val e
      rw [map_add,map_mul,map_mul,toComplex_shift,map_one,map_ofNat]
      simpa [x,y] using this
    have e'' := GaussianInt.toComplex_injective e'
    have r := congrArg Zsqrtd.re e''
    have i := congrArg Zsqrtd.im e''
    simp [Zsqrtd.re_mul,Zsqrtd.im_mul] at r i
    omega
  obtain ⟨O,-,h⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  exact ⟨O,h ⟨x,Ideal.subset_span (by simp),rfl⟩,h ⟨y,Ideal.subset_span (by simp),rfl⟩⟩

/-- A root modulo the maximal ideal of a monic complex polynomial lifts to a root. -/
theorem lift_root (O : ValuationSubring ℂ) {f : ℂ[X]} (hf : f.Monic) (r : O)
    (h : O.valuation (f.eval (r:ℂ)) < 1) :
    ∃ α : O, f.eval (α:ℂ) = 0 ∧ IsLocalRing.residue O α = IsLocalRing.residue O r := by
  have e : f.eval (r:ℂ) = (f.roots.map fun α => (r:ℂ) - α).prod := by
    conv_lhs => rw [(IsAlgClosed.splits f).eq_prod_roots_of_monic hf]
    rw [Polynomial.eval_multiset_prod,Multiset.map_map]
    simp
  obtain ⟨α,hα,hr⟩ : ∃ α ∈ f.roots, O.valuation ((r:ℂ) - α) < 1 := by
    by_contra q
    push Not at q
    rw [e,map_multiset_prod,Multiset.map_map] at h
    refine absurd h (not_lt.mpr (Multiset.one_le_prod_of_one_le ?_))
    intro b hb
    obtain ⟨α,hα,rfl⟩ := Multiset.mem_map.mp hb
    exact q α hα
  have m : α ∈ O := by
    have : (r:ℂ) - α ∈ O := (O.valuation_le_one_iff _).mp hr.le
    simpa using sub_mem r.2 this
  refine ⟨⟨α,m⟩,(Polynomial.mem_roots'.mp hα).2,?_⟩
  rw [← sub_eq_zero,← map_sub,IsLocalRing.residue_eq_zero_iff,O.valuation_lt_one_iff,
    ← Valuation.map_neg]
  simpa using hr

/-! ## The points -/

/-- Residues of the fifteen points: `(n,v)` with `n³ - 23n² + 36n - 10 = 0` and `v⁵ = fifth n`. -/
def seeds : List (ℕ × ℕ) := [(1349,655),(1349,2647),(1349,3045),(1349,3200),(1349,4455),(2566,727),(2566,2628),
  (2566,2807),(2566,2857),(2566,4983),(3109,166),(3109,4071),(3109,4818),(3109,5635),(3109,6313)]
def spot (x : ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (2*x.2 % 7001,(x.1+x.2^2) % 7001,1198*(x.2^2+(7001-x.1)) % 7001)

set_option maxRecDepth 100000 in
theorem seeds_check : chk 15 (rows2 (seeds.map spot)) (rows3 (seeds.map spot)) = true := by
  decide +kernel

theorem seeds_poly : ∀ x ∈ seeds, 0 < x.2 ∧ x.2 < 7001 ∧ x.1 < 7001 ∧
    (7001:ℤ) ∣ (x.1:ℤ)^3 - 23*x.1^2 + 36*x.1 - 10 ∧
    (7001:ℤ) ∣ (x.2:ℤ)^5 - (-1203*x.1^2 + 3604*x.1 - 3 - 1198) := by decide +kernel

/-- The fifth power of the last coordinate. -/
noncomputable def fifth (n : ℂ) : ℂ :=
  (-5-Complex.I)*n^2 + (10+3*Complex.I)*n - 3 - Complex.I
/-- The point of the plane that belongs to `(n,v)`. -/
noncomputable def point (x : ℂ × ℂ) : Fin 3 → ℂ :=
  ![2*x.2,x.1+x.2^2,Complex.I*(x.2^2-x.1)]

/-- Fifteen points `(n,v)` such that no conic and cubic, both nonzero, cover their images. -/
theorem exists_points : ∃ P : Fin 15 → ℂ × ℂ,
    (∀ j, (P j).2 ≠ 0 ∧ (P j).1^3 - 23*(P j).1^2 + 36*(P j).1 - 10 = 0 ∧
      (P j).2^5 = fifth (P j).1) ∧
    ∀ (a : Fin 6 → ℂ) (b : Fin 10 → ℂ),
      (∀ j, (∑ i, a i * mon2 (point (P j)) i) * (∑ i, b i * mon3 (point (P j)) i) = 0) →
        a = 0 ∨ b = 0 := by
  classical
  obtain ⟨O,hO,hi⟩ := exists_place_i
  let π := IsLocalRing.residue O
  have p0 : π 7001 = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff]
    exact (O.mem_nonunits_iff_exists_mem_maximalIdeal.mp hO).2
  have pz (n : ℤ) (q : (7001:ℤ) ∣ n) : π (n:O) = 0 := by
    obtain ⟨m,rfl⟩ := q
    push_cast
    rw [map_mul,p0,zero_mul]
  have vz (z : O) (h : π z = 0) : O.valuation (z:ℂ) < 1 :=
    (O.valuation_lt_one_iff z).mp ((IsLocalRing.residue_eq_zero_iff z).mp h)
  have mI : Complex.I ∈ O := by
    obtain ⟨m,-⟩ := O.mem_nonunits_iff_exists_mem_maximalIdeal.mp hi
    have := O.add_mem _ _ m (natCast_mem O 1198)
    simpa using this
  let i : O := ⟨Complex.I,mI⟩
  have pi : π i = 1198 := by
    obtain ⟨m,h⟩ := O.mem_nonunits_iff_exists_mem_maximalIdeal.mp hi
    have := (IsLocalRing.residue_eq_zero_iff _).mpr h
    have e : (⟨Complex.I - 1198,m⟩ : O) = i - 1198 := rfl
    rw [e,map_sub,sub_eq_zero] at this
    rw [show π i = _ from this]; exact map_ofNat π 1198
  have ch : CharP (IsLocalRing.ResidueField O) 7001 :=
    (CharP.charP_iff_prime_eq_zero (by norm_num)).mpr
      (by exact_mod_cast (map_ofNat π 7001).symm.trans p0)
  -- lift the points
  have pick (x : ℕ × ℕ) (hx : x ∈ seeds) : ∃ y : O × O,
      ((y.1:ℂ)^3 - 23*(y.1:ℂ)^2 + 36*(y.1:ℂ) - 10 = 0 ∧ (y.2:ℂ)^5 = fifth y.1) ∧
      π y.1 = x.1 ∧ π y.2 = x.2 := by
    obtain ⟨-,-,-,d,d'⟩ := seeds_poly x hx
    have m1 : (X^3 - 23*X^2 + 36*X - 10 : ℂ[X]).Monic := by monicity!
    obtain ⟨n,hn,rn⟩ := lift_root O m1 (x.1:O) (by
      have := vz _ (pz _ d)
      have e : (X^3 - 23*X^2 + 36*X - 10 : ℂ[X]).eval ((x.1:O):ℂ) =
          ((((x.1:ℤ)^3 - 23*x.1^2 + 36*x.1 - 10 : ℤ) : O) : ℂ) := by simp; rfl
      rwa [e])
    have m2 : (Polynomial.X^5 - Polynomial.C (fifth n) : ℂ[X]).Monic := by
      exact Polynomial.monic_X_pow_sub_C _ (by norm_num)
    obtain ⟨v,hv,rv⟩ := lift_root O m2 (x.2:O) (by
      have e0 : π ((x.2:O)^5 - ((-5-i)*n^2 + (10+3*i)*n - 3 - i)) = 0 := by
        have := pz _ d'
        push_cast at this
        simp only [map_sub,map_add,map_mul,map_pow,map_neg,map_natCast,map_ofNat] at this ⊢
        rw [show π i = _ from pi,show π n = _ from rn]
        simp only [map_natCast]
        linear_combination this
      have e : (X^5 - C (fifth n) : ℂ[X]).eval ((x.2:O):ℂ) =
          (((x.2:O)^5 - ((-5-i)*n^2 + (10+3*i)*n - 3 - i) : O) : ℂ) := by simp [fifth]; rfl
      rw [e]; exact vz _ e0)
    refine ⟨(n,v),⟨by simpa using hn,?_⟩,by simpa using rn,by simpa using rv⟩
    simpa [sub_eq_zero] using hv
  have len : seeds.length = 15 := rfl
  choose! y hy r1 r2 using pick
  let Y (j : Fin 15) : O × O := y (seeds[j.1]'(by rw [len]; exact j.2))
  have hY (j : Fin 15) := hy _ (List.getElem_mem (l := seeds) (by rw [len]; exact j.2) (n := j.1))
  have R1 (j : Fin 15) := r1 _ (List.getElem_mem (l := seeds) (by rw [len]; exact j.2) (n := j.1))
  have R2 (j : Fin 15) := r2 _ (List.getElem_mem (l := seeds) (by rw [len]; exact j.2) (n := j.1))
  have S2 (j : Fin 15) := seeds_poly _ (List.getElem_mem (l := seeds) (by rw [len]; exact j.2) (n := j.1))
  refine ⟨fun j => ((Y j).1,(Y j).2),fun j => ⟨fun e => ?_,hY j⟩,fun a b h => ?_⟩
  · have e' : (Y j).2 = 0 := Subtype.ext e
    have := R2 j
    rw [show y _ = Y j from rfl,e',map_zero] at this
    have := (CharP.cast_eq_zero_iff (IsLocalRing.ResidueField O) 7001 _).mp this.symm
    have := Nat.le_of_dvd (S2 j).1 this
    have := (S2 j).2.1
    omega
  · by_contra hab
    push Not at hab
    obtain ⟨c,hc,u,hu,i0,hi0⟩ := primitive O a hab.1
    obtain ⟨d,hd,w,hw,j0,hj0⟩ := primitive O b hab.2
    let Z (j : Fin 15) : Fin 3 → O :=
      ![2*(Y j).2,(Y j).1+(Y j).2^2,i*((Y j).2^2-(Y j).1)]
    have eZ (j) : point ((Y j).1,(Y j).2) = fun k => (Z j k : ℂ) := by
      ext k; fin_cases k <;> rfl
    have m2 (j k) : mon2 (point ((Y j).1,(Y j).2)) k = ((mon2 (Z j) k : O) : ℂ) := by
      rw [eZ]; exact (map_mon2 O.subtype (Z j) k).symm
    have m3 (j k) : mon3 (point ((Y j).1,(Y j).2)) k = ((mon3 (Z j) k : O) : ℂ) := by
      rw [eZ]; exact (map_mon3 O.subtype (Z j) k).symm
    have zero (j) : (∑ k, u k * mon2 (Z j) k) * (∑ k, w k * mon3 (Z j) k) = 0 := by
      have e := h j
      simp only [m2,m3,hu,hw,mul_assoc,← mul_sum] at e
      rw [mul_eq_zero,mul_eq_zero,mul_eq_zero] at e
      refine Subtype.ext ?_
      push_cast
      rcases e with e | e | e | e
      · exact absurd e hc
      · rw [e,zero_mul]
      · exact absurd e hd
      · rw [e,mul_zero]
    have rZ (j : Fin 15) : (fun k => π (Z j k)) =
        cst (spot (seeds[j.1]'(by rw [len]; exact j.2))) := by
      have q1 : π (Y j).1 = _ := R1 j
      have q2 : π (Y j).2 = _ := R2 j
      have s := (S2 j).2.2.1.le
      generalize seeds[j.1]'(by rw [len]; exact j.2) = x at q1 q2 s
      have q : ((7001:ℕ) : IsLocalRing.ResidueField O) = 0 := CharP.cast_eq_zero _ _
      ext k
      fin_cases k
      · change π (2*(Y j).2) = ((2*x.2 % 7001 : ℕ) : IsLocalRing.ResidueField O)
        rw [cast_mod,map_mul,q2,map_ofNat]; push_cast; rfl
      · change π ((Y j).1+(Y j).2^2) = (((x.1+x.2^2) % 7001 : ℕ) : IsLocalRing.ResidueField O)
        rw [cast_mod,map_add,map_pow,q1,q2]; push_cast; rfl
      · change π (i*((Y j).2^2-(Y j).1)) =
          ((1198*(x.2^2+(7001-x.1)) % 7001 : ℕ) : IsLocalRing.ResidueField O)
        rw [cast_mod,map_mul,map_sub,map_pow,q1,q2,pi,Nat.cast_mul,Nat.cast_add,Nat.cast_sub s,q]
        push_cast; ring
    have la (P : List (ℕ × ℕ × ℕ)) : ∀ r ∈ rows2 P, r.length = P.length := by
      intro r hr; obtain ⟨i,-,rfl⟩ := List.mem_map.mp hr; simp
    have lb (P : List (ℕ × ℕ × ℕ)) : ∀ r ∈ rows3 P, r.length = P.length := by
      intro r hr; obtain ⟨i,-,rfl⟩ := List.mem_map.mp hr; simp
    have fin (n : ℕ) (c : Fin n → IsLocalRing.ResidueField O) (q : ∀ x ∈ List.ofFn c, x = 0) :
        c = 0 := funext fun i => q _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    rcases chk_sound (κ := IsLocalRing.ResidueField O) 15 _ _ seeds_check
        (by simpa [len] using la (seeds.map spot)) (by simpa [len] using lb (seeds.map spot))
        (List.ofFn fun k => π (u k)) (List.ofFn fun k => π (w k)) (by simp [rows2])
        (by simp [rows3]) (fun j hj => by
          rw [val_rows2 _ _ _ (by simpa [len] using hj),val_rows3 _ _ _ (by simpa [len] using hj),
            List.getElem_map,← rZ ⟨j,hj⟩]
          have := congrArg π (zero ⟨j,hj⟩)
          rw [map_zero,map_mul,map_sum,map_sum] at this
          simpa only [map_mul,map_mon2,map_mon3] using this) with q | q
    · have := congrFun (fin _ _ q) i0
      simp [hi0] at this
    · have := congrFun (fin _ _ q) j0
      simp [hj0] at this

end Theory.BellSigns.Perfect
