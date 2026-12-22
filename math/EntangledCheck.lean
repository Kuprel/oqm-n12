import Mathlib

/-!
# An entangled composition, part 1: the finite check

This file and the four files `EntangledCore`, `EntangledAlgebra`, `EntangledNumbers` and
`EntangledComposition` prove that some composition of two PPT maps is not entanglement breaking
(Section 9 of the note). This part is arithmetic modulo the prime 7001.

A conic and a cubic in the plane are given by their coefficients. At each of eleven points modulo
7001 one of the two is zero. In addition each vanishes at some prescribed points at infinity. The
check goes through every way to share out the eleven points and finds that the conic or the cubic
is zero.

* `chk` does the search by Gaussian elimination, one point at a time; `chk_sound` is its soundness;
* `pattern_sound` states the outcome over any field of characteristic 7001;
* `pattern_none`, ..., `pattern_23` are the seven runs, evaluated by the Lean kernel.
-/

namespace Theory.BellSigns.Entangled
open Finset

/-- Eliminate the first column of a list of rows mod 7001 and drop it. -/
def cut : List (List ℕ) → List (List ℕ)
  | [] => []
  | r :: rs =>
    if r.headD 0 % 7001 = 0 then r.tail :: cut rs
    else rs.map fun q => List.zipWith
      (fun a b => (r.headD 0 * b + (7001 - q.headD 0 % 7001) * a) % 7001) r.tail q.tail

/-- Every way to share out `n` columns empties one of the two lists of rows. -/
def chk : ℕ → List (List ℕ) → List (List ℕ) → Bool
  | _, [], _ => true
  | _, _ :: _, [] => true
  | 0, _ :: _, _ :: _ => false
  | n+1, a :: as, b :: bs =>
    chk n (cut (a :: as)) ((b :: bs).map List.tail) &&
      chk n ((a :: as).map List.tail) (cut (b :: bs))

section
variable {κ : Type*} [Field κ]

/-- Value of a combination of rows in column `j`. -/
def val : List κ → List (List ℕ) → ℕ → κ
  | c :: cs, r :: rs, j => c * (r.getD j 0 : ℕ) + val cs rs j
  | _, _, _ => 0

variable [CharP κ 7001]

theorem prime_zero : (7001:κ) = 0 := by exact_mod_cast CharP.cast_eq_zero κ 7001

theorem cast_zero_iff (n : ℕ) : ((n:ℕ):κ) = 0 ↔ n % 7001 = 0 := by
  rw [CharP.cast_eq_zero_iff κ 7001,Nat.dvd_iff_mod_eq_zero]

theorem cast_mod (n : ℕ) : ((n % 7001 : ℕ):κ) = n := by
  conv_rhs => rw [← Nat.mod_add_div n 7001]
  simp [prime_zero]

omit [CharP κ 7001] in
theorem val_tail (cs : List κ) (rs : List (List ℕ)) (j : ℕ) :
    val cs (rs.map List.tail) j = val cs rs (j+1) := by
  induction rs generalizing cs with
  | nil => cases cs <;> rfl
  | cons r rs ih =>
    cases cs with
    | nil => rfl
    | cons c cs => cases r <;> simp [val,ih]

theorem cut_length (n : ℕ) (rs : List (List ℕ)) (h : ∀ r ∈ rs, r.length = n+1) :
    ∀ r ∈ cut rs, r.length = n := by
  induction rs with
  | nil => simp [cut]
  | cons r rs ih =>
    have hr := h r (by simp)
    intro q hq
    unfold cut at hq
    split at hq
    · rcases List.mem_cons.mp hq with e | e
      · rw [e]; simp [hr]
      · exact ih (fun q hq => h q (by simp [hq])) q e
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hq
      have := h s (by simp [hs])
      simp [hr,this]

theorem val_mix (r : List ℕ) (n : ℕ) (hr : r.length = n+1) (cs : List κ) (rs : List (List ℕ))
    (h : ∀ q ∈ rs, q.length = n+1) (j : ℕ) (hj : j < n) :
    val cs (rs.map fun q => List.zipWith
      (fun a b => (r.headD 0 * b + (7001 - q.headD 0 % 7001) * a) % 7001) r.tail q.tail) j =
    (r.headD 0 : ℕ) * val cs rs (j+1) - val cs rs 0 * (r.getD (j+1) 0 : ℕ) := by
  induction rs generalizing cs with
  | nil => cases cs <;> simp [val]
  | cons q rs ih =>
    cases cs with
    | nil => simp [val]
    | cons c cs =>
      have hq := h q (by simp)
      have := ih cs (fun q hq => h q (by simp [hq]))
      simp only [List.map_cons,val]
      rw [this]
      obtain ⟨x,r,rfl⟩ := List.exists_cons_of_length_eq_add_one hr
      obtain ⟨y,q,rfl⟩ := List.exists_cons_of_length_eq_add_one hq
      simp only [List.length_cons,Nat.add_right_cancel_iff] at hr hq
      have e : (List.zipWith (fun a b => (x * b + (7001 - y % 7001) * a) % 7001) r q).getD j 0 =
          (x * q.getD j 0 + (7001 - y % 7001) * r.getD j 0) % 7001 := by
        simp [List.getD_eq_getElem?_getD,hj,hr,hq]
      have s : (((7001 - y % 7001 : ℕ)):κ) = -y := by
        rw [Nat.cast_sub (Nat.mod_lt _ (by norm_num)).le,cast_mod]
        simp [prime_zero]
      simp only [List.headD_cons,List.tail_cons,List.getD_cons_succ,List.getD_cons_zero]
      rw [e,cast_mod,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,s]
      ring

/-- A combination that vanishes in the first column is a combination of the rows left by
`cut`, and it is only trivial if the first one is. -/
theorem cut_spec (n : ℕ) (rs : List (List ℕ)) (h : ∀ r ∈ rs, r.length = n+1) (cs : List κ)
    (hc : cs.length = rs.length) (z : val cs rs 0 = 0) :
    ∃ ds : List κ, ds.length = (cut rs).length ∧
      (∀ j < n, val ds (cut rs) j = val cs rs (j+1)) ∧ ((∀ d ∈ ds, d = 0) → ∀ c ∈ cs, c = 0) := by
  induction rs generalizing cs with
  | nil => exact ⟨[],rfl,by cases cs <;> simp [val],by
      have := List.length_eq_zero_iff.mp hc; simp [this]⟩
  | cons r rs ih =>
    obtain ⟨c,cs,rfl⟩ := List.exists_cons_of_length_eq_add_one hc
    simp only [List.length_cons,Nat.add_right_cancel_iff] at hc
    have hr := h r (by simp)
    have hs : ∀ q ∈ rs, q.length = n+1 := fun q hq => h q (by simp [hq])
    obtain ⟨x,r,rfl⟩ := List.exists_cons_of_length_eq_add_one hr
    simp only [val,List.getD_cons_zero] at z
    by_cases hx : x % 7001 = 0
    · rw [(cast_zero_iff x).mpr hx,mul_zero,zero_add] at z
      obtain ⟨ds,l,v,t⟩ := ih hs cs hc z
      refine ⟨c :: ds,?_,?_,?_⟩
      · simp [cut,hx,l]
      · intro j hj
        simp [cut,hx,val,v j hj]
      · intro t0 d hd
        rcases List.mem_cons.mp hd with e | e
        · rw [e]; exact t0 c (by simp)
        · exact t (fun d hd => t0 d (by simp [hd])) d e
    · have x0 : (x:κ) ≠ 0 := fun e => hx ((cast_zero_iff x).mp e)
      have sc (a : κ) (l : List κ) (m : List (List ℕ)) (j : ℕ) :
          val (l.map (a * ·)) m j = a * val l m j := by
        induction m generalizing l with
        | nil => cases l <;> simp [val]
        | cons q m ih => cases l <;> simp [val,ih,mul_add,mul_assoc]
      refine ⟨cs.map ((x:κ)⁻¹ * ·),?_,?_,?_⟩
      · simp [cut,hx,hc]
      · intro j hj
        rw [sc]
        have m := val_mix (κ := κ) (x :: r) n hr cs rs hs j hj
        simp only [List.headD_cons] at m
        simp only [cut,List.headD_cons,hx,if_false]
        rw [m]
        simp only [val]
        have : val cs rs 0 = -(c*x) := by linear_combination z
        rw [this]; field_simp; ring
      · intro t0
        have z0 : ∀ c ∈ cs, c = 0 := fun d hd => by
          have := t0 _ (List.mem_map.mpr ⟨d,hd,rfl⟩)
          exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero x0)
        have v0 (l : List κ) (hl : ∀ c ∈ l, c = 0) (m : List (List ℕ)) : val l m 0 = 0 := by
          induction m generalizing l with
          | nil => cases l <;> simp [val]
          | cons q m ih =>
            cases l with
            | nil => simp [val]
            | cons a l => simp [val,hl a (by simp),ih l fun c hc => hl c (by simp [hc])]
        rw [v0 cs z0 rs,add_zero] at z
        intro d hd
        rcases List.mem_cons.mp hd with e | e
        · rw [e]; exact (mul_eq_zero.mp z).resolve_right x0
        · exact z0 d e

theorem tail_length (n : ℕ) (rs : List (List ℕ)) (h : ∀ r ∈ rs, r.length = n+1) :
    ∀ r ∈ rs.map List.tail, r.length = n := by
  intro r hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  simp [h q hq]

/-- Soundness of the check: if two combinations have product zero in every column, then one
of them is trivial. -/
theorem chk_sound (n : ℕ) (as bs : List (List ℕ)) (h : chk n as bs = true)
    (ha : ∀ r ∈ as, r.length = n) (hb : ∀ r ∈ bs, r.length = n) (cs ds : List κ)
    (hc : cs.length = as.length) (hd : ds.length = bs.length)
    (z : ∀ j < n, val cs as j * val ds bs j = 0) : (∀ c ∈ cs, c = 0) ∨ (∀ d ∈ ds, d = 0) := by
  induction n generalizing as bs cs ds with
  | zero =>
    cases as with
    | nil => left; simp [List.length_eq_zero_iff.mp hc]
    | cons a as =>
      cases bs with
      | nil => right; simp [List.length_eq_zero_iff.mp hd]
      | cons b bs => simp [chk] at h
  | succ n ih =>
    cases as with
    | nil => left; simp [List.length_eq_zero_iff.mp hc]
    | cons a as =>
      cases bs with
      | nil => right; simp [List.length_eq_zero_iff.mp hd]
      | cons b bs =>
        rw [chk,Bool.and_eq_true] at h
        rcases mul_eq_zero.mp (z 0 (Nat.succ_pos n)) with e | e
        · obtain ⟨cs',l,v,t⟩ := cut_spec n _ ha cs hc e
          rcases ih _ _ h.1 (cut_length n _ ha) (tail_length n _ hb) cs' ds l (by simpa using hd)
            (fun j hj => by rw [v j hj,val_tail]; exact z (j+1) (by omega)) with q | q
          · exact .inl (t q)
          · exact .inr q
        · obtain ⟨ds',l,v,t⟩ := cut_spec n _ hb ds hd e
          rcases ih _ _ h.2 (tail_length n _ ha) (cut_length n _ hb) cs ds' (by simpa using hc) l
            (fun j hj => by rw [v j hj,val_tail]; exact z (j+1) (by omega)) with q | q
          · exact .inl q
          · exact .inr (t q)
end

/-! ## The data -/

section
variable {R : Type*} [CommRing R]
/-- Monomials of degree two and three. -/
def mon2 (x : Fin 3 → R) : Fin 6 → R := ![x 0*x 0,x 0*x 1,x 0*x 2,x 1*x 1,x 1*x 2,x 2*x 2]
def mon3 (x : Fin 3 → R) : Fin 10 → R := ![x 0*x 0*x 0,x 0*x 0*x 1,x 0*x 0*x 2,x 0*x 1*x 1,
  x 0*x 1*x 2,x 0*x 2*x 2,x 1*x 1*x 1,x 1*x 1*x 2,x 1*x 2*x 2,x 2*x 2*x 2]
end

def tab2 (x : ℕ × ℕ × ℕ) : List ℕ := match x with
  | (x,y,z) => [x*x,x*y,x*z,y*y,y*z,z*z]
def tab3 (x : ℕ × ℕ × ℕ) : List ℕ := match x with
  | (x,y,z) => [x*x*x,x*x*y,x*x*z,x*y*y,x*y*z,x*z*z,y*y*y,y*y*z,y*z*z,z*z*z]
/-- Eleven points where all maximal minors of the pencil vanish mod 7001. -/
def pts : List (ℕ × ℕ × ℕ) := [(87,5352,1),(700,562,1),(769,1324,1),(1667,5586,1),(2567,2095,1),
  (2835,5155,1),(3581,4671,1),(4033,1631,1),(5965,6480,1),(6320,3079,1),(6467,6065,1)]
/-- The four points at infinity, mod 7001. -/
def ends : Fin 4 → ℕ × ℕ × ℕ := ![(0,1,0),(1,0,0),(1,7000,0),(1,1,0)]
def rows2 (P : List (ℕ × ℕ × ℕ)) : List (List ℕ) :=
  (List.range 6).map fun i => P.map fun x => (tab2 x).getD i 0
def rows3 (P : List (ℕ × ℕ × ℕ)) : List (List ℕ) :=
  (List.range 10).map fun i => P.map fun x => (tab3 x).getD i 0
/-- The check when the conic vanishes at the points `S` at infinity and the cubic at `T`. -/
def pattern (S T : List (Fin 4)) : Bool :=
  chk 11 (cut^[S.length] (rows2 (S.map ends ++ pts))) (cut^[T.length] (rows3 (T.map ends ++ pts)))

section
variable {κ : Type*} [Field κ]
def cst (x : ℕ × ℕ × ℕ) : Fin 3 → κ := ![(x.1:κ),(x.2.1:κ),(x.2.2:κ)]

theorem val_rows2 (a : Fin 6 → κ) (P : List (ℕ × ℕ × ℕ)) (j : ℕ) (hj : j < P.length) :
    val (List.ofFn a) (rows2 P) j = ∑ i, a i * mon2 (cst P[j]) i := by
  simp [rows2,val,List.range_succ,Fin.sum_univ_succ,List.ofFn_succ,List.getD_eq_getElem?_getD,hj,
    tab2,mon2,cst]

theorem val_rows3 (a : Fin 10 → κ) (P : List (ℕ × ℕ × ℕ)) (j : ℕ) (hj : j < P.length) :
    val (List.ofFn a) (rows3 P) j = ∑ i, a i * mon3 (cst P[j]) i := by
  simp [rows3,val,List.range_succ,Fin.sum_univ_succ,List.ofFn_succ,List.getD_eq_getElem?_getD,hj,
    tab3,mon3,cst]

variable [CharP κ 7001]

theorem cut_iter (m n : ℕ) (rs : List (List ℕ)) (h : ∀ r ∈ rs, r.length = m+n) (cs : List κ)
    (hc : cs.length = rs.length) (z : ∀ j < m, val cs rs j = 0) :
    (∀ r ∈ cut^[m] rs, r.length = n) ∧ ∃ ds : List κ, ds.length = (cut^[m] rs).length ∧
      (∀ j < n, val ds (cut^[m] rs) j = val cs rs (m+j)) ∧
      ((∀ d ∈ ds, d = 0) → ∀ c ∈ cs, c = 0) := by
  induction m generalizing rs cs with
  | zero => exact ⟨by simpa using h,cs,hc,by simp,id⟩
  | succ m ih =>
    have h' : ∀ r ∈ rs, r.length = (m+n)+1 := fun r hr => by rw [h r hr]; omega
    obtain ⟨ds,l,v,t⟩ := cut_spec (m+n) rs h' cs hc (z 0 (by omega))
    obtain ⟨g,es,l',v',t'⟩ := ih (cut rs) (cut_length _ _ h') ds l
      fun j hj => by rw [v j (by omega)]; exact z (j+1) (by omega)
    refine ⟨g,es,l',fun j hj => ?_,fun q => t (t' q)⟩
    rw [Function.iterate_succ_apply,v' j hj,v (m+j) (by omega)]
    congr 1; omega

/-- What the check says about a conic `a` and a cubic `b` in characteristic 7001. -/
theorem pattern_sound {S T : List (Fin 4)} (h : pattern S T = true) (a : Fin 6 → κ)
    (b : Fin 10 → κ) (ha : ∀ j ∈ S, ∑ i, a i * mon2 (cst (ends j)) i = 0)
    (hb : ∀ j ∈ T, ∑ i, b i * mon3 (cst (ends j)) i = 0)
    (z : ∀ x ∈ pts, (∑ i, a i * mon2 (cst x) i) * (∑ i, b i * mon3 (cst x) i) = 0) :
    a = 0 ∨ b = 0 := by
  have lp : pts.length = 11 := rfl
  have la (P : List (ℕ × ℕ × ℕ)) : ∀ r ∈ rows2 P, r.length = P.length := by
    intro r hr; obtain ⟨i,-,rfl⟩ := List.mem_map.mp hr; simp
  have lb (P : List (ℕ × ℕ × ℕ)) : ∀ r ∈ rows3 P, r.length = P.length := by
    intro r hr; obtain ⟨i,-,rfl⟩ := List.mem_map.mp hr; simp
  obtain ⟨ga,cs,lc,vc,tc⟩ := cut_iter (κ := κ) S.length 11 (rows2 (S.map ends ++ pts))
    (by simpa [lp] using la (S.map ends ++ pts)) (List.ofFn a) (by simp [rows2]) fun j hj => by
      rw [val_rows2 _ _ _ (by simp; omega),List.getElem_append_left (by simpa using hj),
        List.getElem_map]
      exact ha _ (List.getElem_mem _)
  obtain ⟨gb,ds,ld,vd,td⟩ := cut_iter (κ := κ) T.length 11 (rows3 (T.map ends ++ pts))
    (by simpa [lp] using lb (T.map ends ++ pts)) (List.ofFn b) (by simp [rows3]) fun j hj => by
      rw [val_rows3 _ _ _ (by simp; omega),List.getElem_append_left (by simpa using hj),
        List.getElem_map]
      exact hb _ (List.getElem_mem _)
  have fin (n : ℕ) (c : Fin n → κ) (q : ∀ x ∈ List.ofFn c, x = 0) : c = 0 :=
    funext fun i => q _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  rcases chk_sound (κ := κ) 11 _ _ h ga gb cs ds lc ld fun j hj => by
      rw [vc j hj,vd j hj,val_rows2 _ _ _ (by simp [lp]; omega),
        val_rows3 _ _ _ (by simp [lp]; omega),List.getElem_append_right (by simp),
        List.getElem_append_right (by simp)]
      simp only [List.length_map,Nat.add_sub_cancel_left]
      exact z _ (List.getElem_mem _) with q | q
  · exact .inl (fin _ _ (tc q))
  · exact .inr (fin _ _ (td q))
end

set_option maxRecDepth 100000 in
theorem pattern_none : pattern [] [0,1,2,3] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem pattern_0 : pattern [0] [1,2,3] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem pattern_2 : pattern [2] [0,1,3] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem pattern_3 : pattern [3] [0,1,2] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem pattern_02 : pattern [0,2] [1,3] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem pattern_03 : pattern [0,3] [1,2] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem pattern_23 : pattern [2,3] [0,1] = true := by decide +kernel

end Theory.BellSigns.Entangled
