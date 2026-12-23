import math.SlopeArith

/-!
# The noisy Tiles threshold as a square system

Unknowns `x : Fin 29 → α`:
* `x 0 = e`, the noise weight;
* `x 1 … x 5 = (α, cr, ci, dr, di)`, the filter `H = HR + i HI` with
  `HR = [[α,cr,dr],[cr,1,cr],[dr,cr,α]]`, `HI = [[0,ci,di],[-ci,0,ci],[-di,-ci,0]]`;
* `x 6, x 7 = t1, t2` (the second fixed vector of the isometry) and `x 8 = s` (`s² = det g`);
* three orbit representatives `a ⊗ b` with a scale `λ`:
  `a1 = (1, x 9, x 10)`, `b1 = (x 11, x 12, x 13)`, `λ1 = x 14`;
  `a2 = (x 15, 1, x 15)`, `b2 = (x 16, x 17, x 16)`, `λ2 = x 18`;
  `a3 = (1, x 19, x 20)`, `b3 = (x 21, x 22, x 23)`, `λ3 = x 24`;
* `x 25 … x 28`, the coordinates of the unit vector `u` in the basis of `E₊`.

Real symmetric `3 × 3` matrices are written in coordinates `(X00, X11, X22, X01, X02, X12)`.
The program is written once over `Ar`, so it runs on `ℝ` (the mathematics) and on intervals.
-/

namespace Theory.Tiles

section Prog
variable {α : Type} [Ar α]

abbrev V6 (α : Type) := Fin 6 → α

def k0 : α := Ar.ofQ 0
def k1 : α := Ar.ofQ 1
def k2 : α := Ar.ofQ 2
def kh : α := Ar.ofQ (1/2)

def dot6 (X Y : V6 α) : α := X 0 * Y 0 + X 1 * Y 1 + X 2 * Y 2 + X 3 * Y 3 + X 4 * Y 4 + X 5 * Y 5

def nu (a : Fin 3 → α) : V6 α := ![a 0 * a 0, a 1 * a 1, a 2 * a 2, a 0 * a 1, a 0 * a 2, a 1 * a 2]
def adR (X : V6 α) : V6 α := ![X 2, X 1, X 0, X 5, X 4, X 3]
def rev3 (a : Fin 3 → α) : Fin 3 → α := ![a 2, a 1, a 0]

/-- `P = H² = PR + i PI` with `PR = [[p0,p1,p2],[p1,p3,p1],[p2,p1,p0]]` and
`PI = [[0,q1,q2],[-q1,0,q1],[-q2,-q1,0]]`; returns `(p0, p1, p2, p3, q1, q2)`. -/
def pq (x : Fin 29 → α) : Fin 6 → α :=
  let al := x 1; let cr := x 2; let ci := x 3; let dr := x 4; let di := x 5
  ![al * al + ci * ci + cr * cr + di * di + dr * dr,
    al * cr + ci * di + cr * dr + cr,
    k2 * (al * dr) - ci * ci + cr * cr,
    k2 * (ci * ci) + k2 * (cr * cr) + k1,
    al * ci - ci * dr + ci + cr * di,
    k2 * (al * di) + k2 * (ci * cr)]

/-- The rows of the metric `G_mn = Re tr(P E_m P E_n)`. -/
def grows (c : Fin 6 → α) : Fin 6 → V6 α :=
  let p0 := c 0; let p1 := c 1; let p2 := c 2; let p3 := c 3; let q1 := c 4; let q2 := c 5
  let a := p1 * p1 + q1 * q1
  let b := p2 * p2 + q2 * q2
  let d01 := k2 * (p0 * p1)
  let d02 := k2 * (p0 * p2)
  let d13 := k2 * (p1 * p3)
  let e12 := k2 * (p1 * p2) + k2 * (q1 * q2)
  let f11 := k2 * (p1 * p1) - k2 * (q1 * q1)
  let g33 := k2 * (p0 * p3) + f11
  let g34 := d01 + k2 * (p1 * p2) - k2 * (q1 * q2)
  let g35 := k2 * (p1 * p1) + k2 * (p2 * p3) + k2 * (q1 * q1)
  let g44 := k2 * (p0 * p0) + k2 * (p2 * p2) - k2 * (q2 * q2)
  ![![p0 * p0, a, b, d01, d02, e12],
    ![a, p3 * p3, a, d13, f11, d13],
    ![b, a, p0 * p0, e12, d02, d01],
    ![d01, d13, e12, g33, g34, g35],
    ![d02, f11, d02, g34, g44, g34],
    ![e12, d13, d01, g35, g34, g33]]

def gmul (G : Fin 6 → V6 α) (Y : V6 α) : V6 α :=
  ![dot6 (G 0) Y, dot6 (G 1) Y, dot6 (G 2) Y, dot6 (G 3) Y, dot6 (G 4) Y, dot6 (G 5) Y]

/-- `ℓ(X) = tr(PR X)`. -/
def ell (c : Fin 6 → α) : V6 α := ![c 0, c 3, c 0, k2 * c 1, k2 * c 2, k2 * c 1]

/-- The unit `u = y0 (1,0,1,0,0,0) + y1 (0,1,0,0,0,0) + y2 (0,0,0,0,1,0) + y3 (0,0,0,1,0,1)`. -/
def uvec (x : Fin 29 → α) : V6 α := ![x 25, x 26, x 25, x 28, x 27, x 28]
def nvec (x : Fin 29 → α) : V6 α := ![k0, k1, k0, x 7, x 6, x 7]

/-- Everything the isometry `O` needs, computed once. -/
structure Frame (α : Type) where
  c : Fin 6 → α
  G : Fin 6 → V6 α
  l : V6 α
  u : V6 α
  Gu : V6 α
  w : V6 α
  Gw : V6 α
  iuu : α
  iww : α
  g11 : α
  g12 : α
  g22 : α
  is : α

def frame (x : Fin 29 → α) : Frame α :=
  let c := pq x
  let G := grows c
  let u := uvec x
  let Gu := gmul G u
  let uu := dot6 u Gu
  let iuu := Ar.inv uu
  let n := nvec x
  let cu := dot6 n Gu * iuu
  let w : V6 α := ![n 0 - cu * u 0, n 1 - cu * u 1, n 2 - cu * u 2, n 3 - cu * u 3,
    n 4 - cu * u 4, n 5 - cu * u 5]
  let Gw := gmul G w
  let ww := dot6 w Gw
  ⟨c, G, ell c, u, Gu, w, Gw, iuu, Ar.inv ww,
    G 0 0 - k2 * G 0 2 + G 2 2, G 0 3 - G 0 5 - G 2 3 + G 2 5, G 3 3 - k2 * G 3 5 + G 5 5,
    Ar.inv (x 8)⟩

/-- `O X = -(X + R X)/2 + 2 (G(u,X)/G(u,u) u + G(w,X)/G(w,w) w) + J X₋`, where `J` rotates
`E₋ = span((1,0,-1,0,0,0), (0,0,0,1,0,-1))` and `J² = -1` when `s² = det g`. -/
def omap (F : Frame α) (X : V6 α) : V6 α :=
  let y1 := (X 0 - X 2) * kh
  let y2 := (X 3 - X 5) * kh
  let z1 := (F.g22 * y2 + F.g12 * y1) * F.is
  let z2 := (-(F.g12 * y2) - F.g11 * y1) * F.is
  let gu := k2 * (dot6 F.Gu X * F.iuu)
  let gw := k2 * (dot6 F.Gw X * F.iww)
  let h02 := -((X 0 + X 2) * kh)
  let h35 := -((X 3 + X 5) * kh)
  ![h02 + (gu * F.u 0 + gw * F.w 0) + z1, -X 1 + (gu * F.u 1 + gw * F.w 1),
    h02 + (gu * F.u 2 + gw * F.w 2) - z1, h35 + (gu * F.u 3 + gw * F.w 3) + z2,
    -X 4 + (gu * F.u 4 + gw * F.w 4), h35 + (gu * F.u 5 + gw * F.w 5) - z2]

def arep (x : Fin 29 → α) : Fin 3 → Fin 3 → α :=
  ![![k1, x 9, x 10], ![x 15, k1, x 15], ![k1, x 19, x 20]]
def brep (x : Fin 29 → α) : Fin 3 → Fin 3 → α :=
  ![![x 11, x 12, x 13], ![x 16, x 17, x 16], ![x 21, x 22, x 23]]
def lrep (x : Fin 29 → α) : Fin 3 → α := ![x 14, x 18, x 24]

/-- `D = ν(a) - λ O ν(b)` for a representative. -/
def dvec (F : Frame α) (a b : Fin 3 → α) (l : α) : V6 α :=
  let X := nu a
  let Y := omap F (nu b)
  ![X 0 - l * Y 0, X 1 - l * Y 1, X 2 - l * Y 2, X 3 - l * Y 3, X 4 - l * Y 4, X 5 - l * Y 5]

/-- `M (X + λ Y)` with `M = G - ℓ ℓᵀ`: the coefficient of the dropped coordinate. -/
def mvec (F : Frame α) (a b : Fin 3 → α) (l : α) : V6 α :=
  let X := nu a
  let Y := omap F (nu b)
  let S : V6 α := ![X 0 + l * Y 0, X 1 + l * Y 1, X 2 + l * Y 2, X 3 + l * Y 3, X 4 + l * Y 4,
    X 5 + l * Y 5]
  let GS := gmul F.G S
  let lS := dot6 F.l S
  ![GS 0 - F.l 0 * lS, GS 1 - F.l 1 * lS, GS 2 - F.l 2 * lS, GS 3 - F.l 3 * lS,
    GS 4 - F.l 4 * lS, GS 5 - F.l 5 * lS]

/-- The twelve product vectors `g^k (a ⊗ b)`, with `g (a ⊗ b) = (R b) ⊗ a`, as pairs of factors. -/
def fac (x : Fin 29 → α) (k : Fin 12) : (Fin 3 → α) × (Fin 3 → α) :=
  let a := arep x ⟨k.val / 4, by omega⟩
  let b := brep x ⟨k.val / 4, by omega⟩
  match k.val % 4 with
  | 0 => (a, b)
  | 1 => (rev3 b, a)
  | 2 => (rev3 a, rev3 b)
  | _ => (b, rev3 a)

/-- `72 ρ_Tiles` in the product basis `3 i + j`. -/
def rt72 (i j : Fin 9) : ℚ :=
  if i = j then (if i.val = 4 then 16 else 7)
  else if (i.val, j.val) ∈ [(0,1),(1,0),(2,5),(5,2),(3,6),(6,3),(7,8),(8,7)] then 7 else -2

def rhoE (e : α) (i j : Fin 9) : α :=
  (k1 - e) * Ar.ofQ (rt72 i j / 72) + (if i = j then e * Ar.ofQ (1/9) else k0)

/-- `∑_k v_k[i] v_k[j]` over the twelve product vectors. -/
def dsum (x : Fin 29 → α) (i j : Fin 9) : α :=
  let t := fun k : Fin 12 =>
    let p := fac x k
    p.1 ⟨i.val / 3, by omega⟩ * p.2 ⟨i.val % 3, by omega⟩ *
      (p.1 ⟨j.val / 3, by omega⟩ * p.2 ⟨j.val % 3, by omega⟩)
  t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7 + t 8 + t 9 + t 10 + t 11

/-- The eleven orbit representatives used (orbits 6 and 9 are implied). -/
def orbs : List (Fin 9 × Fin 9) :=
  [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,8),(1,1),(1,4),(1,7),(4,4)]

/-- The 29 equations. -/
def sys (x : Fin 29 → α) : List α :=
  let F := frame x
  let d0 := dvec F (arep x 0) (brep x 0) (lrep x 0)
  let d1 := dvec F (arep x 1) (brep x 1) (lrep x 1)
  let d2 := dvec F (arep x 2) (brep x 2) (lrep x 2)
  orbs.map (fun p => rhoE (x 0) p.1 p.2 - dsum x p.1 p.2) ++
  [x 8 * x 8 - (F.g11 * F.g22 - F.g12 * F.g12),
   F.Gu 0 + F.Gu 2 - k2 * F.c 0, F.Gu 1 - F.c 3, F.Gu 4 - k2 * F.c 2,
   F.Gu 3 + F.Gu 5 - k2 * (k2 * F.c 1),
   d0 0, d0 1, d0 3, d0 4, d0 5,
   d1 1, d1 4, d1 3,
   d2 0, d2 1, d2 2, d2 3, d2 5]

/-- Quantities that must be nonzero or positive on the box. -/
def side (x : Fin 29 → α) : List α :=
  let F := frame x
  let c := F.c
  let m0 := mvec F (arep x 0) (brep x 0) (lrep x 0)
  let m1 := mvec F (arep x 1) (brep x 1) (lrep x 1)
  let m2 := mvec F (arep x 2) (brep x 2) (lrep x 2)
  let la := fun r : Fin 3 => dot6 F.l (nu (arep x r))
  let lb := fun r : Fin 3 => dot6 F.l (nu (brep x r))
  let trP := k2 * c 0 + c 3
  let frob := k2 * (c 0 * c 0) + c 3 * c 3 + k2 * (c 2 * c 2) + Ar.ofQ 4 * (c 1 * c 1) +
    Ar.ofQ 4 * (c 4 * c 4) + k2 * (c 5 * c 5)
  [dot6 F.u F.Gu, dot6 F.w F.Gw, m0 2, m1 0 + m1 2, m2 4,
   la 0, la 1, la 2, lb 0, lb 1, lb 2,
   trP * trP - frob,
   Ar.ofQ 4 * (la 0 * lb 0 + la 1 * lb 1 + la 2 * lb 2) - x 0 * (trP * trP) * Ar.ofQ (1/9),
   x 0, k1 - x 0, x 8, x 14, x 18, x 24]

end Prog

/-! ## On `ℝ` the class operations are the field operations -/

section Real
@[simp] theorem ar_inv_real (x : ℝ) : Ar.inv x = x⁻¹ := rfl
@[simp] theorem ar_ofQ_real (q : ℚ) : (Ar.ofQ q : ℝ) = q := rfl
@[simp] theorem ar_add_real (x y : ℝ) : @HAdd.hAdd ℝ ℝ ℝ (@instHAdd ℝ Ar.toAdd) x y = x + y := rfl
@[simp] theorem ar_sub_real (x y : ℝ) : @HSub.hSub ℝ ℝ ℝ (@instHSub ℝ Ar.toSub) x y = x - y := rfl
@[simp] theorem ar_mul_real (x y : ℝ) : @HMul.hMul ℝ ℝ ℝ (@instHMul ℝ Ar.toMul) x y = x * y := rfl
@[simp] theorem ar_neg_real (x : ℝ) : @Neg.neg ℝ Ar.toNeg x = -x := rfl
@[simp] theorem k0_real : (k0 : ℝ) = 0 := by simp [k0]
@[simp] theorem k1_real : (k1 : ℝ) = 1 := by simp [k1]
@[simp] theorem k2_real : (k2 : ℝ) = 2 := by simp [k2]
@[simp] theorem kh_real : (kh : ℝ) = 1 / 2 := by simp [kh]

/-- The form `B(X, Y) = Xᵀ G Y` and the functional `ℓ` at a point `x`. -/
noncomputable def Bf (x : Fin 29 → ℝ) (X Y : V6 ℝ) : ℝ := dot6 X (gmul (frame x).G Y)
noncomputable def lf (x : Fin 29 → ℝ) (X : V6 ℝ) : ℝ := dot6 (frame x).l X
/-- `tr P` and `‖P‖_F²` for `P = H²`. -/
noncomputable def trPf (x : Fin 29 → ℝ) : ℝ := 2 * pq x 0 + pq x 3
noncomputable def frobP (x : Fin 29 → ℝ) : ℝ :=
  2 * pq x 0 ^ 2 + pq x 3 ^ 2 + 2 * pq x 2 ^ 2 + 4 * pq x 1 ^ 2 + 4 * pq x 4 ^ 2 + 2 * pq x 5 ^ 2

/-- The product basis index `3 i + j`. -/
def fidx (p : Fin 3 × Fin 3) : Fin 9 := ⟨3 * p.1.val + p.2.val, by omega⟩

/-- `(1 - e) ρ_Tiles + e 1/9` as a matrix on `ℂ³ ⊗ ℂ³`, from the table `rhoE`. -/
noncomputable def rhoMat (e : ℝ) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  Matrix.of fun p q => ((rhoE e (fidx p) (fidx q) : ℝ) : ℂ)
end Real

end Theory.Tiles
