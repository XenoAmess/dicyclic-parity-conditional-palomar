module

public import Std

@[expose] public section
section -- Counts
namespace Dicyclic.Counts
private def total {X : Type} (xs : List X) (f : X → Nat) := (xs.map f).sum
structure Domain (X : Type) where
  items : List X
  distinct : items.Nodup
  complete : ∀ x : X, x ∈ items
namespace Domain
variable {X Y : Type}
def sum (A : Domain X) (f : X → Nat) := (A.items.map f).sum
def count [DecidableEq Y] (A : Domain X) (t : X → Y) (p : X → Bool) (y : Y) := A.sum (fun x => if t x = y ∧ p x = true then 1 else 0)
end Domain
namespace Domain
variable {X : Type}
def card (A : Domain X) := A.sum fun _ => 1
end Domain
end Dicyclic.Counts
end
section -- Groups
namespace Dicyclic.Inversion
open Lean.Grind
variable {A : Type} [IntModule A]
def mul (z : A) : A × Bool → A × Bool → A × Bool
  | (a, false), (b, i) => (a + b, i)
  | (a, true), (b, false) => (a - b, true)
  | (a, true), (b, true) => (a - b + z, false)
def inv (z : A) : A × Bool → A × Bool
  | (a, false) => (-a, false)
  | (a, true) => (a + z, true)
variable {z : A}
structure Sub (z : A) (H : A × Bool → Prop) : Prop where
  one : H (0, false)
  mul_mem : ∀ {a b}, H a → H b → H (mul z a b)
  inv_mem : ∀ {a}, H a → H (inv z a)
structure Base (U : A → Prop) : Prop where
  zero : U 0
  plus : ∀ {a b}, U a → U b → U (a + b)
  neg : ∀ {a}, U a → U (-a)
variable {U V : A → Prop} {H K : A × Bool → Prop} {x y : A}
theorem Base.minus (hU : Base U) {a b} (ha : U a) (hb : U b) : U (a - b) := by sorry
def trace (H : A × Bool → Prop) (a : A) : Prop := H (a, false)
def inner (U : A → Prop) : A × Bool → Prop
  | (a, false) => U a
  | (_, true) => False
def outer (U : A → Prop) (x : A) : A × Bool → Prop
  | (a, false) => U a
  | (a, true) => U (a - x)
theorem inner_sub (z : A) (hU : Base U) : Sub z (inner U) := by sorry
def SetProd (z : A) (H K : A × Bool → Prop) (g : A × Bool) : Prop := ∃ a b, H a ∧ K b ∧ mul z a b = g
def Permutes (z : A) (H K : A × Bool → Prop) : Prop := ∀ g, SetProd z H K g ↔ SetProd z K H g
def SumMem (U V : A → Prop) (d : A) : Prop := ∃ u v, U u ∧ V v ∧ u + v = d
namespace Lattice
variable {B : Type}
open scoped Classical
abbrev Point (B : Type) [IntModule B] := {S : B → Prop // Base S}
noncomputable def ind (S : B → Prop) (a : B) := if S a then 1 else 0
end Lattice
end Dicyclic.Inversion
end
section -- Flags
namespace Dicyclic.Flags
open Lean.Grind Dicyclic.Inversion Dicyclic.Counts
open scoped Classical
variable {A : Type} [IntModule A]
def W (x : A) := x+x = 0
def dbl (H : A → Prop) (x : A) := ∃ y, H y ∧ y+y = x
def soc (H : A → Prop) (x : A) := H x ∧ W x
def meet (U V : A → Prop) (x : A) := U x ∧ V x
variable {H K U V T : A → Prop}
noncomputable def liftOf (H : A → Prop) (x : A) : A := if h : dbl H x then Classical.choose h else 0
def common (H K : A → Prop) := meet (dbl H) (dbl K)
def kernelSum (H K : A → Prop) := SumMem (soc H) (soc K)
noncomputable def diff (H K : A → Prop) (x : A) := liftOf H x - liftOf K x
structure LinearOn (S : A → Prop) (f : A → A) : Prop where
  target : ∀ {x}, S x → W (f x)
  plus : ∀ {x y}, S x → S y → f (x+y) = f x + f y
structure ModMap (S T : A → Prop) (p : A → A) : Prop where
  mem : ∀ {x}, S x → W (p x)
  add : ∀ {x y}, S x → S y → T (p x + p y - p (x+y))
def twist (f : A → A) (x : A) := x + f (x+x)
def move (f : A → A) (H : A → Prop) (x : A) := H (twist f x)
variable {f : A → A}
variable (four : ∀ x : A, W (x+x)) (l : LinearOn W f)
include four l in
theorem move_base (h : Base H) : Base (move f H) := by sorry
include four l in
theorem move_dbl (H : A → Prop) : dbl (move f H) = dbl H := by sorry
include l in
theorem move_soc (H : A → Prop) : soc (move f H) = soc H := by sorry
def realization (U V H : A → Prop) := Base H ∧ dbl H = U ∧ soc H = V
abbrev Fiber (U V : A → Prop) := { H // realization U V H }
def shift (four : ∀ x : A, W (x+x)) (l : LinearOn W f) (H : Fiber U V) : Fiber U V := ⟨move f H.val,move_base four l H.property.1, (move_dbl four l _).trans H.property.2.1,(move_soc l _).trans H.property.2.2⟩
variable {U' V' : A → Prop}
def realizes (K : Fiber U' V') (p : A → A) (H : Fiber U V) : Prop := ∀ x, meet U U' x → SumMem V V' (diff H.val K.val x - p x)
noncomputable def frequency (hs : Domain (Fiber U V)) (K : Fiber U' V') (p : A → A) := hs.sum (fun H => if realizes K p H then 1 else 0)
end Dicyclic.Flags
end
section -- GroupTypes
namespace Dicyclic.Types
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open scoped Classical
variable {X Y : Type}
theorem prune (l : List X) : ∃ r : List X, r.Nodup ∧ ∀ x, x ∈ r ↔ x ∈ l := by sorry
noncomputable def enumerate (l : List X) (all : ∀ x, x ∈ l) : Domain X := ⟨Classical.choose (prune l), (Classical.choose_spec (prune l)).1, fun x => ((Classical.choose_spec (prune l)).2 x).mpr (all x)⟩
noncomputable def ontoDomain (d : Domain X) (f : X → Y) (hf : Function.Surjective f) :
    Domain Y :=
  enumerate (d.items.map f) (by
    intro y
    obtain ⟨x, rfl⟩ := hf y
    exact List.mem_map.mpr ⟨x, d.complete x, rfl⟩)
noncomputable def restrict (d : Domain X) (p : X → Prop) : Domain {x // p x} :=
  enumerate (d.items.filterMap (fun x => if h : p x then some ⟨x, h⟩ else none)) (by
    rintro ⟨x, hx⟩
    exact List.mem_filterMap.mpr ⟨x, d.complete x, by simp [hx]⟩)
def masks : List X → List (X → Prop)
  | [] => [fun _ => False]
  | x :: l => masks l ++ (masks l).map (fun p y => y = x ∨ p y)
theorem masks_cover (p : X → Prop) (l : List X) : ∃ q ∈ masks l, ∀ x, q x ↔ p x ∧ x ∈ l := by sorry
noncomputable def predicates (d : Domain X) : Domain (X → Prop) :=
  enumerate (masks d.items) (by
    intro p
    obtain ⟨q, hq, he⟩ := masks_cover p d.items
    have e : q = p := funext fun x => propext ((he x).trans (and_iff_left (d.complete x)))
    rwa [← e])
noncomputable def quotientDomain (d : Domain X) (s : Setoid X) : Domain (Quotient s) := ontoDomain d (Quotient.mk s) Quotient.exists_rep
variable {B : Type} [IntModule B] {s t u : Point B}
noncomputable def prodDomain (d : Domain X) (e : Domain Y) : Domain (X × Y) :=
  enumerate (d.items.flatMap (fun x => e.items.map (fun y => (x,y)))) (by
    rintro ⟨x, y⟩
    exact List.mem_flatMap.mpr ⟨x, d.complete _, List.mem_map.mpr ⟨y, e.complete _, rfl⟩⟩)
end Dicyclic.Types
end
section -- PSOS
end
section -- OrderTypes
namespace Dicyclic.OrderTypes
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types
open scoped Classical
noncomputable section
variable {X Y : Type}
def sz (d : Domain X) (p : X → Prop) : Nat := d.sum (ind p)
variable {A B : Type} [IntModule A] [IntModule B] {z : A}
def size (D : Domain A) (s : Point A) := sz D s.val
end
end Dicyclic.OrderTypes
end
section -- Newton
namespace Dicyclic.Newton
open Lean.Grind
variable {R : Type} [CommRing R]
def g : Nat → Nat → R
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, t+1 => (2:R)^(t+1) * g n (t+1) + g n t
def factor (z : R) : Nat → R
  | 0 => 1
  | t+1 => factor z t * (z - 2^t)
def eval (z : R) (n : Nat) : Nat → R
  | 0 => 0
  | t+1 => eval z n t + g n t * factor z t
end Dicyclic.Newton
end
section -- Bounds
namespace Dicyclic.Bounds
def tri (n : Nat) := n*(n+1)/2
end Dicyclic.Bounds
end
section -- MixedBase
end
section -- MixedScale
end
section -- Tails
namespace Dicyclic.Tails
set_option maxHeartbeats 600000
def q (n : Nat) : Rat := (1/2 : Rat)^n
theorem q_pos (n : Nat) : 0 < q n := by sorry
theorem q_nn (n : Nat) : 0 ≤ q n := by sorry
theorem q_mono {n m : Nat} (h : n ≤ m) : q m ≤ q n := by sorry
theorem q_one (n : Nat) : q n ≤ 1 := by sorry
def P : Nat → Rat
  | 0 => 1
  | n+1 => P n * (1 - q (n+1))
theorem P_pos (a : Nat) : 0 < P a := by sorry
def recip (a : Nat) := (P a)⁻¹
def signed : Nat → List Int
  | 0 => [0]
  | n+1 => (n+1 : Int) :: -(n+1 : Int) :: signed n
def unsigned : Nat → List Nat
  | 0 => [0]
  | n+1 => (n+1) :: unsigned n
def sum {α : Type} : List α → (α → Rat) → Rat
  | [], _ => 0
  | a::xs, f => f a + sum xs f
def gauss (a i : Int) : Rat := q (i * (i + a)).toNat
def square (i : Nat) : Rat := q (i*i)
def Z (a : Int) (n : Nat) := sum (signed n) (gauss a)
def Y (n : Nat) := sum (unsigned n) square
def U (n : Nat) := 4 * q (n*(n+1))
def V (n : Nat) := 2 * q ((n+1)*(n+1))
def probability : Nat → Nat → Rat
  | 0, _ => 0
  | _+1, 0 => 0
  | r+1, c+1 => q (r+1) * (probability (r+1) c + 1) + (1 - q r) * probability r c
termination_by structural _ c => c
def factor (k r c : Nat) := q k + (1 - q k) * probability r c
def eps := q 50
def slack := 1 - q 20
variable {α : Type}
theorem sum_left (xs : List α) (a : Rat) (f : α → Rat) : sum xs (fun x => a * f x) = a * sum xs f := by sorry
theorem sum_right (xs : List α) (a : Rat) (f : α → Rat) : sum xs (fun x => f x * a) = sum xs f * a := by sorry
abbrev Kernel := Int → Int → Int → Int → Nat → Rat
def box (n : Nat) (f : Kernel) := sum (signed n) fun i => sum (signed n) fun j => sum (signed n) fun u => sum (signed n) fun v => sum (unsigned n) fun b => f i j u v b
def major (a c : Int) : Kernel := fun i j u v b => 256 * (gauss a i * (gauss c j * (gauss a u * (gauss c v * square b))))
def tail (L : Nat) := 512 * (432*q (L*(L+1)) + 81*q ((L+1)*(L+1)))
structure Params where
  s : Nat
  e : Nat
  d : Nat
  hs : s ≤ 1
  he : e ≤ 1
namespace Params
variable (p : Params)
def A : Int := 1 - (p.s : Int)
def C : Int := 1 - (p.s : Int) - (p.e : Int)
def gap (i j : Int) := ((p.d : Int) + j - i).toNat
def ok (i j : Int) := i ≤ (p.d : Int) + j
instance (i j : Int) : Decidable (p.ok i j) := by unfold ok; infer_instance
def h (j v : Int) (b : Nat) := b + (j + v - p.s - p.e).toNat
def k (j v : Int) (b : Nat) := b + ((p.s : Int) + p.e - j - v).toNat
def rows (i j u v : Int) (b : Nat) := p.k j v b + p.gap i j + p.gap u v
def cols (j v : Int) (b : Nat) := p.h j v b + 2*p.d + p.e
def F (i j u v : Int) (b : Nat) := factor (p.k j v b) (p.rows i j u v b) (p.cols j v b)
def bare (i j u v : Int) (b : Nat) := gauss p.A i * (gauss p.C j * (gauss p.A u * (gauss p.C v * (q (p.h j v b * p.k j v b) * (recip (p.h j v b) * recip (p.k j v b))))))
def mass (i j u v : Int) (b : Nat) := if p.ok i j ∧ p.ok u v then p.bare i j u v b * (recip (p.gap i j) * recip (p.gap u v)) else 0
def kernel (top : Bool) : Kernel := fun i j u v b => if top then p.mass i j u v b * p.F i j u v b else p.mass i j u v b
def partialSum (top : Bool) (n : Nat) := box n (p.kernel top)
end Params
namespace Params
variable (p : Params)
def meanCut (x : Rat) : Prop := ∃ n : Nat, ∃ b : Rat, 0 < b ∧ (∀ j, p.partialSum false j ≤ b) ∧ x * b < p.partialSum true n
def lower (L : Nat) := p.partialSum true L / (p.partialSum false L + tail L)
def upper (L : Nat) := (p.partialSum true L + tail L) / p.partialSum false L
end Params
def rho := (slack*slack)⁻¹
def loss := rho - 1 + eps
structure Shift (a b a' b' : Rat) : Prop where
  bd : b ≤ b'
  bu : b' ≤ rho * b
  ad : a - eps * b ≤ a'
  au : a' - eps * b' ≤ rho * a
def centered (s d : Nat) (hs : s ≤ 1) : Params := ⟨s,0,d,hs,Nat.zero_le _⟩
def even (d : Nat) := centered 0 d (by decide)
def odd (d : Nat) := centered 1 d (by decide)
end Dicyclic.Tails
end
section -- Variation
namespace Dicyclic.Variation
set_option maxHeartbeats 600000
open Dicyclic.Tails
def Close (a b e : Rat) := a ≤ b+e ∧ b ≤ a+e
def ratio (i j : Nat) := P i * recip j
def D (i j u v : Int) (t : Nat) := 2 + 2*i.natAbs + 2*j.natAbs + 2*u.natAbs + 2*v.natAbs + t
def z (n d : Nat) := q (n/2) / q d
def m (p : Params) := 2*p.d + p.e
def r (p : Params) (n : Nat) := n + m p
def B (p : Params) (n : Nat) (i : Int) : Int := ((r p n / 2 : Nat) : Int) + i
def C (p : Params) (n : Nat) (j : Int) : Int := ((r p n / 2 : Nat) : Int) + p.d + j
def valid (p : Params) (n : Nat) (i j u v : Int) (t : Nat) := 0 ≤ B p n i ∧ 0 ≤ B p n u ∧ (m p : Int) + p.h j v t ≤ C p n j ∧ (m p : Int) + p.h j v t ≤ C p n v ∧ C p n j ≤ r p n ∧ C p n v ≤ r p n
instance (p : Params) (n : Nat) (i j u v : Int) (t : Nat) :
    Decidable (valid p n i j u v t) := by unfold valid; infer_instance
def residual (p : Params) (n : Nat) (j v : Int) (t : Nat) := (C p n j - m p - p.h j v t).toNat
def correction (p : Params) (n : Nat) (i j u v : Int) (t : Nat) := ratio n (B p n i).toNat * (ratio n (B p n u).toNat * (ratio (C p n j).toNat (residual p n j v t) * ratio (C p n v).toNat (residual p n v j t)))
theorem outside {p : Params} {n : Nat} {i j u v : Int} {t : Nat} (h : ¬valid p n i j u v t) : 1 ≤ z n (D i j u v t) := by sorry
def G (i : Int) := q i.natAbs
def geometric : Kernel := fun i j u v t => G i * (G j * (G u * (G v * q t)))
def finiteWeight (p : Params) (n : Nat) : Kernel := fun i j u v t => if valid p n i j u v t then p.mass i j u v t * correction p n i j u v t else 0
def Test (g : Kernel) := ∀ i j u v t, 0 ≤ g i j u v t ∧ g i j u v t ≤ 1
def Coupled (p : Params) (n : Nat) (g f : Kernel) : Prop := ∀ i j u v t, valid p n i j u v t → p.ok i j → p.ok u v → Close (g i j u v t) (f i j u v t) (q (B p n i).toNat + q (B p n u).toNat)
def weightTest (w g : Kernel) : Kernel := fun i j u v t => w i j u v t * g i j u v t
def pointBound (n : Nat) := 134217728 * 342 * q (n/2)
def summed (n : Nat) := pointBound n * 162
def one : Kernel := fun _ _ _ _ _ => 1
def mask (R : Nat) (f : Kernel) : Kernel := fun i j u v t => if i.natAbs ≤ R then if j.natAbs ≤ R then if u.natAbs ≤ R then if v.natAbs ≤ R then if t ≤ R then f i j u v t else 0 else 0 else 0 else 0 else 0
def finiteMean (p : Params) (n : Nat) (g : Kernel) := box (r p n) (weightTest (finiteWeight p n) g) / box (r p n) (finiteWeight p n)
def limitCut (p : Params) (f : Kernel) (y : Rat) := ∃ L : Nat, ∃ b : Rat, 0 < b ∧ (∀ j, box j p.mass ≤ b) ∧ y*b < box L (weightTest p.mass f)
def Within (cut : Rat → Prop) (x e : Rat) := (∀ y, cut y → y < x + e) ∧ (∀ y, y < x-e → cut y)
def flagFactor (n b c a : Nat) := P n * P c * recip a * recip (n-a) * recip b
def interFactor (n a a' h : Nat) := P a * P (n-a) * P a' * P (n-a') * recip (a-h) * recip (a'-h) * recip n
def a (p : Params) (n : Nat) (j : Int) := (C p n j - m p).toNat
def piTerm (d t : Nat) := q (t*(t+d)) * (recip t * recip (t+d))
def piSum (d L : Nat) := sum (unsigned L) (piTerm d)
end Dicyclic.Variation
end
section -- MatrixHit
namespace Dicyclic.MatrixHit
set_option maxHeartbeats 600000
open Classical
@[reducible] def V : Nat → Type
  | 0 => Unit
  | n+1 => Bool × V n
def zero : (n : Nat) → V n
  | 0 => ()
  | n+1 => (false, zero n)
def add : (n : Nat) → V n → V n → V n
  | 0, _, _ => ()
  | n+1, u, v => (u.1 ^^ v.1, add n u.2 v.2)
theorem add_comm (n : Nat) (u v : V n) : add n u v = add n v u := by sorry
theorem add_assoc (n : Nat) (u v w : V n) : add n (add n u v) w = add n u (add n v w) := by sorry
theorem add_twice (n : Nat) (u v : V n) : add n (add n u v) v = u := by sorry
theorem eq_iff (n : Nat) (u v : V n) : add n u v = zero n ↔ u = v := by sorry
def vectors : (n : Nat) → (V n → Nat) → Nat
  | 0, f => f ()
  | n+1, f => vectors n (fun v => f (false,v)) + vectors n (fun v => f (true,v))
theorem vectors_translation (n : Nat) (u : V n) (f : V n → Nat) : vectors n (fun v => f (add n v u)) = vectors n f := by sorry
structure Projection (n : Nat) (x : V (n+1)) where
  map : V (n+1) → V n
  linear : ∀ u v, map (add (n+1) u v) = add n (map u) (map v)
  ker : ∀ u, map u = zero n ↔ u = zero (n+1) ∨ u = x
  scale : ∀ f, vectors (n+1) (fun u => f (map u)) = 2 * vectors n f
def first (n : Nat) (x : V n) : Projection n (true,x) where
  map u := if u.1 then add n u.2 x else u.2
  linear := by
    rintro ⟨a,u⟩ ⟨b,v⟩
    cases a <;> cases b <;> simp only [add, Bool.false_xor, Bool.true_xor, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    · rw [add_assoc]
    · rw [add_assoc, add_assoc, add_comm n x]
    · rw [add_assoc n u x, add_comm n x, add_twice]
  ker := by
    rintro ⟨b,v⟩
    rw [zero]
    cases b <;> simp [eq_iff]
  scale := by
    intro f
    rw [vectors]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [vectors_translation]
    exact (Nat.two_mul _).symm
def later (n : Nat) {x : V (n+1)} (p : Projection n x) : Projection (n+1) (false,x) where
  map u := (u.1,p.map u.2)
  linear := by
    intro u v
    change (u.1 ^^ v.1, p.map (add (n+1) u.2 v.2)) = (u.1 ^^ v.1, add n (p.map u.2) (p.map v.2))
    rw [p.linear]
  ker := by
    rintro ⟨b,v⟩
    change (b, p.map v) = (false, zero n) ↔ (b,v) = (false, zero (n+1)) ∨ (b,v) = (false,x)
    cases b <;> simp [p.ker]
  scale := by
    intro f
    rw [vectors, vectors.eq_2 n f]
    have h0 := p.scale (fun v => f (false,v))
    have h1 := p.scale (fun v => f (true,v))
    exact Eq.trans (congr (congrArg Nat.add h0) h1) (Nat.mul_add ..).symm
@[reducible] def Mat (r : Nat) : Nat → Type
  | 0 => Unit
  | c+1 => V r × Mat r c
def act (r : Nat) : (c : Nat) → Mat r c → V c → V r
  | 0, _, _ => zero r
  | c+1, m, z =>
    if z.1 then add r (act r c m.2 z.2) m.1 else act r c m.2 z.2
def spans (r c : Nat) (m : Mat r c) (y : V r) := ∃ z, act r c m z = y
def mapCols (r s : Nat) (f : V r → V s) : (c : Nat) → Mat r c → Mat s c
  | 0, _ => ()
  | c+1, m => (f m.1, mapCols r s f c m.2)
def matrices (r : Nat) : (c : Nat) → (Mat r c → Nat) → Nat
  | 0, f => f ()
  | c+1, f => vectors r (fun u => matrices r c (fun m => f (u,m)))
noncomputable def single (n : Nat) (x : V n) (a : Nat) (v : V n) := if v = x then a else 0
noncomputable def hits (r c : Nat) (y : V r) := matrices r c (fun m => if spans r c m y then 1 else 0)
def join (l : Nat) : (k : Nat) → V l → V k → V (l+k)
  | 0, w, _ => w
  | k+1, w, u => (u.1, join l k w u.2)
def stack (l k : Nat) : (c : Nat) → Mat l c → Mat k c → Mat (l+k) c
  | 0, _, _ => ()
  | c+1, m, t => (join l k m.1 t.1, stack l k c m.2 t.2)
noncomputable def restricted (k l c : Nat) := vectors k (fun y => matrices k c (fun t => matrices l c (fun m => if ∃ z, act l c m z = zero l ∧ act k c t z = y then 1 else 0)))
end Dicyclic.MatrixHit
end
section -- Conditioning
namespace Dicyclic.MatrixHit
open Classical
noncomputable section
set_option maxHeartbeats 800000
def full (r c : Nat) (m : Mat r c) := ∀ y : V r, spans r c m y
def bad (r c : Nat) := matrices r c (fun m => if full r c m then 0 else 1)
open Dicyclic.Tails Dicyclic.Variation
def prob (r c : Nat) (E : Mat r c → Prop) : Rat := (matrices r c (fun m => if E m then 1 else 0) : Rat) / ((2^(r*c) : Nat) : Rat)
def givenFull (r c : Nat) (E : Mat r c → Prop) : Rat := (matrices r c (fun m => if E m ∧ full r c m then 1 else 0) : Rat) / (matrices r c (fun m => if full r c m then 1 else 0) : Rat)
end
end Dicyclic.MatrixHit
end
section -- MatrixNull
namespace Dicyclic.MatrixHit
open Classical
noncomputable section
set_option maxHeartbeats 600000
def pad (m : Nat) : (n : Nat) → V m → V (m+n)
  | 0, x => x
  | n+1, x => (false, pad m n x)
def restrictCols (r m : Nat) : (n : Nat) → Mat r (m+n) → Mat r m
  | 0, M => M
  | n+1, M => restrictCols r m n M.2
def commonSize (l k m a b : Nat) (M : Mat l (m+a)) (N : Mat k (m+b)) : Nat := vectors m (fun x => if act l (m+a) M (pad m a x) = zero l ∧ act k (m+b) N (pad m b x) = zero k then 1 else 0)
def kerSize (r c : Nat) (M : Mat r c) : Nat := vectors c (fun x => if act r c M x = zero r then 1 else 0)
end
end Dicyclic.MatrixHit
end
section -- FlagCount
namespace Dicyclic.Flags
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.OrderTypes Dicyclic.Types
open scoped Classical
noncomputable section
variable {A : Type} [IntModule A] {H U V S : A → Prop} {x z : A}
def adjoin (S : A → Prop) (z : A) (x : A) := S x ∨ S (x-z)
theorem outside (s : Base S) (hz : ¬ S z) (x : A) (hx : S x) : ¬ S (x-z) := by sorry
def cut (S H : A → Prop) (x : A) := H x ∧ S (x+x)
def lifts (d : Domain A) (U V : A → Prop) := sz (predicates d) (realization U V)
def gauss (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => gauss (n-1) k * (2^n-1) / (2^(k+1)-1)
termination_by k => k
def subs (d : Domain A) (S T : A → Prop) (size : Nat) (U : A → Prop) := Base U ∧ (∀ x, S x → U x) ∧ (∀ x, U x → T x) ∧ sz d U = size
def classAt (d : Domain A) (E : A → Prop) (b c : Nat) (H : A → Prop) := Base H ∧ (∀ x, E x → H x) ∧ sz d (dbl H) = 2^b ∧ sz d (soc H) = 2^c
def weight (d : Domain A) (E : A → Prop) (b c : Nat) := (predicates d).sum (fun H => if classAt d E b c H then d.card / sz d H else 0)
def favorable (d : Domain A) (T : A → Prop) := d.sum (fun y => sz d (fun x => T ((x-y)+(x-y))))
end
end Dicyclic.Flags
end
section -- LiftRestricted
end
section -- CyclicLimits
end
section -- InternalBounds
namespace Dicyclic.InternalBounds
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.OrderTypes Dicyclic.Types Dicyclic.Flags
open scoped Classical
noncomputable section
variable {n m r b c : Nat}
def totalTo (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n+1 => totalTo f n + f (n+1)
def center (n : Nat) := n^2/4
def arc (n i : Nat) := 2^(i*(n-i))
variable {A B : Type} [IntModule A] [IntModule B]
def bump (k n i : Nat) := 2^((i+k)*(n-i))
end
end Dicyclic.InternalBounds
end
section -- Cover
end
section -- Intersection
namespace Dicyclic.Flags
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.OrderTypes Dicyclic.Types
open scoped Classical
noncomputable section
variable {A : Type} [IntModule A] {S V U T : A → Prop}
def transverse (d : Domain A) (S V T : A → Prop) (r : Nat) (U : A → Prop) := subs d S T r U ∧ meet U V = S
end
end Dicyclic.Flags
end
section -- RelativeFlags
namespace Dicyclic.RelativeFlags
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.InternalBounds
open scoped Classical
noncomputable section
variable {A : Type} [IntModule A] {D D' E S U U' V : A → Prop}
variable {b b' c m r a a' h j : Nat}
variable (d : Domain A)
def through (r a b : Nat) := if b=a then 0 else gauss (r-(a+1)) (b-(a+1))
def incidents (D E U : A → Prop) := sz d (fun x => E x ∧ ¬ D x ∧ U x)
def bad (D E S : A → Prop) (b : Nat) (U : A → Prop) := subs d D S (2^b) U ∧ meet U E ≠ D
def prob {X : Type} (d : Domain X) (s e : X → Prop) := (sz d (fun x => s x ∧ e x) : Rat) / (sz d s : Rat)
def cost (m r a b : Nat) := ((2^m*(2^(b-a)-1) : Nat) : Rat) / ((2^(r-a)-1 : Nat) : Rat)
end
end Dicyclic.RelativeFlags
end
section -- KernelFlags
namespace Dicyclic.KernelFlags
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.MatrixHit
open scoped Classical
noncomputable section
variable {A : Type} [IntModule A] {U S T : A → Prop} {m n r c b : Nat}
def unitDomain : Domain Unit := ⟨[()],by simp,fun u => by cases u; simp⟩
def boolDomain : Domain Bool := ⟨[false,true],by decide,fun u => by cases u <;> simp⟩
def vecDomain : (n : Nat) → Domain (V n)
  | 0 => unitDomain
  | n+1 => prodDomain boolDomain (vecDomain n)
def matDomain (r : Nat) : (c : Nat) → Domain (Mat r c)
  | 0 => unitDomain
  | c+1 => prodDomain (vecDomain r) (matDomain r c)
structure Basis (U : A → Prop) (c : Nat) where
  map : V c → A
  zero : map (MatrixHit.zero c) = 0
  add : ∀ x y, map (MatrixHit.add c x y) = map x + map y
  inj : Function.Injective map
  range : ∀ a, U a ↔ ∃ x, map x = a
def ker (e : Basis U c) (M : Mat r c) (a : A) := ∃ x, e.map x = a ∧ act r c M x = zero r
def invertible (r : Nat) := sz (matDomain r r) (fun F => Function.Injective (act r r F))
end
end Dicyclic.KernelFlags
end
section -- GaussianProducts
namespace Dicyclic.GaussianProducts
set_option maxHeartbeats 600000
open Dicyclic.Tails Dicyclic.Variation
def ways (n a b h : Nat) : Nat := Flags.gauss a h * Flags.gauss (n-a) (b-h) * 2^((a-h)*(b-h))
def chance (n a b h : Nat) : Rat := (ways n a b h : Rat) / (Flags.gauss n b : Rat)
def incl (n t a : Nat) : Rat := (Flags.gauss (n-t) a : Rat) / (Flags.gauss n a : Rat)
def supCount (n t a b : Nat) : Rat := (Flags.gauss n t : Rat) * incl n t a * incl n t b
open Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts Dicyclic.OrderTypes Dicyclic.Types
open Lean.Grind Dicyclic.Flags
end Dicyclic.GaussianProducts
end
section -- MomentLaw
namespace Dicyclic.MomentLaw
set_option maxHeartbeats 600000
open Dicyclic.Tails Dicyclic.Variation Dicyclic.Newton
def prev (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | k+1 => f k
def point (n k : Nat) : Rat := if n = k then 1 else 0
def basis : Nat → Nat → Rat
  | 0 => point 0
  | t+1 => fun k => prev (basis t) k - 2^t * basis t k
def poly (n : Nat) : Nat → Nat → Rat
  | 0 => fun _ => 0
  | t+1 => fun k => poly n t k + g n t * basis t k
def majorant (t : Nat) : Rat := (2:Rat)^(Bounds.tri t)
structure Law where
  radius : Nat
  w : Nat → Rat
  positive : ∀ i, 0 ≤ w i
namespace Law
variable (μ : Law)
def E (f : Nat → Rat) := sum (unsigned μ.radius) (fun i => μ.w i * f i)
def M (t : Nat) := μ.E (fun i => g i t)
def prob (k : Nat) := μ.E (fun i => point i k)
def approximation (t k : Nat) := μ.E (fun i => poly i t k)
end Law
def Together (f h : Nat → Rat) := ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → Close (f n) (h n) ε
def Matched (μ ν : Nat → Law) := ∀ t, Together (fun n => (μ n).M t) (fun n => (ν n).M t)
def Growth (μ : Nat → Law) := ∃ (K : Rat) (D : Nat), 0 < K ∧ ∀ n t, (μ n).M t * (2:Rat)^(3*t*t/4) ≤ K * (2:Rat)^(D*(t+1))
def Small (μ : Nat → Law) := ∀ ε : Rat, 0 < ε → ∃ T : Nat, ∀ t, T ≤ t → ∀ n, (μ n).M t * majorant t ≤ ε
def cut (v : Nat → Rat) (x : Rat) := ∃ ε : Rat, 0 < ε ∧ ∃ N : Nat, ∀ n, N ≤ n → x+ε < v n
def Regular (f : Nat → Rat) := ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ i j, N ≤ i → N ≤ j → Close (f i) (f j) ε
end Dicyclic.MomentLaw
end
section -- IntersectionLimit
namespace Dicyclic.IntersectionLimit
set_option maxHeartbeats 600000
open Dicyclic.Tails Dicyclic.Variation Dicyclic.GaussianProducts Dicyclic.MomentLaw
def H (x : Int) (j : Nat) := j + x.toNat
def K (x : Int) (j : Nat) := j + (-x).toNat
structure Range (n a b : Nat) (x : Int) (N : Nat) : Prop where
  ar : a ≤ n
  br : b ≤ n
  excess : (a:Int) + b - n = x
  lowA : N ≤ a
  lowB : N ≤ b
  coA : N ≤ n-a
  coB : N ≤ n-b
variable {n a b j L N : Nat} {x : Int}
variable {n a b j L N : Nat} {x : Int}
def bias (n a b : Nat) (x : Int) (j : Nat) : Rat := if H x j ≤ a ∧ H x j ≤ b then interFactor n a b (H x j) else 0
def term (n a b : Nat) (x : Int) (j : Nat) : Rat := if H x j ≤ a ∧ H x j ≤ b then chance n a b (H x j) else 0
variable {n a b j L N : Nat} {x : Int} {f : Nat → Rat}
def UnitTest (f : Nat → Rat) := ∀ h, 0 ≤ f h ∧ f h ≤ 1
def finite (n a b : Nat) (x : Int) (f : Nat → Rat) := sum (unsigned n) (fun j => term n a b x j * f (H x j))
def limitSum (x : Int) (f : Nat → Rat) (L : Nat) := P L * sum (unsigned L) (fun j => piTerm x.natAbs j * f (H x j))
variable {n a b j L N : Nat} {x : Int} {f : Nat → Rat}
def atom (n a b h : Nat) : Rat := if h ≤ a ∧ h ≤ b ∧ b-h ≤ n-a then chance n a b h else 0
def expect (n a b : Nat) (f : Nat → Rat) := sum (unsigned n) (fun h => atom n a b h * f h)
variable {n a b j L N M : Nat} {x : Int} {f : Nat → Rat}
def Expanding (n a b : Nat → Nat) (x : Int) := ∀ N, ∃ I, ∀ i, I ≤ i → Range (n i) (a i) (b i) x N
variable {r A B : Nat → Nat}
variable {n a b L N : Nat} {x : Int} {f : Nat → Rat} {r A B : Nat → Nat}
def powerTest (t h : Nat) : Rat := q (t*h)
def R (x : Int) (t : Nat) := limitSum x (powerTest t)
def Rcut (x : Int) (t : Nat) := cut (R x t)
def shifted (t j h : Nat) : Rat := q (t*(j+h))
end Dicyclic.IntersectionLimit
end
section -- MomentWeights
namespace Dicyclic.MomentWeights
set_option maxHeartbeats 600000
open Dicyclic.Tails Dicyclic.MomentLaw
def Q (z : Int) : Rat := q z.toNat / q (-z).toNat
def D (m t : Nat) (x : Int) (a : Nat) : Int := x*x + (2-(m:Int)-t)*x + ((m:Int)-2)*t + 2*((a:Int)*a+(x+1-m)*a)
abbrev Entry := Int → Nat → Int → Nat → Rat
def pair (m t : Nat) (x : Int) (a : Nat) (y : Int) (b : Nat) : Rat := Q ((D m t x a + D m t y b)/2) * (recip a * recip b)
def Parity (s t : Nat) (x y : Int) := (x-(t:Int)) % 2 = s ∧ (y-(t:Int)) % 2 = s
instance (s t : Nat) (x y : Int) : Decidable (Parity s t x y) := by unfold Parity; infer_instance
def cube (L : Nat) (f : Entry) := sum (signed L) fun x => sum (unsigned L) fun a => sum (signed L) fun y => sum (unsigned L) fun b => f x a y b
def restricted (s t : Nat) (f : Entry) : Entry := fun x a y b => if Parity s t x y then f x a y b else 0
end Dicyclic.MomentWeights
end
section -- NullLaw
namespace Dicyclic.NullLaw
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.Types Dicyclic.Flags Dicyclic.OrderTypes Dicyclic.KernelFlags
open Dicyclic.Variation Dicyclic.Tails Dicyclic.MatrixHit
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
variable {X Y X' Y' : Type}
def both (p : X → Prop) (q : Y → Prop) (a : X × Y) := p a.1 ∧ q a.2
theorem product_size (d : Domain X) (e : Domain Y) (p : X → Prop) (q : Y → Prop) : sz (prodDomain d e) (both p q) = sz d p * sz e q := by sorry
def joint (d : Domain X) (e : Domain Y) (p : X → Prop) (q : Y → Prop) (f : X → Y → Prop) : Rat := RelativeFlags.prob (prodDomain d e) (both p q) (fun a => f a.1 a.2)
theorem ratio_cancel (m n k : Nat) (hk : 0 < k) : ((m*k:Nat):Rat)/((n*k:Nat):Rat) = (m:Rat)/n := by sorry
theorem product_error (d : Domain X) (e : Domain Y) (p : X → Prop) (q : Y → Prop) (hp : 0 < sz d p) (hq : 0 < sz e q) (f : X → Y → Prop) : Close (joint d e p q f) (joint d e (fun _ => True) (fun _ => True) f) ((sz d (fun x => ¬ p x) : Rat)/d.card + (sz e (fun y => ¬ q y) : Rat)/e.card) := by sorry
theorem cross_iff {i j u v : Nat} (hu : 0 < u) (hv : 0 < v) : (i:Rat)/u = (j:Rat)/v ↔ i*v=j*u := by sorry
theorem joint_swap (d : Domain X) (e : Domain Y) (p : X → Prop) (q : Y → Prop) (f : X → Y → Prop) : joint d e p q f = joint e d q p (fun y x => f x y) := by sorry
theorem joint_map_right (d : Domain X) (e : Domain Y) (e' : Domain Y') (p : X → Prop) (q : Y → Prop) (q' : Y' → Prop) (hp : 0 < sz d p) (hq : 0 < sz e q) (hq' : 0 < sz e' q') (T : Y → Y') (H : ∀ g, RelativeFlags.prob e q (fun y => g (T y)) = RelativeFlags.prob e' q' g) (f : X → Y' → Prop) : joint d e p q (fun x y => f x (T y)) = joint d e' p q' f := by sorry
theorem joint_map (d : Domain X) (e : Domain Y) (d' : Domain X') (e' : Domain Y') (p : X → Prop) (q : Y → Prop) (p' : X' → Prop) (q' : Y' → Prop) (hp : 0 < sz d p) (hq : 0 < sz e q) (hp' : 0 < sz d' p') (hq' : 0 < sz e' q') (S : X → X') (T : Y → Y') (G : ∀ g, RelativeFlags.prob d p (fun x => g (S x)) = RelativeFlags.prob d' p' g) (H : ∀ g, RelativeFlags.prob e q (fun y => g (T y)) = RelativeFlags.prob e' q' g) (f : X' → Y' → Prop) : joint d e p q (fun x y => f (S x) (T y)) = joint d' e' p' q' f := by sorry
theorem bad_card (r c : Nat) : sz (matDomain r c) (fun M => ¬full r c M) = bad r c := by sorry
theorem good_pos {r c : Nat} (rc : r ≤ c) : 0 < sz (matDomain r c) (full r c) := by sorry
theorem ker_power (r c : Nat) (M : Mat r c) : ∃ j ≤ c, kerSize r c M = 2^j := by sorry
def nullity (r c : Nat) (M : Mat r c) := Nat.log2 (kerSize r c M)
theorem nullity_spec (r c : Nat) (M : Mat r c) : nullity r c M ≤ c ∧ kerSize r c M = 2 ^ nullity r c M := by sorry
def pmf (r c j : Nat) := MatrixHit.prob r c (fun M => nullity r c M = j)
theorem common_law (l k m a b : Nat) (P : Nat → Prop) : joint (matDomain k (m+b)) (matDomain l (m+a)) (fun _ => True) (fun _ => True) (fun N M => P (Nat.log2 (commonSize l k m a b M N))) = MatrixHit.prob (l+k) m (fun M => P (nullity (l+k) m M)) := by sorry
open Dicyclic.InternalBounds Dicyclic.MomentLaw
theorem pmf_nn (r m j : Nat) : 0 ≤ pmf r m j := by sorry
theorem total_cast (f : Nat → Nat) (m : Nat) : sum (unsigned m) (fun j => (f j : Rat)) = (totalTo f m : Rat) := by sorry
theorem pmf_weighted (r m : Nat) (f : Nat → Nat) : sum (unsigned m) (fun j => pmf r m j * (f j:Rat)) = (matrices r m (fun M => f (nullity r m M)) : Rat) / ((2^(r*m) : Nat):Rat) := by sorry
theorem pmf_total (r m : Nat) : sum (unsigned m) (pmf r m) = 1 := by sorry
def law (r m : Nat) : Law := ⟨m,pmf r m,pmf_nn r m⟩
def average (r m t : Nat) (x : Int) (L : Nat) := sum (unsigned m) (fun j => pmf r m j * (q (t*j) * IntersectionLimit.R (x-j) t L))
theorem regular_scale {f : Nat → Rat} (h : Regular f) {a : Rat} (ha : 0 ≤ a) : Regular (fun i => a * f i) := by sorry
theorem regular_sum (s : List X) {f : X → Nat → Rat} (h : ∀ x, Regular (f x)) : Regular (fun i => sum s (fun x => f x i)) := by sorry
theorem average_regular (r m t : Nat) (x : Int) : Regular (average r m t x) := by sorry
theorem mat_prob {r c : Nat} (E : Mat r c → Prop) : RelativeFlags.prob (matDomain r c) (full r c) E = givenFull r c E := by sorry
variable {A : Type} [IntModule A] {S U V : A → Prop} {m a b l k r c : Nat}
theorem sub_pos (e : Basis U c) (d : Domain A) (rc : r ≤ c) : 0 < sz (predicates d) (subs d (fun x => x=0) U (2^(c-r))) := by sorry
def lower (d : Domain A) (U : A → Prop) (b : Nat) := subs d (fun x => x=0) U (2^b)
def commonRank (d : Domain A) (S U V : A → Prop) := Nat.log2 (sz d (meet (meet U S) (meet V S)))
def commonProb (d : Domain A) (S U V : A → Prop) (i j : Nat) (E : Nat → Prop) := joint (predicates d) (predicates d) (lower d U i) (lower d V j) (fun T T' => E (commonRank d S T T'))
theorem common_error (d : Domain A) (s : Base S) (u : Base U) (v : Base V) (su : ∀ x, S x → U x) (sv : ∀ x, S x → V x) (wu : ∀ x, U x → W x) (wv : ∀ x, V x → W x) (hs : sz d S = 2^m) (hu : sz d U = 2^(m+a)) (hv : sz d V = 2^(m+b)) (hl : l ≤ m+a) (hk : k ≤ m+b) (E : Nat → Prop) : Close (commonProb d S U V (m+a-l) (m+b-k) E) (MatrixHit.prob (l+k) m (fun M => E (nullity (l+k) m M))) (q (m+a-l) + q (m+b-k)) := by sorry
end
end Dicyclic.NullLaw
end
section -- FlagMoments
namespace Dicyclic.FlagMoments
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.OrderTypes Dicyclic.Types Dicyclic.Flags Dicyclic.InternalBounds
open scoped Classical
noncomputable section
variable {A : Type} [IntModule A]
variable {E T S U V U' V' : A → Prop} {n m t a b c h : Nat}
def marks (d : Domain A) (E : A → Prop) (r t : Nat) (S : A → Prop) := t ≤ r ∧ subs d E W (2^(r-t)) S
def upperTriples (d : Domain A) (E : A → Prop) (m n t a b : Nat) := (predicates d).sum (fun S => if marks d E (m+n) t S then sz (predicates d) (subs d E S (2^(m+a))) * sz (predicates d) (subs d E S (2^(m+b))) else 0)
def vanishes (S T : A → Prop) (K : Fiber U' V') (H : Fiber U V) := ∀ x, T x → S (diff H.val K.val x)
end
end Dicyclic.FlagMoments
end
section -- NullMoments
namespace Dicyclic.NullMoments
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.KernelFlags
open Dicyclic.MatrixHit Dicyclic.NullLaw
open scoped Classical
noncomputable section
variable {A : Type} [IntModule A] {U S : A → Prop} {r m j : Nat}
theorem model (m : Nat) : ∃ (A : Type) (_ : IntModule A) (d : Domain A), d.card = 2^m ∧ ∀ x : A, W x := by sorry
theorem plane_count (d : Domain A) (u : Base U) (wu : ∀ x, U x → W x) (hu : sz d U = 2^m) (j : Nat) : sz (predicates d) (lower d U j) = gauss m j := by sorry
theorem factor_inclusion (e : Basis U m) {M : Mat j m} {N : Mat r m} (hm : full j m M) (he : ∀ a, ker e M a → ker e N a) : ∃ F : Mat r j, ∀ x, act r j F (act j m M x) = act r m N x := by sorry
theorem annihilation (e : Basis U m) (d : Domain A) (hj : j ≤ m) (s : lower d U j S) (r : Nat) : sz (matDomain r m) (fun N => ∀ x, S x → ker e N x) = 2^(r*(m-j)) := by sorry
theorem incidences (e : Basis U m) (d : Domain A) (hj : j ≤ m) (r : Nat) : matrices r m (fun N => gauss (nullity r m N) j) = gauss m j * 2^(r*(m-j)) := by sorry
theorem total (m j r : Nat) (hj : j ≤ m) : matrices r m (fun N => gauss (nullity r m N) j) = gauss m j * 2^(r*(m-j)) := by sorry
theorem expectation (m j r : Nat) (hj : j ≤ m) : Tails.sum (Tails.unsigned m) (fun i => pmf r m i * (Newton.g i j : Rat)) = (Newton.g m j : Rat) * Tails.q (j*r) := by sorry
theorem law_moment (m j r : Nat) (hj : j ≤ m) : (law r m).M j = (Newton.g m j : Rat) * Tails.q (j*r) := by sorry
end
end Dicyclic.NullMoments
end
section -- LiftMaps
namespace Dicyclic.LiftMaps
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.MatrixHit
open Dicyclic.KernelFlags Dicyclic.InternalBounds
open scoped Classical
noncomputable section
variable {A : Type} [IntModule A] {S U U' T P P' : A → Prop} {k c j r : Nat}
def coord (e : Basis S c) (a : A) := if h : S a then Classical.choose ((e.range _).mp h) else zero c
structure Target (T : A → Prop) (k : Nat) where
  map : A → V k
  plus : ∀ a b, W a → W b → map (a+b) = add k (map a) (map b)
  onto : ∀ y, ∃ a, W a ∧ map a = y
  kernel : ∀ x, W x → (map x = zero k ↔ T x)
namespace Target
variable (q : Target T k)
theorem eq_iff {a b : A} (ha : W a) (hb : W b) : q.map a = q.map b ↔ T (a-b) := by sorry
def rep (y : V k) := Classical.choose (q.onto y)
end Target
def reprMap (e : Basis S j) (q : Target T k) (N : Mat k j) (a : A) := q.rep (act k j N (coord e a))
theorem mod_linear (e : Basis S j) (q : Target T k) {f : A → A} (hf : ModMap S T f) : ∃ N : Mat k j, ∀ x, act k j N x = q.map (f (e.map x)) := by sorry
theorem linear_diff (H : Fiber U P) (K : Fiber U' P') : ModMap (Flags.meet U U') (SumMem P P') (diff H.val K.val) := by sorry
variable (e : Basis (Flags.meet U U') j) (q : Target (SumMem P P') k)
variable (H : Fiber U P) (K : Fiber U' P')
def matrix := Classical.choose (mod_linear e q (linear_diff H K))
def imageSize (M : Mat k j) := sz (vecDomain k) (spans k j M)
def loss (M : Mat k j) := k - (imageSize M).log2
def missed (d : Domain A) (r : Nat) (H K : A → Prop) := r - (sz d (soc (SumMem H K))).log2
def fiberDomain (d : Domain A) (U P : A → Prop) : Domain (Fiber U P) := restrict (predicates d) (realization U P)
def matrixMean (k j : Nat) (f : Nat → Nat) : Rat := (matrices k j (fun N => f (loss N)) : Rat) / ((2^(k*j) : Nat) : Rat)
end
end Dicyclic.LiftMaps
end
section -- KernelLaw
namespace Dicyclic.KernelLaw
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.MatrixHit
open Dicyclic.KernelFlags Dicyclic.LiftMaps Dicyclic.NullLaw
open Dicyclic.Tails Dicyclic.Variation
open scoped Classical
noncomputable section
variable {X Y : Type} {A : Type} [IntModule A] {S U T P P' : A → Prop}
variable {b b' c c' m n r j k : Nat}
set_option maxHeartbeats 600000
def rs (d : Domain X) := sum d.items
def sel (d : Domain X) (s : X → Prop) (f : X → Rat) := rs d (fun x => if s x then f x else 0)
def avg (d : Domain X) (s : X → Prop) (f : X → Rat) := sel d s f / (sz d s : Rat)
theorem sum_eq (l : List X) {f g : X → Rat} (h : ∀ x ∈ l, f x=g x) : sum l f = sum l g := by sorry
theorem sum_zero (l : List X) : sum l (fun _ => 0) = 0 := by sorry
theorem sum_swap (l : List X) (v : List Y) (f : X → Y → Rat) : sum l (fun x => sum v (f x)) = sum v (fun y => sum l (fun x => f x y)) := by sorry
theorem single (l : List X) (h : l.Nodup) (x : X) (hx : x ∈ l) (c : Rat) : sum l (fun y => if y=x then c else 0) = c := by sorry
theorem rs_eq (d : Domain X) {f g : X → Rat} (h : ∀ x, f x = g x) : rs d f = rs d g := by sorry
theorem rs_nat (d : Domain X) (f : X → Nat) : rs d (fun x => (f x : Rat)) = (d.sum f : Rat) := by sorry
theorem sel_norm (d : Domain X) (s : X → Prop) (f : X → Rat) : sel d s f = rs d (fun x => (ind s x : Rat) * f x) := by sorry
theorem sel_const (d : Domain X) (s : X → Prop) (a : Rat) : sel d s (fun _ => a) = (sz d s : Rat)*a := by sorry
theorem sel_congr (d : Domain X) (s : X → Prop) {f g : X → Rat} (h : ∀ x, s x → f x=g x) : sel d s f = sel d s g := by sorry
theorem sel_mono (d : Domain X) (s : X → Prop) {f g : X → Rat} (h : ∀ x, s x → f x≤g x) : sel d s f ≤ sel d s g := by sorry
theorem sel_mul (d : Domain X) (s : X → Prop) (f : X → Rat) (a : Rat) : sel d s (fun x => a*f x) = a*sel d s f := by sorry
theorem sel_add (d : Domain X) (s : X → Prop) (f g : X → Rat) : sel d s (fun x => f x+g x) = sel d s f + sel d s g := by sorry
theorem sel_swap (d : Domain X) (s : X → Prop) (e : Domain Y) (t : Y → Prop) (f : X → Y → Rat) : sel d s (fun x => sel e t (f x)) = sel e t (fun y => sel d s (fun x => f x y)) := by sorry
theorem sel_cast (d : Domain X) (s : X → Prop) (f : X → Nat) : sel d s (fun x => (f x : Rat)) = (d.sum (fun x => if s x then f x else 0) : Rat) := by sorry
theorem sel_one (d : Domain X) (s : X → Prop) : sel d s (fun _ => 1) = (sz d s : Rat) := by sorry
theorem sel_event (d : Domain X) (s t : X → Prop) : sel d s (fun x => if t x then 1 else 0) = (sz d (fun x => s x ∧ t x) : Rat) := by sorry
theorem avg_unit (d : Domain X) (s : X → Prop) {f : X → Rat} (h : ∀ x, s x → 0 ≤ f x ∧ f x ≤ 1) : 0 ≤ avg d s f ∧ avg d s f ≤ 1 := by sorry
theorem avg_event (d : Domain X) (s t : X → Prop) : avg d s (fun x => if t x then 1 else 0) = RelativeFlags.prob d s t := by sorry
theorem avg_constant (d : Domain X) (s : X → Prop) (a : Rat) (hp : 0 < sz d s) : avg d s (fun _ => a) = a := by sorry
theorem avg_close (d : Domain X) (s : X → Prop) {f : X → Rat} {c ε : Rat} (h : ∀ x, s x → Close (f x) c ε) (hp : 0 < sz d s) : Close (avg d s f) c ε := by sorry
theorem unsigned_list (m : Nat) : (unsigned m).Nodup ∧ ∀ i, i ∈ unsigned m ↔ i ≤ m := by sorry
theorem sel_swap_sum (d : Domain X) (s : X → Prop) (l : List Y) (f : X → Y → Rat) : sel d s (fun x => sum l (f x)) = sum l (fun y => sel d s (fun x => f x y)) := by sorry
theorem histogram (d : Domain X) (s : X → Prop) (v : X → Nat) (hv : ∀ x, s x → v x ≤ r) (f : Nat → Rat) : avg d s (fun x => f (v x)) = sum (unsigned r) (fun i => f i * RelativeFlags.prob d s (fun x => v x = i)) := by sorry
theorem tv_left {g h : Nat → Rat} {ε : Rat} (r : Nat) (ht : ∀ P : Nat → Prop, sum (unsigned r) (fun i => (if P i then 1 else 0) * g i) ≤ sum (unsigned r) (fun i => (if P i then 1 else 0) * h i) + ε) {f : Nat → Rat} (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) : sum (unsigned r) (fun i => f i*g i) ≤ sum (unsigned r) (fun i => f i*h i) + ε := by sorry
theorem tv_weighted (d : Domain X) (e : Domain Y) (s : X → Prop) (t : Y → Prop) (v : X → Nat) (w : Y → Nat) (hv : ∀ x, s x → v x ≤ r) (hw : ∀ y, t y → w y ≤ r) {ε : Rat} (ht : ∀ P : Nat → Prop, Close (RelativeFlags.prob d s (fun x => P (v x))) (RelativeFlags.prob e t (fun y => P (w y))) ε) {f : Nat → Rat} (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) : Close (avg d s (fun x => f (v x))) (avg e t (fun y => f (w y))) ε := by sorry
theorem sel_product (d : Domain X) (e : Domain Y) (s : X → Prop) (t : Y → Prop) (f : X → Y → Rat) : sel (prodDomain d e) (both s t) (fun a => f a.1 a.2) = sel d s (fun x => sel e t (f x)) := by sorry
def UnitTest (f : Nat → Rat) := ∀ i, 0 ≤ f i ∧ f i ≤ 1
def lastMap (f : Nat → Rat) (k j : Nat) := avg (matDomain k j) (fun _ => True) (fun N => f (loss N))
def experiment (f : Nat → Rat) (k l c : Nat) := avg (matDomain l c) (fun _ => True) (fun M => lastMap f k (nullity l c M))
def trial (p : Params) (f : Nat → Rat) : Kernel := fun i j u v t => experiment f (p.k j v t) (p.gap i j+p.gap u v) (p.cols j v t)
theorem last_unit {f : Nat → Rat} (hf : UnitTest f) (k : Nat) : UnitTest (lastMap f k) := by sorry
theorem trial_unit {f : Nat → Rat} (hf : UnitTest f) (p : Params) : Test (trial p f) := by sorry
theorem matrix_prob (r c : Nat) (P : Mat r c → Prop) : RelativeFlags.prob (matDomain r c) (fun _ => True) P = MatrixHit.prob r c P := by sorry
theorem last_nat (f : Nat → Nat) (k j : Nat) : lastMap (fun x => (f x : Rat)) k j = matrixMean k j f := by sorry
def fixed (d : Domain A) (P P' : A → Prop) (b b' k : Nat) (f : Nat → Rat) := avg (prodDomain (predicates d) (predicates d)) (both (lower d P b) (lower d P' b')) (fun z => lastMap f k (sz d (Flags.meet z.1 z.2)).log2)
theorem fixed_unit (d : Domain A) (P P' : A → Prop) (b b' k : Nat) {f : Nat → Rat} (hf : UnitTest f) : 0 ≤ fixed d P P' b b' k f ∧ fixed d P P' b b' k f ≤ 1 := by sorry
theorem full_meet (d : Domain A) (h : lower d P b S) (h' : lower d P' b' T) : commonRank d (Flags.meet P P') S T = (sz d (Flags.meet S T)).log2 := by sorry
theorem fixed_error (d : Domain A) (p : Base P) (p' : Base P') (wp : ∀ x, P x → W x) (wp' : ∀ x, P' x → W x) (hp : sz d P = 2^c) (hp' : sz d P' = 2^c') (hm : sz d (Flags.meet P P') = 2^m) (bc : b ≤ c) (bc' : b' ≤ c') (k : Nat) {f : Nat → Rat} (hf : UnitTest f) : Close (fixed d P P' b b' k f) (experiment f k (c-b+(c'-b')) m) (q b+q b') := by sorry
end
end Dicyclic.KernelLaw
end
section -- FlagScale
namespace Dicyclic.FlagScale
set_option maxHeartbeats 600000
open Dicyclic.Tails Dicyclic.Variation Dicyclic.GaussianProducts Dicyclic.MomentWeights
def flagCount (n m b c : Nat) : Nat := Flags.gauss n (c-m) * Flags.gauss c b * 2^(b*(n+m-c)+2*(n+m)-b-c)
def base (p : Params) (n : Nat) : Int :=
  let u : Int := (r p n / 2 : Nat)
  let v := u + p.d
  (u+1)*((r p n:Int)-u) + (v-m p+1)*((r p n:Int)-v)
def scale (p : Params) (n : Nat) : Rat := Q (-(base p n + base p n)) * recip n
def w (n m b c : Nat) := (c-m)*(n-(c-m)) + b*(c-b) + (b*(n+m-c)+2*(n+m)-b-c)
end Dicyclic.FlagScale
end
section -- FlagLaw
namespace Dicyclic.FlagLaw
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.MatrixHit
open Dicyclic.KernelFlags Dicyclic.LiftMaps Dicyclic.NullLaw Dicyclic.KernelLaw
open Dicyclic.Tails Dicyclic.Variation Dicyclic.GaussianProducts Dicyclic.FlagScale
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
variable {X A : Type} [IntModule A] {H K U V E P P' : A → Prop}
variable {b b' c c' l k h : Nat}
abbrev Pair (A : Type) := (A → Prop) × (A → Prop)
def pairsOf (d : Domain A) := prodDomain (predicates d) (predicates d)
def upper (d : Domain A) (E : A → Prop) (c : Nat) := subs d E W (2^c)
def upperPair (d : Domain A) (E : A → Prop) (c c' l : Nat) (z : Pair A) := upper d E c z.1 ∧ upper d E c' z.2 ∧ sz d (Flags.meet z.1 z.2) = 2^l
def outerAvg (d : Domain A) (E : A → Prop) (b c b' c' l k : Nat) (f : Nat → Rat) := avg (pairsOf d) (upperPair d E c c' l) (fun z => fixed d z.1 z.2 b b' k f)
def corrected (p : Params) (n : Nat) (d : Domain A) (E : A → Prop) (f : Nat → Rat) : Kernel := fun i j u v t => outerAvg d E (B p n i).toNat (C p n j).toNat (B p n u).toNat (C p n v).toNat (p.cols j v t) (p.k j v t) f
theorem corrected_test (p : Params) (n : Nat) (d : Domain A) (E : A → Prop) {f : Nat → Rat} (hf : UnitTest f) : Test (corrected p n d E f) := by sorry
structure Level (n m b c b' c' l k : Nat) : Prop where
  bc : b ≤ c
  bc' : b' ≤ c'
  ml : m ≤ l
  lc : l ≤ c
  lc' : l ≤ c'
  kr : k ≤ n+m
  rank : c+c'-l = n+m-k
variable {n m : Nat}
theorem level_of_valid {p : Params} {i j u v : Int} {t : Nat} (hp : Variation.r p n % 2 = p.s) (hv : valid p n i j u v t) (hi : p.ok i j) (hu : p.ok u v) : Level n (Variation.m p) (B p n i).toNat (C p n j).toNat (B p n u).toNat (C p n v).toNat (p.cols j v t) (p.k j v t) := by sorry
theorem upper_card (d : Domain A) (e : Base E) (we : ∀ x, E x → W x) (me : sz d E = 2^m) (hw : sz d W = 2^(n+m)) (g : Level n m b c b' c' l k) : sz (pairsOf d) (upperPair d E c c' l) = Flags.gauss n (c-m) * ways n (c-m) (c'-m) (l-m) := by sorry
theorem upper_pos (d : Domain A) (e : Base E) (we : ∀ x, E x → W x) (me : sz d E = 2^m) (hw : sz d W = 2^(n+m)) (g : Level n m b c b' c' l k) : 0 < sz (pairsOf d) (upperPair d E c c' l) := by sorry
theorem corrected_coupled {p : Params} (d : Domain A) (e : Base E) (we : ∀ x, E x → W x) (me : sz d E = 2^(Variation.m p)) (hw : sz d W = 2^(Variation.r p n)) (hp : Variation.r p n % 2 = p.s) {f : Nat → Rat} (hf : UnitTest f) : Coupled p n (corrected p n d E f) (trial p f) := by sorry
def stratum (d : Domain A) (E : A → Prop) (b c b' c' l : Nat) (z : Pair A) := classAt d E b c z.1 ∧ classAt d E b' c' z.2 ∧ sz d (Flags.meet (soc z.1) (soc z.2)) = 2^l
def upperOf (z : Pair A) : Pair A := (soc z.1,soc z.2)
def lowerOf (z : Pair A) : Pair A := (dbl z.1,dbl z.2)
def weightAt (d : Domain A) (r : Nat) (f : Nat → Nat) (z : Pair A) := d.card / sz d z.1 * (d.card / sz d z.2 * f (missed d r z.1 z.2))
def cell (d : Domain A) (E : A → Prop) (r b c b' c' l : Nat) (f : Nat → Nat) := (pairsOf d).sum (fun z => if stratum d E b c b' c' l z then weightAt d r f z else 0)
theorem split_flag (d : Domain A) (four : ∀ x : A, W (x+x)) (we : ∀ x, E x → W x) : (dbl H = U ∧ soc H = P ∧ classAt d E b c H) ↔ (upper d E c P ∧ lower d P b U ∧ realization U P H) := by sorry
theorem split_pair (d : Domain A) (four : ∀ x : A, W (x+x)) (we : ∀ x, E x → W x) (x y z : Pair A) : (lowerOf z = y ∧ upperOf z = x ∧ stratum d E b c b' c' l z) ↔ (upperPair d E c c' l x ∧ both (lower d x.1 b) (lower d x.2 b') y ∧ both (realization y.1 x.1) (realization y.2 x.2) z) := by sorry
def perLift (d : Domain A) (r : Nat) (f : Nat → Nat) (x y : Pair A) := (pairsOf d).sum (fun z => if both (realization y.1 x.1) (realization y.2 x.2) z then weightAt d r f z else 0)
theorem cell_split (d : Domain A) (four : ∀ x : A, W (x+x)) (we : ∀ x, E x → W x) (r b c b' c' l : Nat) (f : Nat → Nat) : cell d E r b c b' c' l f = (pairsOf d).sum (fun x => if upperPair d E c c' l x then (pairsOf d).sum (fun y => if both (lower d x.1 b) (lower d x.2 b') y then perLift d r f x y else 0) else 0) := by sorry
theorem index (d : Domain A) (four : ∀ x : A, W (x+x)) (onto : ∀ z : A, W z → ∃ x, x+x=z) {r : Nat} (hw : sz d W = 2^r) (hp : upper d E c P) (hu : lower d P b U) (hh : realization U P H) (bc : b ≤ c) (cr : c ≤ r) : d.card / sz d H = 2^(2*r-b-c) := by sorry
theorem perLift_restrict (d : Domain A) (r : Nat) (f : Nat → Nat) (x y : Pair A) : perLift d r f x y = (fiberDomain d y.1 x.1).sum fun H => (fiberDomain d y.2 x.2).sum fun K => weightAt d r f (H.val,K.val) := by sorry
def multiplicity (r b c : Nat) := 2^(b*(r-c)+2*r-b-c)
theorem perLift_eval (d : Domain A) (four : ∀ x : A, W (x+x)) (onto : ∀ z : A, W z → ∃ x, x+x=z) (hw : sz d W = 2^(n+m)) (g : Level n m b c b' c' l k) (f : Nat → Nat) (x y : Pair A) (hx : upperPair d E c c' l x) (hy : both (lower d x.1 b) (lower d x.2 b') y) : (perLift d (n+m) f x y : Rat) = ((multiplicity (n+m) b c : Rat)*multiplicity (n+m) b' c') * lastMap (fun i => (f i : Rat)) k (sz d (Flags.meet y.1 y.2)).log2 := by sorry
theorem lower_size (d : Domain A) (hp : upper d E c P) (bc : b ≤ c) : sz (predicates d) (lower d P b) = Flags.gauss c b := by sorry
theorem sel_average (d : Domain X) (s : X → Prop) (f : X → Rat) (hp : 0 < sz d s) : sel d s f = (sz d s : Rat)*avg d s f := by sorry
theorem lower_mass (d : Domain A) (hp : upper d E c P) (hp' : upper d E c' P') (bc : b ≤ c) (bc' : b' ≤ c') (k : Nat) (f : Nat → Rat) : sel (pairsOf d) (both (lower d P b) (lower d P' b')) (fun y => lastMap f k (sz d (Flags.meet y.1 y.2)).log2) = ((Flags.gauss c b : Rat)*Flags.gauss c' b') * fixed d P P' b b' k f := by sorry
theorem cell_eval (d : Domain A) (four : ∀ x : A, W (x+x)) (onto : ∀ z : A, W z → ∃ x, x+x=z) (e : Base E) (we : ∀ x, E x → W x) (me : sz d E = 2^m) (hw : sz d W = 2^(n+m)) (g : Level n m b c b' c' l k) (f : Nat → Nat) : (cell d E (n+m) b c b' c' l f : Rat) = (flagCount n m b c : Rat)*flagCount n m b' c' * chance n (c-m) (c'-m) (l-m) * outerAvg d E b c b' c' l k (fun i => (f i : Rat)) := by sorry
theorem corrected_one {p : Params} (d : Domain A) (e : Base E) (we : ∀ x, E x → W x) (me : sz d E = 2^(Variation.m p)) (hw : sz d W = 2^(Variation.r p n)) (hp : Variation.r p n % 2 = p.s) {i j u v : Int} {t : Nat} (hv : valid p n i j u v t) (hi : p.ok i j) (hu : p.ok u v) : corrected p n d E (fun _ => 1) i j u v t = 1 := by sorry
theorem corrected_linear {p : Params} (d : Domain A) (E : A → Prop) {f g : Nat → Rat} {a : Rat} (hf : ∀ x, x ≤ Variation.r p n → f x=a*g x) {j v : Int} {t : Nat} (hk : p.k j v t ≤ Variation.r p n) (i u : Int) : corrected p n d E f i j u v t = a * corrected p n d E g i j u v t := by sorry
def atLevel (p : Params) (n : Nat) (i j u v : Int) (t : Nat) := valid p n i j u v t ∧ p.ok i j ∧ p.ok u v
def levelTest (p : Params) (n : Nat) (d : Domain A) (E : A → Prop) (f : Nat → Nat) : Kernel := fun i j u v t => if atLevel p n i j u v t then (cell d E (Variation.r p n) (B p n i).toNat (C p n j).toNat (B p n u).toNat (C p n v).toNat (p.cols j v t) f : Rat) else 0
theorem mass_zero {p : Params} {i j u v : Int} {t : Nat} (hx : ¬ atLevel p n i j u v t) : finiteWeight p n i j u v t = 0 := by sorry
theorem level_test {p : Params} (d : Domain A) (four : ∀ x : A, W (x+x)) (onto : ∀ z : A, W z → ∃ x, x+x=z) (e : Base E) (we : ∀ x, E x → W x) (me : sz d E = 2^(Variation.m p)) (hw : sz d W = 2^(Variation.r p n)) (hp : Variation.r p n % 2 = p.s) (f : Nat → Nat) (i j u v : Int) (t : Nat) : levelTest p n d E f i j u v t = scale p n * weightTest (finiteWeight p n) (corrected p n d E (fun i => (f i : Rat))) i j u v t := by sorry
end
end Dicyclic.FlagLaw
end
