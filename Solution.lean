module

public import FoundationsB

@[expose] public section
section -- NullLaw

/-! The distribution of the common part in the forced subspace. Conditional
sampling of two arbitrary lower spaces and a single unconditioned matrix
are compared for every subset of possible nullities. -/
namespace Dicyclic.NullLaw
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.Types Dicyclic.Flags Dicyclic.OrderTypes Dicyclic.KernelFlags
open Dicyclic.Variation Dicyclic.Tails Dicyclic.MatrixHit
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

variable {X Y X' Y' : Type}

def both (p : X → Prop) (q : Y → Prop) (a : X × Y) := p a.1 ∧ q a.2

theorem product_size (d : Domain X) (e : Domain Y) (p : X → Prop) (q : Y → Prop) :
    sz (prodDomain d e) (both p q) = sz d p * sz e q := by
  unfold sz
  rw [product_sum d e,← d.mulRight]
  apply d.congr
  intro x
  rw [← e.mulLeft]
  apply e.congr
  intro y
  by_cases hx : p x <;> by_cases hy : q y <;> simp [ind,both,hx,hy]

def joint (d : Domain X) (e : Domain Y) (p : X → Prop) (q : Y → Prop)
    (f : X → Y → Prop) : Rat :=
  RelativeFlags.prob (prodDomain d e) (both p q) (fun a => f a.1 a.2)

theorem ratio_cancel (m n k : Nat) (hk : 0 < k) :
    ((m*k:Nat):Rat)/((n*k:Nat):Rat) = (m:Rat)/n := by
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.div_def,Rat.div_def,Rat.inv_mul_rev]
  have := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr hk))
  grind

theorem product_error (d : Domain X) (e : Domain Y) (p : X → Prop) (q : Y → Prop)
    (hp : 0 < sz d p) (hq : 0 < sz e q) (f : X → Y → Prop) :
    Close (joint d e p q f) (joint d e (fun _ => True) (fun _ => True) f)
      ((sz d (fun x => ¬ p x) : Rat)/d.card + (sz e (fun y => ¬ q y) : Rat)/e.card) := by
  have hv := Nat.lt_of_lt_of_le hp (sz_le d p)
  have h := RelativeFlags.conditional_error (prodDomain d e)
    (s := both (fun _ => True) q) (t := both p q) (fun _ h => ⟨trivial,h.2⟩)
    (by rw [product_size]; exact Nat.mul_pos hp hq) (fun a => f a.1 a.2)
  have h' := RelativeFlags.conditional_error (prodDomain d e)
    (s := both (fun _ => True) (fun _ => True)) (t := both (fun _ => True) q)
    (fun _ _ => ⟨trivial,trivial⟩)
    (by rw [product_size,sz_full]; exact Nat.mul_pos hv hq) (fun a => f a.1 a.2)
  have b : (fun a : X × Y => both (fun _ => True) q a ∧ ¬ both p q a) =
      both (fun x => ¬ p x) q := by
    funext a
    unfold both
    grind
  have b' : (fun a : X × Y => both (fun _ => True) (fun _ => True) a ∧
      ¬ both (fun _ => True) q a) = both (fun _ => True) (fun y => ¬q y) := by
    funext a
    simp [both]
  dsimp only at h h'
  rw [b,product_size,product_size,sz_full,ratio_cancel _ _ _ hq] at h
  rw [b',product_size,product_size,sz_full,sz_full,Nat.mul_comm d.card,
    Nat.mul_comm d.card,ratio_cancel _ _ _ hv] at h'
  exact Close.trans h h'

theorem cross_iff {i j u v : Nat} (hu : 0 < u) (hv : 0 < v) :
    (i:Rat)/u = (j:Rat)/v ↔ i*v=j*u := by
  constructor
  · intro h
    have e := congrArg (fun x : Rat => x * ((u:Rat)*v)) h
    rw [← Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hu)),
      Rat.mul_comm (u:Rat),← Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hv)),
      ← Rat.natCast_mul,← Rat.natCast_mul] at e
    exact Rat.natCast_inj.mp e
  · intro h
    exact Rat.le_antisymm (RelativeFlags.ratio_le hu hv (Nat.le_of_eq h))
      (RelativeFlags.ratio_le hv hu (Nat.le_of_eq h.symm))

theorem joint_swap (d : Domain X) (e : Domain Y) (p : X → Prop) (q : Y → Prop)
    (f : X → Y → Prop) : joint d e p q f = joint e d q p (fun y x => f x y) := by
  unfold joint RelativeFlags.prob
  rw [product_size,product_size,Nat.mul_comm (sz d p)]
  congr 2
  unfold sz
  rw [product_sum d e,product_sum e d,d.swap]
  apply e.congr
  intro y
  apply d.congr
  intro x
  simp [ind,both,and_comm]

theorem joint_map_right (d : Domain X) (e : Domain Y) (e' : Domain Y')
    (p : X → Prop) (q : Y → Prop) (q' : Y' → Prop)
    (hp : 0 < sz d p) (hq : 0 < sz e q) (hq' : 0 < sz e' q')
    (T : Y → Y') (H : ∀ g, RelativeFlags.prob e q (fun y => g (T y)) = RelativeFlags.prob e' q' g)
    (f : X → Y' → Prop) : joint d e p q (fun x y => f x (T y)) = joint d e' p q' f := by
  unfold joint RelativeFlags.prob
  rw [product_size,product_size]
  apply (cross_iff (Nat.mul_pos hp hq) (Nat.mul_pos hp hq')).mpr
  rw [Nat.mul_comm (sz d p),Nat.mul_comm (sz d p),← Nat.mul_assoc,← Nat.mul_assoc]
  apply congrArg (· * sz d p)
  unfold sz
  rw [product_sum d e,product_sum d e',← d.mulRight,← d.mulRight]
  apply d.congr
  intro x
  have he := (cross_iff hq hq').mp (H (f x))
  by_cases hx : p x
  · refine Eq.trans ?_ (Eq.trans he ?_)
    · apply congrArg (· * sz e' q')
      apply e.congr
      intro y
      simp [ind,both,hx]
    · apply congrArg (· * sz e q)
      apply e'.congr
      intro y
      simp [ind,both,hx]
  · simp [ind,both,hx,Domain.const]

theorem joint_map (d : Domain X) (e : Domain Y) (d' : Domain X') (e' : Domain Y')
    (p : X → Prop) (q : Y → Prop) (p' : X' → Prop) (q' : Y' → Prop)
    (hp : 0 < sz d p) (hq : 0 < sz e q) (hp' : 0 < sz d' p') (hq' : 0 < sz e' q')
    (S : X → X') (T : Y → Y')
    (G : ∀ g, RelativeFlags.prob d p (fun x => g (S x)) = RelativeFlags.prob d' p' g)
    (H : ∀ g, RelativeFlags.prob e q (fun y => g (T y)) = RelativeFlags.prob e' q' g)
    (f : X' → Y' → Prop) :
    joint d e p q (fun x y => f (S x) (T y)) = joint d' e' p' q' f := by
  rw [joint_map_right d e e' p q q' hp hq hq' T H (fun x y => f (S x) y),
      joint_swap, joint_map_right e' d d' q' p p' hq' hp hp' S G (fun y x => f x y),joint_swap]


theorem bad_card (r c : Nat) :
    sz (matDomain r c) (fun M => ¬full r c M) = bad r c := by
  rw [sz,mat_sum]
  unfold bad
  apply congrArg (matrices r c)
  funext M
  by_cases h : full r c M <;> simp [ind,h]

theorem good_pos {r c : Nat} (rc : r ≤ c) :
    0 < sz (matDomain r c) (full r c) := by
  have e := sz_remove (matDomain r c) (q := full r c) (p := fun _ => True) (fun _ _ => trivial)
  simp only [sz_full,mat_card,true_and,bad_card] at e
  have := full_positive _ _ rc
  omega

theorem ker_power (r c : Nat) (M : Mat r c) : ∃ j ≤ c, kerSize r c M = 2^j := by
  induction c with
  | zero => exact ⟨0,Nat.le_refl _,by simp [kerSize,vectors,act]⟩
  | succ c ih =>
    obtain ⟨j,hj,he⟩ := ih M.2
    unfold kerSize at *
    rw [vectors]
    simp only [act,Bool.false_eq_true,ite_false,ite_true,eq_iff,he]
    by_cases h : spans r c M.2 M.1
    · obtain ⟨y,hy⟩ := h
      have et := vectors_translation c y
        (fun x => if act r c M.2 x = zero r then 1 else 0)
      simp only [act_add,hy,eq_iff,he] at et
      exact ⟨j+1,by omega,by rw [et,Nat.pow_succ,Nat.mul_two]⟩
    · refine ⟨j, by omega, ?_⟩
      have hn : ∀ x, act r c M.2 x ≠ M.1 := fun x hx => h ⟨x,hx⟩
      simp [hn,vectors_const]

def nullity (r c : Nat) (M : Mat r c) := Nat.log2 (kerSize r c M)

theorem nullity_spec (r c : Nat) (M : Mat r c) :
    nullity r c M ≤ c ∧ kerSize r c M = 2 ^ nullity r c M := by
  obtain ⟨j,hj,he⟩ := ker_power r c M
  rw [nullity,he,Nat.log2_two_pow]
  exact ⟨hj,rfl⟩

def pmf (r c j : Nat) := MatrixHit.prob r c (fun M => nullity r c M = j)

theorem common_law (l k m a b : Nat) (P : Nat → Prop) :
    joint (matDomain k (m+b)) (matDomain l (m+a)) (fun _ => True) (fun _ => True)
      (fun N M => P (Nat.log2 (commonSize l k m a b M N))) =
        MatrixHit.prob (l+k) m (fun M => P (nullity (l+k) m M)) := by
  rw [joint,RelativeFlags.prob,product_size,sz_full,sz_full,mat_card,mat_card]
  rw [sz,product_sum (matDomain k (m+b)) (matDomain l (m+a))]
  simp only [ind,both,and_self,true_and,mat_sum,common_ker]
  rw [matrices_restrict_stack l k m a b
      (fun M => if P (Nat.log2 (kerSize (l+k) m M)) then 1 else 0),
    Nat.mul_comm (2^(l*a+k*b)), ← Nat.pow_add,
    show k*(m+b)+l*(m+a)=(l+k)*m+(l*a+k*b) by grind, Nat.pow_add 2 ((l+k)*m),ratio_cancel _ _ _ (Nat.two_pow_pos _)]
  rfl


open Dicyclic.InternalBounds Dicyclic.MomentLaw

theorem pmf_nn (r m j : Nat) : 0 ≤ pmf r m j := by
  rw [pmf,MatrixHit.prob]
  have hp := Rat.natCast_pos.mpr (Nat.two_pow_pos (r*m))
  apply Rat.le_of_mul_le_mul_right _ hp
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hp),Rat.zero_mul]
  exact Rat.natCast_nonneg

theorem total_cast (f : Nat → Nat) (m : Nat) :
    sum (unsigned m) (fun j => (f j : Rat)) = (totalTo f m : Rat) := by
  induction m with
  | zero => simp [unsigned,sum,totalTo,Rat.add_zero]
  | succ m ih => rw [unsigned,sum,ih,totalTo,Rat.natCast_add,Rat.add_comm]

theorem pmf_weighted (r m : Nat) (f : Nat → Nat) :
    sum (unsigned m) (fun j => pmf r m j * (f j:Rat)) =
    (matrices r m (fun M => f (nullity r m M)) : Rat) / ((2^(r*m) : Nat):Rat) := by
  let d := matDomain r m
  let g (M : Mat r m) (j : Nat) := if j=nullity r m M then f j else 0
  have e (j : Nat) : pmf r m j * (f j:Rat) =
      (d.sum (fun M => g M j) : Rat) * (((2^(r*m) : Nat):Rat))⁻¹ := by
    rw [pmf,MatrixHit.prob,Rat.div_def,← mat_sum]
    have hg : d.sum (fun M => g M j) =
        d.sum (fun M => if nullity r m M = j then 1 else 0) * f j := by
      rw [← d.mulRight]
      apply d.congr
      intro M
      by_cases h : nullity r m M = j <;> unfold g <;> split <;> grind
    rw [hg,Rat.natCast_mul]
    unfold d
    grind
  simp only [e]
  rw [sum_right,total_cast,total_sum d g,Rat.div_def,← mat_sum]
  have he : d.sum (fun M => totalTo (g M) m) = d.sum (fun M => f (nullity r m M)) :=
    d.congr fun M => total_single f (nullity_spec _ _ M).1
  rw [he]

theorem pmf_total (r m : Nat) : sum (unsigned m) (pmf r m) = 1 := by
  have h := pmf_weighted r m (fun _ => 1)
  simp only [Rat.natCast_ofNat,Rat.mul_one,matrices_const,Nat.mul_one] at h
  rw [h,Rat.div_def,Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.two_pow_pos _)))]

def law (r m : Nat) : Law := ⟨m,pmf r m,pmf_nn r m⟩

def average (r m t : Nat) (x : Int) (L : Nat) :=
  sum (unsigned m) (fun j => pmf r m j * (q (t*j) * IntersectionLimit.R (x-j) t L))

theorem regular_scale {f : Nat → Rat} (h : Regular f) {a : Rat} (ha : 0 ≤ a) :
    Regular (fun i => a * f i) := by
  intro ε he
  have hp : 0 < a+1 := by grind
  have hb : 0 < ε/(a+1) := (Rat.lt_div_iff hp).mpr (by grind)
  obtain ⟨N,hN⟩ := h (ε/(a+1)) hb
  refine ⟨N, fun i j hi hj => ?_⟩
  apply ((hN i j hi hj).scale ha).enlarge
  have := Rat.div_mul_cancel (a := ε) (Rat.ne_of_gt hp)
  grind

theorem regular_sum (s : List X) {f : X → Nat → Rat} (h : ∀ x, Regular (f x)) :
    Regular (fun i => sum s (fun x => f x i)) := by
  induction s with
  | nil => exact fun ε he => ⟨0, fun _ _ _ _ => by simp [sum,Close,Rat.zero_add,Rat.le_of_lt he]⟩
  | cons x xs ih =>
    intro ε he
    obtain ⟨N,hN⟩ := h x (ε/2) (by grind)
    obtain ⟨M,hM⟩ := ih (ε/2) (by grind)
    refine ⟨N+M,fun i j hi hj => ?_⟩
    have h1 := hN i j (by omega) (by omega)
    have h2 := hM i j (by omega) (by omega)
    simp only [sum]
    unfold Close at *
    grind

theorem average_regular (r m t : Nat) (x : Int) : Regular (average r m t x) :=
  regular_sum (unsigned m) (fun j => regular_scale
    (regular_scale (IntersectionLimit.R_regular (x-j) t) (q_nn (t*j))) (pmf_nn r m j))


theorem mat_prob {r c : Nat} (E : Mat r c → Prop) :
    RelativeFlags.prob (matDomain r c) (full r c) E = givenFull r c E := by
  unfold RelativeFlags.prob givenFull sz
  rw [mat_sum,mat_sum]
  simp only [and_comm]
  congr 2
  apply congrArg (matrices r c)
  funext M
  by_cases h : E M <;> by_cases h' : full r c M <;> simp [ind,h,h']

variable {A : Type} [IntModule A] {S U V : A → Prop} {m a b l k r c : Nat}

theorem sub_pos (e : Basis U c) (d : Domain A) (rc : r ≤ c) :
    0 < sz (predicates d) (subs d (fun x => x=0) U (2^(c-r))) := by
  obtain ⟨M,hM⟩ := sz_iff.mp (good_pos rc)
  exact sz_pos _ (full_kernel e d M hM rc)

def lower (d : Domain A) (U : A → Prop) (b : Nat) := subs d (fun x => x=0) U (2^b)

def commonRank (d : Domain A) (S U V : A → Prop) :=
  Nat.log2 (sz d (meet (meet U S) (meet V S)))

def commonProb (d : Domain A) (S U V : A → Prop) (i j : Nat) (E : Nat → Prop) :=
  joint (predicates d) (predicates d) (lower d U i) (lower d V j)
    (fun T T' => E (commonRank d S T T'))

/-- A bound in total variation on the actual pair of uniform lower spaces
in arbitrary ambient subspaces containing the same m-plane. No independence
of the two ambient subspaces is required. -/
theorem common_error (d : Domain A) (s : Base S) (u : Base U) (v : Base V)
    (su : ∀ x, S x → U x) (sv : ∀ x, S x → V x)
    (wu : ∀ x, U x → W x) (wv : ∀ x, V x → W x)
    (hs : sz d S = 2^m) (hu : sz d U = 2^(m+a)) (hv : sz d V = 2^(m+b))
    (hl : l ≤ m+a) (hk : k ≤ m+b) (E : Nat → Prop) :
    Close (commonProb d S U V (m+a-l) (m+b-k) E)
      (MatrixHit.prob (l+k) m (fun M => E (nullity (l+k) m M)))
      (q (m+a-l) + q (m+b-k)) := by
  obtain ⟨e⟩ := basis_exists d s (fun x h => wu x (su x h)) hs
  obtain ⟨u',hu'⟩ := basis_extend d e u su wu hu
  obtain ⟨v',hv'⟩ := basis_extend d e v sv wv hv
  let P := fun T T' => E (commonRank d S T T')
  have hmap := joint_map _ _ _ _ _ _ _ _ (good_pos hl) (good_pos hk)
    (sub_pos u' d hl) (sub_pos v' d hk) (ker u') (ker v')
    (fun g => (mat_prob _).trans (uniform_kernel u' d hl g))
    (fun g => (mat_prob _).trans (uniform_kernel v' d hk g)) P
  have h := product_error _ _ _ _ (good_pos hl) (good_pos hk)
    (fun M N => P (ker u' M) (ker v' N))
  rw [hmap,joint_swap _ _ (fun _ => True),bad_card,bad_card,mat_card,mat_card] at h
  have hh := h.enlarge (show _ ≤ q (m+a-l) + q (m+b-k) by have := bad_prob _ _ hl; have := bad_prob _ _ hk; grind)
  unfold P commonRank at hh
  simp only [common_count d e u' v' hu' hv'] at hh
  rw [common_law] at hh
  exact hh

end
end Dicyclic.NullLaw

end
section -- FlagMoments

/-! The marked-space count in the Gaussian moment calculation.
All subspaces are actual subgroup predicates in the free exponent-four cover.
The final count of lifts is conditional on fixed lower and upper flags. -/
namespace Dicyclic.FlagMoments
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.OrderTypes Dicyclic.Types Dicyclic.Flags Dicyclic.InternalBounds
open scoped Classical
noncomputable section

variable {A : Type} [IntModule A]
variable {E T S U V U' V' : A → Prop} {n m t a b c h : Nat}

theorem symmetry (kn : t ≤ n) : gauss n (n-t) = gauss n t := by
  induction n generalizing t with
  | zero => rw [show t=0 by omega]
  | succ n ih =>
    cases t with
    | zero =>
      rw [Nat.sub_zero]
      apply Nat.eq_of_mul_eq_mul_right (two_lt n)
      have hi := ih (Nat.zero_le n)
      rw [Nat.sub_zero,gauss] at hi
      rw [(gaussian_rules n n (Nat.le_refl _)).1,hi,gauss]
    | succ t =>
      rw [Nat.add_sub_add_right]
      apply Nat.eq_of_mul_eq_mul_right (two_lt t)
      have hh := (gaussian_rules n (n-t) (Nat.sub_le _ _)).2
      rw [show n+1-(n-t)=t+1 by omega, ih (by omega : t ≤ n)] at hh
      rw [(gaussian_rules n t (by omega)).1,hh]

theorem gauss_impossible (hn : n<t) : gauss n t = 0 := by
  induction t generalizing n with
  | zero => omega
  | succ t ih =>
    cases n with
    | zero => simp [gauss]
    | succ n => rw [gauss,Nat.add_sub_cancel,ih (by omega)];simp

theorem choose (d : Domain A) (e : Base E) (s : Base S) (es : ∀ x, E x → S x)
    (ws : ∀ x, S x → W x) (me : sz d E = 2^m) (ns : sz d S = 2^(m+n)) (a : Nat) :
    sz (predicates d) (subs d E S (2^(m+a))) = gauss n a := by
  by_cases ha : a ≤ n
  · have hh := subspace_count d e s ws es ha (by rw [me,ns,Nat.pow_add,Nat.mul_comm])
    rwa [me,← Nat.pow_add,Nat.add_comm a] at hh
  rw [gauss_impossible (by omega : n < a)]
  apply zero_all
  intro V
  apply ite_eq_right
  intro hv
  have hx := sz_mono (d:=d) hv.2.2.1
  rw [ns,hv.2.2.2] at hx
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hx
  omega

def marks (d : Domain A) (E : A → Prop) (r t : Nat) (S : A → Prop) :=
  t ≤ r ∧ subs d E W (2^(r-t)) S

/-- For any T in W, the count of marks through T is the Gaussian
binomial with upper argument the codimension of T in W. -/
theorem marks_count (d : Domain A) (e : Base E) (we : ∀ x, E x → W x)
    (me : sz d E = 2^m) (nr : sz d W = 2^(m+n)) (t : Nat) :
    sz (predicates d) (marks d E (m+n) t) = gauss n t := by
  by_cases ht : t ≤ n
  · have hm : marks d E (m+n) t = subs d E W (2^(m+(n-t))) := by
      funext S
      unfold marks
      rw [show m+n-t=m+(n-t) by omega]
      exact propext (and_iff_right (by omega))
    rw [hm, choose d e wbase we (fun _ h => h) me nr, symmetry ht]
  · rw [gauss_impossible (by omega : n < t)]
    apply zero_all
    intro S
    apply ite_eq_right
    intro hS
    have h0 := sz_mono (d:=d) hS.2.2.1
    rw [me,hS.2.2.2.2] at h0
    have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h0
    have ht0 := hS.1
    omega

theorem marks_through (d : Domain A) (u : Base T) (wt : ∀ x, T x → W x)
    (et : ∀ x, E x → T x) (mt : sz d T = 2^m)
    (nr : sz d W = 2^(m+n)) (t : Nat) :
    sz (predicates d) (fun S => marks d E (m+n) t S ∧ ∀ x, T x → S x) = gauss n t := by
  rw [← marks_count d u wt mt nr]
  congr 1
  funext S
  exact propext ⟨fun h => ⟨h.1.1,h.1.2.1,h.2,h.1.2.2.2⟩,
    fun h => ⟨⟨h.1,h.2.1,fun x hx => h.2.2.1 x (et x hx),h.2.2.2⟩,h.2.2.1⟩⟩

def upperTriples (d : Domain A) (E : A → Prop) (m n t a b : Nat) :=
  (predicates d).sum (fun S => if marks d E (m+n) t S then
    sz (predicates d) (subs d E S (2^(m+a))) *
    sz (predicates d) (subs d E S (2^(m+b))) else 0)

/-- Numerator of (13) after fixing the two upper dimensions m+a and m+b.
The t>n and non-inclusion cases contribute zero. -/
theorem upper_count (d : Domain A) (e : Base E) (we : ∀ x, E x → W x)
    (me : sz d E = 2^m) (nr : sz d W = 2^(m+n)) (t a b : Nat) :
    upperTriples d E m n t a b = gauss n t * (gauss (n-t) a * gauss (n-t) b) := by
  rw [← marks_count d e we me nr t]
  unfold upperTriples sz
  rw [← Domain.mulRight]
  apply Domain.congr
  intro S
  by_cases hs : marks d E (m+n) t S
  · have hm := sz_mono (d:=d) hs.2.2.1
    rw [hs.2.2.2.2,me] at hm
    have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hm
    have hS : sz d S = 2^(m+(n-t)) := by rw [hs.2.2.2.2, show m+n-t=m+(n-t) by omega]
    have f := choose d e hs.2.1 hs.2.2.1 hs.2.2.2.1 me hS
    rw [ite_eq_left hs,ind,ite_eq_left hs,Nat.one_mul,← f a,← f b]
    rfl
  · simp [ind,hs]


theorem upper_mean (d : Domain A) (e : Base E) (we : ∀ x, E x → W x)
    (me : sz d E = 2^m) (nr : sz d W = 2^(m+n)) (t a b : Nat) :
    (upperTriples d E m n t a b : Rat) /
      ((sz (predicates d) (subs d E W (2^(m+a))) : Rat) *
       (sz (predicates d) (subs d E W (2^(m+b))) : Rat)) =
      (gauss n t : Rat) * ((gauss (n-t) a : Rat) / gauss n a) *
        ((gauss (n-t) b : Rat) / gauss n b) := by
  have f := choose d e wbase we (fun _ h => h) me nr
  rw [upper_count d e we me nr,f a,f b,Rat.natCast_mul,Rat.natCast_mul]
  simp only [Rat.div_def,Rat.inv_mul_rev]
  grind

theorem extension (d : Domain A) (u : Base T) (uw : ∀ x, T x → W x)
    {z w : A} (wz : W z) (hz : ¬ T z) (ww : W w) :
    ∃ f : A → A, LinearOn W f ∧ (∀ x, T x → f x=0) ∧ f z=w := by
  let g := fun x : A => if T x then 0 else w
  have keep {x : A} (hx : T (x-z)) : ¬ T x :=
    fun h => outside u hz x h hx
  have h : LinearOn (adjoin T z) g := by
    constructor
    · intro x _
      unfold g
      split
      · exact wbase.zero
      · exact ww
    · rintro x y (hx|hx) (hy|hy)
      · simp [g,hx,hy,u.plus hx hy,AddCommMonoid.zero_add]
      · have he : T (x+y-z) := by rw [show x+y-z=x+(y-z) by grind];exact u.plus hx hy
        simp [g,hx,keep hy,keep he,AddCommMonoid.zero_add]
      · have he : T (x+y-z) := by rw [show x+y-z=(x-z)+y by grind];exact u.plus hx hy
        simp [g,hy,keep hx,keep he,AddCommMonoid.add_zero]
      · have he := u.plus hx hy
        unfold W at wz ww
        rw [show x-z+(y-z)=x+y by grind] at he
        simp [g,keep hx,keep hy,he,ww]
  have wi : ∀ x, adjoin T z x → W x := by
    rintro x (hx|hx)
    · exact uw x hx
    · have := wbase.plus (uw _ hx) wz
      rwa [show x-z+z=x by grind] at this
  obtain ⟨f,lf,_,hf⟩ := linear_extension d (adjoin_base u (show T (z+z) by rw [wz];exact u.zero))
    wbase wi (fun _ a => a) (fun _ _ => True) (by intros; trivial)
    (fun _ _ => ⟨0,wbase.zero,trivial⟩) g h (by intros;trivial)
  refine ⟨f,lf,fun x hx => ?_,?_⟩
  · rw [hf x (.inl hx)]
    exact ite_eq_left hx
  · rw [hf z (.inr (by rw [show z-z=0 by grind];exact u.zero))]
    exact ite_eq_right hz

def vanishes (S T : A → Prop) (K : Fiber U' V') (H : Fiber U V) :=
  ∀ x, T x → S (diff H.val K.val x)

theorem diff_contains (s : Base S) (vs : ∀ x, V x → S x) (v's : ∀ x, V' x → S x)
    (K : Fiber U' V') (H : Fiber U V) :
    (∀ x, soc (SumMem H.val K.val) x → S x) ↔ vanishes S (meet U U') K H := by
  have hk : ∀ z, kernelSum H.val K.val z → S z := by
    unfold kernelSum
    rw [H.property.2.2,K.property.2.2]
    rintro _ ⟨x,y,hx,hy,rfl⟩
    exact s.plus (vs _ hx) (v's _ hy)
  have he : common H.val K.val = meet U U' := by
    unfold common
    rw [H.property.2.1,K.property.2.1]
  constructor
  · intro h x hx
    apply h
    rw [sum_image H.property.1 K.property.1,he]
    refine ⟨x,hx,?_⟩
    rw [show diff H.val K.val x-diff H.val K.val x=0 by grind]
    exact ((soc_base H.property.1).join (soc_base K.property.1)).zero
  · intro h z hz
    rw [sum_image H.property.1 K.property.1,he] at hz
    obtain ⟨x,hx,k⟩ := hz
    have hh := s.plus (hk _ k) (h _ hx)
    rwa [show z-diff H.val K.val x+diff H.val K.val x=z by grind] at hh


theorem vanish_adjoin (s : Base S) (vs : ∀ x, V x → S x) (v's : ∀ x, V' x → S x)
    (u : Base T) (tj : ∀ x, T x → meet U U' x) {z : A} (zj : meet U U' z)
    (K : Fiber U' V') (H : Fiber U V) :
    vanishes S (adjoin T z) K H ↔ vanishes S T K H ∧ S (diff H.val K.val z) := by
  constructor
  · exact fun h => ⟨fun x hx => h x (.inl hx),h z (.inr (by rw [show z-z=0 by grind];exact u.zero))⟩
  rintro ⟨h,he⟩ x (hx|hx)
  · exact h _ hx
  have hm : common H.val K.val = meet U U' := by
    unfold common
    rw [H.property.2.1,K.property.2.1]
  have hp := Flags.diff_add H.property.1 K.property.1
    (show common H.val K.val (x-z) by rw [hm];exact tj _ hx)
    (show common H.val K.val z by rw [hm];exact zj)
  unfold kernelSum at hp
  rw [H.property.2.2,K.property.2.2,show x-z+z=x by grind] at hp
  obtain ⟨a,b,ha,hb,hp⟩ := hp
  have hxy := s.minus (s.plus (h _ hx) he) (s.plus (vs _ ha) (v's _ hb))
  rw [show a+b=diff H.val K.val (x-z)+diff H.val K.val z-diff H.val K.val x by grind] at hxy
  rwa [show diff H.val K.val (x-z)+diff H.val K.val z-
    (diff H.val K.val (x-z)+diff H.val K.val z-diff H.val K.val x)=diff H.val K.val x by grind] at hxy

theorem translate_vanish (d : Domain A) (four : ∀ x : A, W (x+x))
    (s : Base S) (vs : ∀ x, V x → S x) (v's : ∀ x, V' x → S x)
    (u : Base T) (tj : ∀ x, T x → meet U U' x) (wj : ∀ x, meet U U' x → W x)
    {z w : A} (zj : meet U U' z) (hz : ¬ T z) (ww : W w)
    (K : Fiber U' V') (hs : Domain (Fiber U V)) :
    sz hs (fun H => vanishes S T K H ∧ S (diff H.val K.val z-w)) =
      sz hs (vanishes S (adjoin T z) K) := by
  obtain ⟨f,lf,ft,fz⟩ := extension d u (fun x hx => wj _ (tj x hx)) (wj _ zj) hz ww
  unfold sz
  rw [← hs.reindex (shift four lf) (shift four lf) (shift_twice four lf)
    (shift_twice four lf) (ind (fun H => vanishes S T K H ∧ S (diff H.val K.val z-w)))]
  apply hs.congr
  intro H
  have he (x : A) (hx : U x) :
      S (diff (shift four lf H).val K.val x-f x) ↔ S (diff H.val K.val x) := by
    have h := vs _ (section_change four lf H hx)
    rw [show liftOf (shift four lf H).val x-liftOf H.val x-f x =
        diff (shift four lf H).val K.val x-f x-diff H.val K.val x by unfold diff; grind] at h
    generalize diff (shift four lf H).val K.val x-f x=a at *
    generalize diff H.val K.val x=b at *
    constructor
    · intro ha
      have := s.minus ha h
      rwa [show a-(a-b)=b by grind] at this
    · intro hb
      have := s.plus h hb
      rwa [show a-b+b=a by grind] at this
  have hh : vanishes S T K (shift four lf H) ↔ vanishes S T K H := by
    have eq (x : A) (hx : T x) : S (diff (shift four lf H).val K.val x) ↔
        S (diff H.val K.val x) := by
      have ee := he x (tj x hx).1
      rwa [ft _ hx,show diff (shift four lf H).val K.val x-0=diff (shift four lf H).val K.val x by grind] at ee
    exact ⟨fun h x hx => (eq x hx).mp (h x hx),fun h x hx => (eq x hx).mpr (h x hx)⟩
  have hz' := he _ zj.1
  rw [fz] at hz'
  simp only [ind,hh,hz',vanish_adjoin s vs v's u tj zj]


theorem count_step (d : Domain A) (four : ∀ x : A, W (x+x))
    (s : Base S) (ws : ∀ x, S x → W x) (vs : ∀ x, V x → S x) (v's : ∀ x, V' x → S x)
    (u : Base T) (tj : ∀ x, T x → meet U U' x) (wj : ∀ x, meet U U' x → W x)
    {z : A} (zj : meet U U' z) (hz : ¬ T z) (K : Fiber U' V') (hs : Domain (Fiber U V)) :
    sz hs (vanishes S (adjoin T z) K) * sz d W =
      sz hs (vanishes S T K) * sz d S := by
  let F := fun w (H : Fiber U V) =>
    if W w then ind (fun L : Fiber U V => vanishes S T K L ∧ S (diff L.val K.val z-w)) H else 0
  have hw (w : A) : hs.sum (F w) =
      sz hs (vanishes S (adjoin T z) K) * ind W w := by
    by_cases ww : W w
    · simp only [F,ww,ite_true,ind,Nat.mul_one]
      exact translate_vanish d four s vs v's u tj wj zj hz ww K hs
    · simp [F,ind,ww,Domain.const]
  have hH (H : Fiber U V) : d.sum (fun w => F w H) = ind (vanishes S T K) H * sz d S := by
    by_cases hv : vanishes S T K H
    · rw [ind,ite_eq_left hv,Nat.one_mul]
      let a := diff H.val K.val z
      have wa : W a := by
        apply Flags.diff_mem
        unfold common
        rw [H.property.2.1,K.property.2.1]
        exact zj
      refine Eq.trans ?_ (translate_sz d S a)
      apply d.congr
      intro w
      have he : S (a-w) ↔ S (w-a) := by
        constructor <;> intro hx <;> have := s.neg hx
        · rwa [show -(a-w)=w-a by grind] at this
        · rwa [show -(w-a)=a-w by grind] at this
      have hm : S (w-a) → W w := by
        intro hh
        have := wbase.plus (ws _ hh) wa
        rwa [show w-a+a=w by grind] at this
      by_cases hwa : S (w-a)
      · have hh := he.mpr hwa
        simp only [F,ind,hm hwa,ite_true,and_iff_right hv,hwa]
        exact ite_eq_left hh
      · have hh := mt he.mp hwa
        simp only [F,ind,and_iff_right hv,hwa,ite_false]
        split
        · rfl
        · rfl
    · simp [F,ind,hv,Domain.const]
  have hswap := d.swap hs F
  simp only [hw,hH,Domain.mulLeft,Domain.mulRight] at hswap
  exact hswap

/-- For fixed flags the number of lifts yielding a sum inside S has
proportion 1/2^(t*h), where h is the dimension of the common lower space. -/
theorem conditional_count (d : Domain A) (four : ∀ x : A, W (x+x))
    (s : Base S) (ws : ∀ x, S x → W x) (vs : ∀ x, V x → S x) (v's : ∀ x, V' x → S x)
    (H₀ : Fiber U V) (K : Fiber U' V') (hs : Domain (Fiber U V))
    (hj : sz d (meet U U') = 2^h) (ht : sz d W = 2^t * sz d S) :
    sz hs (fun H => ∀ x, soc (SumMem H.val K.val) x → S x) * 2^(t*h) = hs.card := by
  have u : Base U := H₀.property.2.1 ▸ dbl_base H₀.property.1
  have v : Base U' := K.property.2.1 ▸ dbl_base K.property.1
  have j := meet_base u v
  have wj : ∀ x, meet U U' x → W x := by
    intro x hx
    have he := hx.1
    rw [← H₀.property.2.1] at he
    exact (Flags.flag four H₀.property.1 x he).2
  have aux (l : List A) :
      ∃ T : A → Prop, Base T ∧ (∀ x, T x → meet U U' x) ∧
        (∀ x, x ∈ l → meet U U' x → T x) ∧
        ∃ b, sz d T = 2^b ∧ sz hs (vanishes S T K) * 2^(t*b) = hs.card := by
    induction l with
    | nil =>
      refine ⟨fun x => x=0,⟨rfl,by grind,by grind⟩,by rintro _ rfl; exact j.zero,
        by simp,0,sz_one _ _,?_⟩
      have he : vanishes S (fun x => x=0) K = fun _ : Fiber U V => True := by
        funext H
        apply propext
        refine iff_true_intro ?_
        rintro _ rfl
        have hc : common H.val K.val 0 := ⟨(dbl_base H.property.1).zero,(dbl_base K.property.1).zero⟩
        have hx := Flags.diff_add H.property.1 K.property.1 hc hc
        rw [show (0:A)+0=0 by grind,show diff H.val K.val 0 + diff H.val K.val 0 -
             diff H.val K.val 0 = diff H.val K.val 0 by grind] at hx
        unfold kernelSum at hx
        rw [H.property.2.2,K.property.2.2] at hx
        obtain ⟨a,b,ha,hb,he⟩ := hx
        rw [← he]
        exact s.plus (vs _ ha) (v's _ hb)
      rw [he,sz_full,Nat.mul_zero,Nat.pow_zero,Nat.mul_one]
    | cons z l ih =>
      obtain ⟨T,u,tj,all,b,hb,he⟩ := ih
      by_cases hz : meet U U' z ∧ ¬ T z
      · have wz := wj z hz.1
        refine ⟨adjoin T z,adjoin_base u (by rw [wz];exact u.zero),?_,?_,b+1,?_,?_⟩
        · rintro x (hx|hx)
          · exact tj _ hx
          · have he := j.plus (tj _ hx) hz.1
            rwa [show x-z+z=x by grind] at he
        · intro x hx hu
          rcases List.mem_cons.mp hx with rfl|e
          · exact .inr (by rw [show x-x=0 by grind];exact u.zero)
          · exact .inl (all _ e hu)
        · rw [adjoin_size d u hz.2,hb,Nat.pow_succ,Nat.mul_comm]
        · have hc := count_step d four s ws vs v's u tj wj hz.1 hz.2 K hs
          rw [ht,← Nat.mul_assoc] at hc
          have hp := Nat.eq_of_mul_eq_mul_right (sz_pos (d:=d) _ s.zero) hc
          rw [Nat.mul_add,Nat.mul_one,Nat.pow_add,Nat.mul_comm _ (2^t),← Nat.mul_assoc,hp,he]
      · refine ⟨T,u,tj,?_,b,hb,he⟩
        intro x hx hu
        rcases List.mem_cons.mp hx with rfl|e
        · exact Classical.byContradiction fun a => hz ⟨hu,a⟩
        · exact all _ e hu
  obtain ⟨T,_,tj,all,b,hb,he⟩ := aux d.items
  rw [show T = meet U U' from funext fun x => propext ⟨tj x,all x (d.complete x)⟩] at hb he
  rw [hj,pow_inj] at hb
  rw [hb,← show (fun H : Fiber U V => ∀ x, soc (SumMem H.val K.val) x → S x) =
      vanishes S (meet U U') K from funext fun _ => propext (diff_contains s vs v's K _)] at *
  exact he


theorem pair_lift_count (d : Domain A) (four : ∀ x : A, W (x+x))
    (s : Base S) (ws : ∀ x, S x → W x) (vs : ∀ x, V x → S x) (v's : ∀ x, V' x → S x)
    (H₀ : Fiber U V) (hs : Domain (Fiber U V)) (ks : Domain (Fiber U' V'))
    (hj : sz d (meet U U') = 2^h) (ht : sz d W = 2^t * sz d S) :
    ks.sum (fun K => sz hs (fun H => ∀ x, soc (SumMem H.val K.val) x → S x)) *
      2^(t*h) = ks.card * hs.card := by
  rw [← Domain.mulRight,← ks.const hs.card]
  exact ks.congr fun K => conditional_count d four s ws vs v's H₀ K hs hj ht

theorem conditional_probability (d : Domain A) (four : ∀ x : A, W (x+x))
    (s : Base S) (ws : ∀ x, S x → W x) (vs : ∀ x, V x → S x) (v's : ∀ x, V' x → S x)
    (H₀ : Fiber U V) (K₀ : Fiber U' V') (hs : Domain (Fiber U V)) (ks : Domain (Fiber U' V'))
    (hj : sz d (meet U U') = 2^h) (ht : sz d W = 2^t * sz d S) :
    (ks.sum (fun K => sz hs (fun H => ∀ x, soc (SumMem H.val K.val) x → S x)) : Rat) /
      ((ks.card * hs.card : Nat) : Rat) = 1 / ((2^(t*h) : Nat) : Rat) := by
  have hp := Rat.natCast_pos.mpr (Nat.mul_pos (positive ks K₀) (positive hs H₀))
  have hq := Rat.natCast_pos.mpr (Nat.two_pow_pos (t*h))
  have e := congrArg (fun n : Nat => (n:Rat)) (pair_lift_count d four s ws vs v's H₀ hs ks hj ht)
  rw [Rat.natCast_mul] at e
  rw [Rat.div_def,Rat.div_def]
  have h1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt hp)
  have h2 := Rat.mul_inv_cancel _ (Rat.ne_of_gt hq)
  grind

end
end Dicyclic.FlagMoments

end
section -- NullMoments

/-! Newton moments of the nullity of a uniform binary matrix.
The incidence set consists of a matrix and a j-plane in its kernel. -/
namespace Dicyclic.NullMoments
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.KernelFlags
open Dicyclic.MatrixHit Dicyclic.NullLaw
open scoped Classical
noncomputable section

variable {A : Type} [IntModule A] {U S : A → Prop} {r m j : Nat}

theorem model (m : Nat) : ∃ (A : Type) (_ : IntModule A) (d : Domain A),
    d.card = 2^m ∧ ∀ x : A, W x := by
  induction m with
  | zero =>
    exact ⟨Fin 1,inferInstance,cyclicDomain 1,cyclic_card 1,by unfold W; decide⟩
  | succ m ih =>
    obtain ⟨B,hB,d,h,hw⟩ := ih
    refine ⟨B × Fin 2,inferInstance,prodDomain d (cyclicDomain 2),?_,?_⟩
    · rw [product_card d (cyclicDomain 2),cyclic_card,h,Nat.pow_succ]
    · rintro ⟨x,y⟩
      exact Prod.ext (hw x) ((by decide : ∀ z : Fin 2, z+z=0) y)

theorem plane_count (d : Domain A) (u : Base U) (wu : ∀ x, U x → W x)
    (hu : sz d U = 2^m) (j : Nat) :
    sz (predicates d) (lower d U j) = gauss m j := by
  have f := FlagMoments.choose d (m:=0) (n:=m)
    (E:=fun x => x=0) ⟨rfl,by grind,by grind⟩ u (by rintro _ rfl;exact u.zero)
    wu (sz_one d 0) (by rw [Nat.zero_add];exact hu) j
  rwa [Nat.zero_add] at f

theorem factor_inclusion (e : Basis U m) {M : Mat j m} {N : Mat r m}
    (hm : full j m M) (he : ∀ a, ker e M a → ker e N a) :
    ∃ F : Mat r j, ∀ x, act r j F (act j m M x) = act r m N x := by
  let f (x : V j) := act r m N (Classical.choose (hm x))
  have hf (x : V m) : f (act j m M x) = act r m N x := by
    apply (act_eq ..).mp
    apply (ker_iff e N _).mp
    apply he
    rw [ker_iff,act_eq]
    exact Classical.choose_spec (hm _)
  have hf' (x y : V j) : f (add j x y) = add r (f x) (f y) := by
    obtain ⟨u,rfl⟩ := hm x
    obtain ⟨v,rfl⟩ := hm y
    rw [← act_add,hf,hf,hf,act_add]
  obtain ⟨F,hF⟩ := matrix_exists f hf'
  exact ⟨F,fun x => (hF _).trans (hf x)⟩

theorem annihilation (e : Basis U m) (d : Domain A) (hj : j ≤ m)
    (s : lower d U j S) (r : Nat) :
    sz (matDomain r m) (fun N => ∀ x, S x → ker e N x) = 2^(r*(m-j)) := by
  obtain ⟨M,hm,hs⟩ := prescribe (r:=m-j) e d (Nat.sub_le ..)
    (S:=S) (by rw [show m-(m-j)=j by omega];exact s)
  have hc (F : Mat r (m-j)) : ∃ N : Mat r m, ∀ x,
      act r m N x = act r (m-j) F (act (m-j) m M x) :=
    matrix_exists _ (by intro x y; rw [act_add,act_add])
  let C (F : Mat r (m-j)) := Classical.choose (hc F)
  have he (F : Mat r (m-j)) (x : V m) :
      act r m (C F) x = act r (m-j) F (act (m-j) m M x) := Classical.choose_spec (hc F) x
  rw [← mat_card,← sz_full,← hs]
  symm
  refine size_map _ _ C ?_ ?_ ?_
  · rintro F _ _ ⟨x,rfl,hx⟩
    rw [ker_iff,he,hx,act_zero]
  · intro F G _ _ H
    apply mat_ext
    intro y
    obtain ⟨x,rfl⟩ := hm y
    rw [← he,← he,H]
  · intro N h
    obtain ⟨F,hF⟩ := factor_inclusion e hm h
    exact ⟨F,trivial,mat_ext _ _ (fun x => (he _ x).trans (hF x))⟩


theorem incidences (e : Basis U m) (d : Domain A) (hj : j ≤ m) (r : Nat) :
    matrices r m (fun N => gauss (nullity r m N) j) = gauss m j * 2^(r*(m-j)) := by
  let P (N : Mat r m) (S : A → Prop) := lower d (ker e N) j S
  have hp (N : Mat r m) : sz (predicates d) (P N) = gauss (nullity r m N) j :=
    plane_count d (ker_base e N) (fun x h => e.elementary x (ker_le e N x h))
      ((ker_count e d N).trans (nullity_spec _ _ N).2) j
  rw [← mat_sum,← (matDomain r m).congr hp,← plane_count d e.base e.elementary (e.size d)]
  unfold sz
  rw [(matDomain r m).swap,← Domain.mulRight]
  apply Domain.congr
  intro S
  by_cases h : lower d U j S
  · have eq : (fun N : Mat r m => P N S) = (fun N => ∀ x, S x → ker e N x) := by
      funext N
      exact propext ⟨fun h' => h'.2.2.1,fun g => ⟨h.1,h.2.1,g,h.2.2.2⟩⟩
    rw [show ind (lower d U j) S = 1 from ite_eq_left h,Nat.one_mul,← annihilation e d hj h r,← eq]
    rfl
  · rw [show ind (lower d U j) S = 0 from ite_eq_right h,Nat.zero_mul]
    apply zero_all
    intro N
    apply ite_eq_right
    intro f
    exact h ⟨f.1,f.2.1,fun x hx => ker_le e N _ (f.2.2.1 x hx),f.2.2.2⟩

theorem total (m j r : Nat) (hj : j ≤ m) :
    matrices r m (fun N => gauss (nullity r m N) j) = gauss m j * 2^(r*(m-j)) := by
  obtain ⟨A,hA,d,h,hw⟩ := model m
  obtain ⟨e⟩ := basis_exists d (U:=fun _ => True) ⟨trivial,by simp,by simp⟩
    (fun x _ => hw x) ((sz_full d).trans h)
  exact incidences e d hj r

theorem expectation (m j r : Nat) (hj : j ≤ m) :
    Tails.sum (Tails.unsigned m) (fun i => pmf r m i * (Newton.g i j : Rat)) =
      (Newton.g m j : Rat) * Tails.q (j*r) := by
  simp only [GaussianProducts.newton]
  rw [pmf_weighted r m (fun i => gauss i j),total m j r hj]
  have he : 2^(r*m) = (2^(j*r) * 2^(r*(m-j)) : Nat) := by
    rw [← Nat.pow_add,Nat.mul_comm j r,← Nat.mul_add,Nat.add_sub_of_le hj]
  rw [he,ratio_cancel _ _ _ (Nat.two_pow_pos _)]
  have h := Rat.natCast_pos.mpr (Nat.two_pow_pos (j*r))
  have := Tails.q_clear (j*r)
  have := Rat.mul_inv_cancel _ (Rat.ne_of_gt h)
  rw [Rat.div_def]
  grind

theorem law_moment (m j r : Nat) (hj : j ≤ m) :
    (law r m).M j = (Newton.g m j : Rat) * Tails.q (j*r) := expectation m j r hj

end
end Dicyclic.NullMoments

end
section -- LiftMaps

/-! The difference of two sections, in coordinates on its domain
and on W/(V+V'). Uniformity is proved for every matrix, followed by
the equality of the induced distributions of the codimension. -/

namespace Dicyclic.LiftMaps
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.OrderTypes Dicyclic.Flags Dicyclic.MatrixHit
open Dicyclic.KernelFlags Dicyclic.InternalBounds
open scoped Classical
noncomputable section
variable {A : Type} [IntModule A] {S U U' T P P' : A → Prop} {k c j r : Nat}

def coord (e : Basis S c) (a : A) :=
  if h : S a then Classical.choose ((e.range _).mp h) else zero c

theorem coord_map (e : Basis S c) (x : V c) : coord e (e.map x) = x := by
  rw [coord,dite_eq_left (e.mem _)]
  exact e.inj (Classical.choose_spec ((e.range _).mp (e.mem x)))

theorem map_coord (e : Basis S c) (a : A) (ha : S a) : e.map (coord e a) = a := by
  obtain ⟨x,rfl⟩ := (e.range _).mp ha
  rw [coord_map]

theorem coord_add (e : Basis S c) {a b : A} (ha : S a) (hb : S b) :
    coord e (a+b) = add c (coord e a) (coord e b) := by
  apply e.inj
  rw [map_coord _ _ (e.base.plus ha hb),e.add,map_coord _ _ ha,map_coord _ _ hb]

structure Target (T : A → Prop) (k : Nat) where
  map : A → V k
  plus : ∀ a b, W a → W b → map (a+b) = add k (map a) (map b)
  onto : ∀ y, ∃ a, W a ∧ map a = y
  kernel : ∀ x, W x → (map x = zero k ↔ T x)

namespace Target
variable (q : Target T k)

theorem eq_iff {a b : A} (ha : W a) (hb : W b) :
    q.map a = q.map b ↔ T (a-b) := by
  unfold W at hb
  rw [show a-b=a+b by grind,← q.kernel _ (wbase.plus ha hb),
    q.plus _ _ ha hb,MatrixHit.eq_iff]

def rep (y : V k) := Classical.choose (q.onto y)

theorem mem (y : V k) : W (q.rep y) := (Classical.choose_spec (q.onto y)).1
theorem image (y : V k) : q.map (q.rep y) = y := (Classical.choose_spec (q.onto y)).2

end Target

theorem target_exists (d : Domain A) (t : Base T) (wt : ∀ a, T a → W a)
    (hw : sz d W = 2^r) (ht : sz d T = 2^(r-k)) (kr : k ≤ r) :
    Nonempty (Target T k) := by
  obtain ⟨e⟩ := basis_exists d wbase (fun _ h => h) hw
  obtain ⟨M,hM,he⟩ := prescribe e d kr (S := T)
    ⟨t,by rintro _ rfl;exact t.zero,wt,ht⟩
  refine ⟨⟨fun a => act k r M (coord e a),?_,?_,?_⟩⟩
  · intro a b ha hb
    rw [coord_add e ha hb,act_add]
  · intro y
    obtain ⟨x,rfl⟩ := hM y
    exact ⟨_,e.mem x,by rw [coord_map]⟩
  · intro a ha
    rw [← he, ← ker_iff e M,map_coord e _ ha]

def reprMap (e : Basis S j) (q : Target T k) (N : Mat k j) (a : A) :=
  q.rep (act k j N (coord e a))

theorem repr_mod (e : Basis S j) (q : Target T k) (N : Mat k j) :
    ModMap S T (reprMap e q N) where
  mem := fun _ => q.mem _
  add := by
    intro a b ha hb
    unfold reprMap
    rw [← q.eq_iff (wbase.plus (q.mem _) (q.mem _)) (q.mem _),q.plus _ _ (q.mem _) (q.mem _)]
    rw [q.image,q.image,q.image,coord_add e ha hb,act_add]

theorem mod_linear (e : Basis S j) (q : Target T k) {f : A → A} (hf : ModMap S T f) :
    ∃ N : Mat k j, ∀ x, act k j N x = q.map (f (e.map x)) := by
  apply matrix_exists
  intro x y
  rw [e.add,← q.plus _ _ (hf.mem (e.mem x)) (hf.mem (e.mem y))]
  symm
  exact (q.eq_iff (wbase.plus (hf.mem (e.mem _)) (hf.mem (e.mem _)))
    (hf.mem (e.base.plus (e.mem _) (e.mem _)))).mpr (hf.add (e.mem x) (e.mem y))

theorem linear_diff (H : Fiber U P) (K : Fiber U' P') :
    ModMap (Flags.meet U U') (SumMem P P') (diff H.val K.val) := by
  have h := diff_linear H.property.1 K.property.1
  rw [common,kernelSum,H.property.2.1,H.property.2.2,K.property.2.1,K.property.2.2] at h
  exact h

variable (e : Basis (Flags.meet U U') j) (q : Target (SumMem P P') k)
variable (H : Fiber U P) (K : Fiber U' P')

def matrix := Classical.choose (mod_linear e q (linear_diff H K))

theorem matrix_act (x : V j) :
    act k j (matrix e q H K) x = q.map (diff H.val K.val (e.map x)) :=
  Classical.choose_spec (mod_linear e q (linear_diff H K)) x

theorem matrix_iff (N : Mat k j) :
    matrix e q H K = N ↔ realizes K (reprMap e q N) H := by
  constructor
  · intro h a ha
    obtain ⟨x,rfl⟩ := (e.range _).mp ha
    unfold reprMap
    rw [← q.eq_iff ((linear_diff H K).mem (e.mem x)) (q.mem _),q.image,
      coord_map,← matrix_act e q H K,h]
  · intro h
    apply mat_ext
    intro x
    have hh := h _ (e.mem x)
    unfold reprMap at hh
    rw [← q.eq_iff ((linear_diff H K).mem (e.mem x)) (q.mem _),q.image,coord_map] at hh
    exact (matrix_act e q H K x).trans hh

theorem matrix_uniform (d : Domain A) (four : ∀ x : A, W (x+x)) (hs : Domain (Fiber U P))
    (H₀ : Fiber U P) (M N : Mat k j) :
    sz hs (fun H => matrix e q H K = M) = sz hs (fun H => matrix e q H K = N) := by
  have h := uniform_difference four d hs H₀ K (repr_mod e q M) (repr_mod e q N)
  simp only [sz,show (fun H => matrix e q H K = M) = realizes K (reprMap e q M) from
    funext fun _ => propext (matrix_iff ..),
    show (fun H => matrix e q H K = N) = realizes K (reprMap e q N) from
    funext fun _ => propext (matrix_iff ..)]
  exact h


theorem uniform_sum {X Y : Type} (d : Domain X) (e : Domain Y)
    (f : X → Y) (g : Y → Nat)
    (h : ∀ _x : X, ∀ i j, sz d (fun y => f y=i) = sz d (fun y => f y=j)) :
    d.sum (fun x => g (f x))*e.card = d.card*e.sum g := by
  by_cases hx : ∃ x : X, True
  · obtain ⟨x,_⟩ := hx
    let a := sz d (fun y => f y = f x)
    have hc : d.card = a*e.card := by
      rw [← sz_full d,← sz_full e]
      apply uniform_fibers d e f _ _ _ (fun _ _ => trivial)
      intro y _
      simp only [true_and]
      exact h x y _
    have he : d.sum (fun x => g (f x)) = a * e.sum g := by
      rw [d.split e f,← e.mulLeft]
      apply e.congr
      intro y
      rw [show a = sz d (fun z => f z=y) from h x _ _,sz,← d.mulRight]
      apply d.congr
      intro z
      by_cases hz : f z=y <;> simp [ind,hz]
    rw [hc,he,Nat.mul_right_comm]
  · have hz (f : X → Nat) : d.sum f = 0 :=
      zero_all d (fun x => (hx ⟨x,trivial⟩).elim)
    simp only [Domain.card,hz,Nat.zero_mul]

theorem matrix_sum (d : Domain A) (four : ∀ x : A, W (x+x))
    (hs : Domain (Fiber U P)) (f : Mat k j → Nat) :
    hs.sum (fun H => f (matrix e q H K))*2^(k*j) = hs.card*matrices k j f := by
  rw [← mat_card,← mat_sum]
  exact uniform_sum _ _ (fun H => matrix e q H K) f (fun H => matrix_uniform e q K d four hs H)

theorem image_iff (a : A) :
    soc (SumMem H.val K.val) a ↔ W a ∧ spans k j (matrix e q H K) (q.map a) := by
  have h := sum_image H.property.1 K.property.1 a
  rw [common,kernelSum,H.property.2.1,H.property.2.2,K.property.2.1,K.property.2.2] at h
  constructor
  · intro ha
    obtain ⟨x,hx,he⟩ := h.mp ha
    obtain ⟨v,rfl⟩ := (e.range _).mp hx
    refine ⟨ha.2,v,?_⟩
    rw [matrix_act]
    exact ((q.eq_iff ha.2 ((linear_diff H K).mem hx)).mpr he).symm
  · rintro ⟨ha,v,hv⟩
    rw [matrix_act] at hv
    exact h.mpr ⟨_,e.mem v,(q.eq_iff ha ((linear_diff H K).mem (e.mem v))).mp hv.symm⟩

theorem fiber_size (d : Domain A) (q : Target T k) (wt : ∀ a, T a → W a)
    (y : V k) : sz d (fun a => W a ∧ q.map a = y) = sz d T := by
  obtain ⟨b,hb,rfl⟩ := q.onto y
  refine Eq.trans ?_ (translate_sz d T b)
  congr 1
  funext a
  exact propext ⟨fun h => (q.eq_iff h.1 hb).mp h.2,fun h => by
    have ha := wbase.plus (wt _ h) hb
    rw [AddCommGroup.sub_add_cancel] at ha
    exact ⟨ha,(q.eq_iff ha hb).mpr h⟩⟩

include H K in
theorem soc_le (a : A) (ha : SumMem P P' a) : W a := by
  obtain ⟨b,c,hb,hc,rfl⟩ := ha
  rw [← H.property.2.2] at hb
  rw [← K.property.2.2] at hc
  exact wbase.plus hb.2 hc.2

def imageSize (M : Mat k j) := sz (vecDomain k) (spans k j M)

theorem image_size (d : Domain A) :
    sz d (soc (SumMem H.val K.val)) = sz d (SumMem P P') * imageSize (matrix e q H K) := by
  apply uniform_fibers d (vecDomain k) q.map _ _ _ (fun a ha => ((image_iff e q H K a).mp ha).2)
  intro y hy
  refine Eq.trans ?_ (fiber_size d q (soc_le H K) y)
  congr 1
  funext a
  rw [image_iff e q H K]
  exact propext ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hy⟩,h.2⟩⟩

def loss (M : Mat k j) := k - (imageSize M).log2

def missed (d : Domain A) (r : Nat) (H K : A → Prop) :=
  r - (sz d (soc (SumMem H K))).log2

theorem exact_loss (d : Domain A) (hw : sz d W = 2^r)
    (ht : sz d (SumMem P P') = 2^(r-k)) (kr : k ≤ r) :
    missed d r H.val K.val = loss (matrix e q H K) := by
  obtain ⟨u,hu,he⟩ := dim_exists d (soc_base (H.property.1.join K.property.1))
    wbase (fun _ ha => ha.2) hw
  have h := image_size e q H K d
  rw [he,ht] at h
  have le := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (show 2^(r-k) ≤ 2^u by rw [h]; exact Nat.le_mul_of_pos_right _ (sz_pos _
      (p := spans k j (matrix e q H K)) (d := vecDomain k) (spans_zero ..)))
  have hv : imageSize (matrix e q H K) = 2^(u-(r-k)) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (r-k))
    rw [← h,← Nat.pow_add,Nat.add_sub_of_le le]
  rw [missed,loss,he,hv,Nat.log2_two_pow,Nat.log2_two_pow]
  omega

include e q in
theorem fiber_law (d : Domain A) (four : ∀ x : A, W (x+x)) (hw : sz d W = 2^r)
    (ht : sz d (SumMem P P') = 2^(r-k)) (kr : k ≤ r)
    (hs : Domain (Fiber U P)) (f : Nat → Nat) :
    hs.sum (fun H => f (missed d r H.val K.val))*2^(k*j) =
      hs.card*matrices k j (fun N => f (loss N)) := by
  have hh := matrix_sum e q K d four hs (fun N => f (loss N))
  simpa only [← exact_loss e q _ K d hw ht kr] using hh


theorem fiber_pair_law (d : Domain A) (four : ∀ x : A, W (x+x)) (hw : sz d W = 2^r)
    (ht : sz d (SumMem P P') = 2^(r-k)) (kr : k ≤ r)
    (hj : sz d (Flags.meet U U') = 2^j)
    (hs : Domain (Fiber U P)) (ks : Domain (Fiber U' P')) (f : Nat → Nat) :
    (hs.sum fun H => ks.sum (fun K => f (missed d r H.val K.val)))*2^(k*j) =
      hs.card*ks.card*matrices k j (fun N => f (loss N)) := by
  rw [hs.swap,← ks.mulRight]
  by_cases hh : ∃ H : Fiber U P, True
  · obtain ⟨H,_⟩ := hh
    have h1 : Base U := H.property.2.1 ▸ dbl_base H.property.1
    have h2 : Base P := H.property.2.2 ▸ soc_base H.property.1
    have wu (x : A) (h : U x) : W x := by
      rw [← H.property.2.1] at h
      exact (flag four H.property.1 _ h).2
    rw [Nat.mul_comm hs.card,Nat.mul_assoc,← ks.const]
    apply ks.congr
    intro K
    have h1' : Base U' := K.property.2.1 ▸ dbl_base K.property.1
    have h2' : Base P' := K.property.2.2 ▸ soc_base K.property.1
    obtain ⟨e⟩ := basis_exists d (meet_base h1 h1') (fun _ hx => wu _ hx.1) hj
    obtain ⟨q⟩ := target_exists d (h2.join h2') (soc_le H K) hw ht kr
    exact fiber_law e q K d four hw ht kr hs f
  · have he (g : Fiber U P → Nat) : hs.sum g = 0 :=
      zero_all hs (fun H => (hh ⟨H,trivial⟩).elim)
    have hz : hs.card = 0 := he _
    simp only [he,hz,Nat.zero_mul,ks.const,Nat.mul_zero]

def fiberDomain (d : Domain A) (U P : A → Prop) : Domain (Fiber U P) :=
  restrict (predicates d) (realization U P)

theorem fiber_card (d : Domain A) (U P : A → Prop) :
    (fiberDomain d U P).card = lifts d U P := by
  have he := restrict_sum (predicates d) (realization U P) (fun _ => 1)
  exact he.symm

def matrixMean (k j : Nat) (f : Nat → Nat) : Rat :=
  (matrices k j (fun N => f (loss N)) : Rat) / ((2^(k*j) : Nat) : Rat)

theorem lift_mean (d : Domain A) (four : ∀ x : A, W (x+x)) (hw : sz d W = 2^r)
    (ht : sz d (SumMem P P') = 2^(r-k)) (kr : k ≤ r)
    (hj : sz d (Flags.meet U U') = 2^j) (f : Nat → Nat) :
    (((fiberDomain d U P).sum fun H => (fiberDomain d U' P').sum
      (fun K => f (missed d r H.val K.val))) : Rat) =
      (lifts d U P : Rat)*lifts d U' P'*matrixMean k j f := by
  have h := fiber_pair_law d four hw ht kr hj (fiberDomain d U P) (fiberDomain d U' P') f
  rw [fiber_card,fiber_card] at h
  have he := congrArg (fun i : Nat => (i : Rat)) h
  simp only [Rat.natCast_mul] at he
  rw [matrixMean,Rat.div_def,← Rat.mul_assoc,← he,Rat.mul_assoc,
    Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.two_pow_pos _))),Rat.mul_one]

end
end Dicyclic.LiftMaps

end
section -- KernelLaw

/-! Conditional laws on an actual upper flag pair and on the two
matrices in the unconditioned experiment. -/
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
def sel (d : Domain X) (s : X → Prop) (f : X → Rat) :=
  rs d (fun x => if s x then f x else 0)
def avg (d : Domain X) (s : X → Prop) (f : X → Rat) := sel d s f / (sz d s : Rat)

theorem sum_eq (l : List X) {f g : X → Rat} (h : ∀ x ∈ l, f x=g x) : sum l f = sum l g :=
  Rat.le_antisymm (sum_mono _ fun x hx => by rw [h x hx];exact Rat.le_refl)
    (sum_mono _ fun x hx => by rw [h x hx];exact Rat.le_refl)

theorem sum_zero (l : List X) : sum l (fun _ => 0) = 0 := by
  induction l <;> simp_all [sum,Rat.add_zero]

theorem sum_swap (l : List X) (v : List Y) (f : X → Y → Rat) :
    sum l (fun x => sum v (f x)) = sum v (fun y => sum l (fun x => f x y)) := by
  induction l with
  | nil => simp [sum,sum_zero]
  | cons x xs ih => simp only [sum,sum_add,ih]

theorem single (l : List X) (h : l.Nodup) (x : X) (hx : x ∈ l) (c : Rat) :
    sum l (fun y => if y=x then c else 0) = c := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp hx with rfl|h
    · rw [sum,ite_eq_left (Eq.refl x),show sum l (fun y => if y=x then c else 0) = 0 from ?_,Rat.add_zero]
      exact Eq.trans (sum_eq l (fun y hy => ite_eq_right (fun (e : y=x) => hn (e ▸ hy)))) (sum_zero l)
    · rw [sum,ite_eq_right (fun (e : a=x) => hn (e.symm ▸ h)),Rat.zero_add,ih hd h]

theorem rs_eq (d : Domain X) {f g : X → Rat} (h : ∀ x, f x = g x) : rs d f = rs d g :=
  congrArg (rs d) (funext h)

theorem rs_nat (d : Domain X) (f : X → Nat) :
    rs d (fun x => (f x : Rat)) = (d.sum f : Rat) := by
  unfold rs Domain.sum
  induction d.items <;> simp_all [sum]

theorem sel_norm (d : Domain X) (s : X → Prop) (f : X → Rat) :
    sel d s f = rs d (fun x => (ind s x : Rat) * f x) := by
  apply rs_eq
  intro x
  by_cases hx : s x <;> simp [ind,hx]

theorem sel_const (d : Domain X) (s : X → Prop) (a : Rat) :
    sel d s (fun _ => a) = (sz d s : Rat)*a := by
  rw [sel_norm]
  change sum d.items (fun x => (ind s x : Rat)*a) = _
  rw [sum_right]
  exact congrArg (·*a) (rs_nat d _)

theorem sel_congr (d : Domain X) (s : X → Prop) {f g : X → Rat} (h : ∀ x, s x → f x=g x) :
    sel d s f = sel d s g := by
  apply rs_eq
  intro x
  split
  · exact h _ (by assumption)
  · rfl

theorem sel_mono (d : Domain X) (s : X → Prop) {f g : X → Rat} (h : ∀ x, s x → f x≤g x) :
    sel d s f ≤ sel d s g := by
  apply sum_mono
  intro x _
  split
  · exact h _ (by assumption)
  · exact Rat.le_refl

theorem sel_mul (d : Domain X) (s : X → Prop) (f : X → Rat) (a : Rat) :
    sel d s (fun x => a*f x) = a*sel d s f := by
  unfold sel rs
  rw [← sum_left]
  apply sum_eq
  intro x _
  split <;> simp

theorem sel_add (d : Domain X) (s : X → Prop) (f g : X → Rat) :
    sel d s (fun x => f x+g x) = sel d s f + sel d s g := by
  unfold sel rs
  rw [← sum_add]
  apply sum_eq
  intro x _
  split <;> simp only [Rat.add_zero]

theorem sel_swap (d : Domain X) (s : X → Prop) (e : Domain Y) (t : Y → Prop)
    (f : X → Y → Rat) :
    sel d s (fun x => sel e t (f x)) = sel e t (fun y => sel d s (fun x => f x y)) := by
  simp only [sel_norm,rs,← sum_left]
  rw [sum_swap]
  exact sum_eq _ (fun _ _ => sum_eq _ (fun _ _ => by rw [← Rat.mul_assoc,Rat.mul_comm _ (ind t _ : Rat),Rat.mul_assoc]))

theorem sel_cast (d : Domain X) (s : X → Prop) (f : X → Nat) :
    sel d s (fun x => (f x : Rat)) = (d.sum (fun x => if s x then f x else 0) : Rat) := by
  rw [← rs_nat]
  apply rs_eq
  intro x
  split <;> rfl

theorem sel_one (d : Domain X) (s : X → Prop) :
    sel d s (fun _ => 1) = (sz d s : Rat) := by rw [sel_const,Rat.mul_one]

theorem sel_event (d : Domain X) (s t : X → Prop) :
    sel d s (fun x => if t x then 1 else 0) = (sz d (fun x => s x ∧ t x) : Rat) := by
  rw [← sel_one]
  apply rs_eq
  intro x
  by_cases hx : s x <;> simp [hx]

theorem avg_unit (d : Domain X) (s : X → Prop) {f : X → Rat} (h : ∀ x, s x → 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ avg d s f ∧ avg d s f ≤ 1 := by
  by_cases hz : sz d s = 0
  · simp [avg,hz,Rat.div_def];decide
  have hp := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hz)
  have hl := sel_mono d s (f := fun _ => 0) (g := f) (fun x hx => (h x hx).1)
  have hu := sel_mono d s (g := fun _ => 1) (f := f) (fun x hx => (h x hx).2)
  rw [sel_const,Rat.mul_zero] at hl
  rw [sel_one] at hu
  unfold avg
  constructor <;> apply Rat.le_of_mul_le_mul_right _ hp
  · rw [Rat.zero_mul,Rat.div_mul_cancel (Rat.ne_of_gt hp)]
    exact hl
  · rw [Rat.one_mul,Rat.div_mul_cancel (Rat.ne_of_gt hp)]
    exact hu

theorem avg_event (d : Domain X) (s t : X → Prop) :
    avg d s (fun x => if t x then 1 else 0) = RelativeFlags.prob d s t := by
  rw [avg,sel_event]
  rfl

theorem avg_constant (d : Domain X) (s : X → Prop) (a : Rat) (hp : 0 < sz d s) :
    avg d s (fun _ => a) = a := by
  rw [avg,sel_const,Rat.mul_comm,Rat.mul_div_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hp))]

theorem avg_close (d : Domain X) (s : X → Prop) {f : X → Rat} {c ε : Rat}
    (h : ∀ x, s x → Close (f x) c ε) (hp : 0 < sz d s) : Close (avg d s f) c ε := by
  have hu := sel_mono d s (f := f) (g := fun _ => c+ε) (fun x hx => (h x hx).1)
  have hl := sel_mono d s (f := fun _ => c) (g := fun x => f x+ε) (fun x hx => (h x hx).2)
  rw [sel_const] at hu
  rw [sel_add,sel_const,sel_const] at hl
  have hs := Rat.natCast_pos.mpr hp
  unfold avg
  constructor <;> apply Rat.le_of_mul_le_mul_right _ hs
  · rw [Rat.div_mul_cancel (Rat.ne_of_gt hs),Rat.mul_comm]
    exact hu
  · rw [Rat.add_mul,Rat.div_mul_cancel (Rat.ne_of_gt hs),Rat.mul_comm ε,Rat.mul_comm c]
    exact hl


theorem unsigned_list (m : Nat) :
    (unsigned m).Nodup ∧ ∀ i, i ∈ unsigned m ↔ i ≤ m := by
  induction m with
  | zero => simp [unsigned]
  | succ m ih =>
    rw [unsigned,List.nodup_cons]
    simp only [ih.1,ih.2,List.mem_cons]
    exact ⟨⟨by omega,trivial⟩,fun i => by omega⟩

theorem sel_swap_sum (d : Domain X) (s : X → Prop) (l : List Y) (f : X → Y → Rat) :
    sel d s (fun x => sum l (f x)) = sum l (fun y => sel d s (fun x => f x y)) := by
  simp only [sel_norm,rs,← sum_left]
  exact sum_swap _ _ _

theorem histogram (d : Domain X) (s : X → Prop) (v : X → Nat) (hv : ∀ x, s x → v x ≤ r)
    (f : Nat → Rat) :
    avg d s (fun x => f (v x)) = sum (unsigned r) (fun i =>
      f i * RelativeFlags.prob d s (fun x => v x = i)) := by
  have h : sel d s (fun x => f (v x)) = sel d s (fun x =>
      sum (unsigned r) (fun i => f i * (if v x=i then 1 else 0))) := by
    apply sel_congr
    intro x hx
    symm
    refine Eq.trans ?_ (single _ (unsigned_list r).1 _ ((unsigned_list r).2 _ |>.mpr (hv x hx)) _)
    apply sum_eq
    intro i _
    by_cases he : v x=i
    · subst i; simp [Rat.mul_one]
    · simp [he,Ne.symm he,Rat.mul_zero]
  rw [avg,h,sel_swap_sum]
  have he (i : Nat) : sel d s (fun x => if v x=i then 1 else 0) =
      (sz d (fun x => s x ∧ v x=i) : Rat) := by
    rw [← sel_one]
    apply rs_eq
    intro x
    by_cases hx : s x <;> simp [hx]
  simp only [sel_mul,he,RelativeFlags.prob,Rat.div_def,sum_right,← Rat.mul_assoc]

theorem tv_left {g h : Nat → Rat} {ε : Rat} (r : Nat)
    (ht : ∀ P : Nat → Prop,
      sum (unsigned r) (fun i => (if P i then 1 else 0) * g i) ≤
      sum (unsigned r) (fun i => (if P i then 1 else 0) * h i) + ε)
    {f : Nat → Rat} (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    sum (unsigned r) (fun i => f i*g i) ≤ sum (unsigned r) (fun i => f i*h i) + ε := by
  let P i := h i ≤ g i
  letI (i : Nat) : Decidable (P i) := Classical.propDecidable _
  have h₀ := ht P
  have he : sum (unsigned r) (fun i => f i*g i - f i*h i) ≤
      sum (unsigned r) (fun i => (if P i then 1 else 0) * g i - (if P i then 1 else 0)*h i) := by
    apply sum_mono
    intro i _
    by_cases hP : P i
    · rw [ite_eq_left hP]
      have aux (a b z : Rat) (h : b ≤ a) (hz : z ≤ 1) : z*a-z*b ≤ 1*a-1*b := by
        have := Rat.mul_le_mul_of_nonneg_right hz (show 0 ≤ a-b by grind);grind
      exact aux _ _ _ hP (hf i).2
    · rw [ite_eq_right hP]
      have aux (a b z : Rat) (h : ¬b ≤ a) (hz : 0 ≤ z) : z*a-z*b ≤ 0*a-0*b := by
        have := Rat.mul_le_mul_of_nonneg_left (show a ≤ b by grind) hz;grind
      exact aux _ _ _ hP (hf i).1
  rw [sum_sub,sum_sub] at he
  have aux (a b c d e : Rat) (h : a-b≤c-d) (h' : c≤d+e) : a≤b+e := by grind
  exact aux _ _ _ _ _ he h₀

theorem tv_weighted (d : Domain X) (e : Domain Y) (s : X → Prop) (t : Y → Prop)
    (v : X → Nat) (w : Y → Nat) (hv : ∀ x, s x → v x ≤ r) (hw : ∀ y, t y → w y ≤ r)
    {ε : Rat} (ht : ∀ P : Nat → Prop, Close (RelativeFlags.prob d s (fun x => P (v x)))
      (RelativeFlags.prob e t (fun y => P (w y))) ε)
    {f : Nat → Rat} (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    Close (avg d s (fun x => f (v x))) (avg e t (fun y => f (w y))) ε := by
  have h₀ (P : Nat → Prop) := ht P
  have h₁ (P : Nat → Prop) := histogram d s v hv (fun i => if P i then 1 else 0)
  have h₂ (P : Nat → Prop) := histogram e t w hw (fun i => if P i then 1 else 0)
  simp only [avg_event] at h₁ h₂
  simp only [h₁,h₂] at h₀
  rw [histogram d s v hv,histogram e t w hw]
  exact ⟨tv_left _ (fun P => (h₀ P).1) hf,tv_left _ (fun P => (h₀ P).2) hf⟩

theorem sel_product (d : Domain X) (e : Domain Y) (s : X → Prop) (t : Y → Prop)
    (f : X → Y → Rat) :
    sel (prodDomain d e) (both s t) (fun a => f a.1 a.2) =
      sel d s (fun x => sel e t (f x)) := by
  let g (a : X × Y) := if both s t a then f a.1 a.2 else 0
  let o := prodDomain d e
  have eq (a : X × Y) : g a = sum o.items (fun z => (ind (fun w => w=z) a : Rat)*g z) := by
    refine Eq.trans (single _ o.distinct a (o.complete a) _).symm ?_
    apply sum_eq
    intro z _
    by_cases h : a=z
    · subst z;simp [ind,Rat.one_mul]
    · simp [ind,h,Ne.symm h]
  change sum o.items g = _
  have hr : sel d s (fun x => sel e t (f x)) =
      sum d.items (fun x => sum e.items (fun y => g (x,y))) := by
    apply sum_eq
    intro x _
    by_cases hx : s x
    · rw [ite_eq_left hx]
      exact sum_eq _ (fun y _ => by simp [g,both,hx])
    · rw [ite_eq_right hx,← sum_zero e.items]
      exact sum_eq _ (fun y _ => by simp [g,both,hx])
  rw [hr]
  have he : (fun x y => g (x,y)) = fun x y =>
      sum o.items (fun z => (ind (fun w => w=z) (x,y) : Rat)*g z) :=
    funext fun x => funext fun y => eq (x,y)
  rw [show (fun x => sum e.items fun y => g (x,y)) =
    (fun x => sum e.items fun y => sum o.items (fun z =>
      (ind (fun w => w=z) (x,y) : Rat)*g z)) from congrArg
      (fun f : X → Y → Rat => fun x => sum e.items (f x)) he]
  simp only [sum_swap e.items o.items]
  rw [sum_swap]
  apply sum_eq
  intro z _
  simp only [sum_right]
  change g z = rs d (fun x => rs e (fun y => (ind (fun w => w=z) (x,y) : Rat))) * g z
  simp only [rs_nat]
  rw [← product_sum d e o (ind (fun w => w=z)),← sz,sz_one]
  simp


def UnitTest (f : Nat → Rat) := ∀ i, 0 ≤ f i ∧ f i ≤ 1

/-- A uniform map to the k-space from a j-dimensional kernel. -/
def lastMap (f : Nat → Rat) (k j : Nat) :=
  avg (matDomain k j) (fun _ => True) (fun N => f (loss N))

def experiment (f : Nat → Rat) (k l c : Nat) :=
  avg (matDomain l c) (fun _ => True) (fun M => lastMap f k (nullity l c M))

def trial (p : Params) (f : Nat → Rat) : Kernel := fun i j u v t =>
  experiment f (p.k j v t) (p.gap i j+p.gap u v) (p.cols j v t)

theorem last_unit {f : Nat → Rat} (hf : UnitTest f) (k : Nat) : UnitTest (lastMap f k) :=
  fun _ => avg_unit _ _ (fun _ _ => hf _)

theorem trial_unit {f : Nat → Rat} (hf : UnitTest f) (p : Params) : Test (trial p f) :=
  fun _ _ _ _ _ => avg_unit _ _ (fun _ _ => last_unit hf _ _)

theorem matrix_prob (r c : Nat) (P : Mat r c → Prop) :
    RelativeFlags.prob (matDomain r c) (fun _ => True) P = MatrixHit.prob r c P := by
  rw [RelativeFlags.prob,sz_full,mat_card,sz,mat_sum]
  simp only [true_and]
  rfl

theorem last_nat (f : Nat → Nat) (k j : Nat) :
    lastMap (fun x => (f x : Rat)) k j = matrixMean k j f := by
  rw [lastMap,avg,sz_full,mat_card,sel_cast,mat_sum]
  simp only [ite_true]
  rfl

def fixed (d : Domain A) (P P' : A → Prop) (b b' k : Nat) (f : Nat → Rat) :=
  avg (prodDomain (predicates d) (predicates d))
    (both (lower d P b) (lower d P' b'))
    (fun z => lastMap f k (sz d (Flags.meet z.1 z.2)).log2)

theorem fixed_unit (d : Domain A) (P P' : A → Prop) (b b' k : Nat) {f : Nat → Rat}
    (hf : UnitTest f) :
    0 ≤ fixed d P P' b b' k f ∧ fixed d P P' b b' k f ≤ 1 :=
  avg_unit _ _ (fun _ _ => last_unit hf _ _)

theorem full_meet (d : Domain A) (h : lower d P b S) (h' : lower d P' b' T) :
    commonRank d (Flags.meet P P') S T = (sz d (Flags.meet S T)).log2 := by
  have he : Flags.meet (Flags.meet S (Flags.meet P P')) (Flags.meet T (Flags.meet P P')) =
      Flags.meet S T := by
    funext a
    apply propext
    constructor
    · exact fun ha => ⟨ha.1.1,ha.2.1⟩
    · rintro ⟨ha,hb⟩
      have hx := And.intro (h.2.2.1 _ ha) (h'.2.2.1 _ hb)
      exact ⟨⟨ha,hx⟩,hb,hx⟩
  rw [commonRank,he]

/-- The cost of removing both full-rank conditions is independent of
the output dimension k and of the choice of the two upper spaces. -/
theorem fixed_error (d : Domain A) (p : Base P) (p' : Base P')
    (wp : ∀ x, P x → W x) (wp' : ∀ x, P' x → W x)
    (hp : sz d P = 2^c) (hp' : sz d P' = 2^c') (hm : sz d (Flags.meet P P') = 2^m)
    (bc : b ≤ c) (bc' : b' ≤ c') (k : Nat) {f : Nat → Rat} (hf : UnitTest f) :
    Close (fixed d P P' b b' k f) (experiment f k (c-b+(c'-b')) m) (q b+q b') := by
  have mc : m ≤ c := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (by rw [← hm,← hp];exact sz_mono (fun _ h => h.1))
  have mc' : m ≤ c' := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (by rw [← hm,← hp'];exact sz_mono (fun _ h => h.2))
  let o := prodDomain (predicates d) (predicates d)
  let s := both (lower d P b) (lower d P' b')
  let rank (z : (A → Prop) × (A → Prop)) := (sz d (Flags.meet z.1 z.2)).log2
  have hv (z) (hz : s z) : rank z ≤ m := by
    have he : ∀ x, Flags.meet z.1 z.2 x → Flags.meet P P' x :=
      fun _ h => ⟨hz.1.2.2.1 _ h.1,hz.2.2.2.1 _ h.2⟩
    obtain ⟨a,ha,hz'⟩ := InternalBounds.dim_exists d (meet_base hz.1.1 hz.2.1) (meet_base p p') he hm
    unfold rank
    rw [hz',Nat.log2_two_pow]
    exact ha
  have he (E : Nat → Prop) : Close (RelativeFlags.prob o s (fun z => E (rank z)))
      (RelativeFlags.prob (matDomain (c-b+(c'-b')) m) (fun _ => True)
        (fun M => E (nullity _ _ M))) (q b+q b') := by
    have h := common_error d (meet_base p p') p p' (fun _ h => h.1) (fun _ h => h.2)
      wp wp' hm (a := c-m) (b := c'-m)
      (by rw [Nat.add_sub_of_le mc,hp]) (by rw [Nat.add_sub_of_le mc',hp'])
      (show c-b ≤ m+(c-m) by omega) (show c'-b' ≤ m+(c'-m) by omega) E
    rw [show m+(c-m)-(c-b)=b by omega,show m+(c'-m)-(c'-b')=b' by omega] at h
    rw [matrix_prob]
    have eq : RelativeFlags.prob o s (fun z => E (rank z)) =
        commonProb d (Flags.meet P P') P P' b b' E := by
      unfold commonProb joint RelativeFlags.prob
      have heq : (fun z => s z ∧ E (rank z)) =
          (fun z => s z ∧ E (commonRank d (Flags.meet P P') z.1 z.2)) := by
        funext z
        by_cases hs : s z
        · rw [full_meet d hs.1 hs.2]
        · simp [hs]
      rw [heq]
    rw [eq]
    exact h
  exact tv_weighted o _ s _ rank _ hv (fun M _ => (nullity_spec _ _ M).1) he (last_unit hf k)

end
end Dicyclic.KernelLaw

end
section -- FlagScale

/-! Convert the centered weights of §4 to the actual pair counts. -/
namespace Dicyclic.FlagScale

set_option maxHeartbeats 600000
open Dicyclic.Tails Dicyclic.Variation Dicyclic.GaussianProducts Dicyclic.MomentWeights

def flagCount (n m b c : Nat) : Nat :=
  Flags.gauss n (c-m) * Flags.gauss c b * 2^(b*(n+m-c)+2*(n+m)-b-c)

def base (p : Params) (n : Nat) : Int :=
  let u : Int := (r p n / 2 : Nat)
  let v := u + p.d
  (u+1)*((r p n:Int)-u) + (v-m p+1)*((r p n:Int)-v)

def scale (p : Params) (n : Nat) : Rat := Q (-(base p n + base p n)) * recip n

theorem scale_pos (p : Params) (n : Nat) : 0 < scale p n :=
  Rat.mul_pos (Q_pos _) (recip_pos _)

def w (n m b c : Nat) := (c-m)*(n-(c-m)) + b*(c-b) + (b*(n+m-c)+2*(n+m)-b-c)

theorem weight {n m b c : Nat} (ha : m ≤ c) (hc : c ≤ n+m) (hb : b ≤ c) :
    (w n m b c : Int) = ((c:Int)-m+1)*((n:Int)+m-c) + ((b:Int)+1)*((n:Int)+m-b) := by
  unfold w
  have hg : c-m ≤ n := by omega
  have h : b ≤ b*(n+m-c)+2*(n+m) := by omega
  have hu : c ≤ b*(n+m-c)+2*(n+m)-b := by omega
  rw [Int.natCast_add,Int.natCast_add,Int.natCast_mul,Int.natCast_mul,
    Int.natCast_sub hg,Int.natCast_sub ha,Int.natCast_sub hb,Int.natCast_sub hu,
    Int.natCast_sub h,Int.natCast_add,Int.natCast_mul,Int.natCast_mul,
    Int.natCast_sub hc,Int.natCast_add]
  grind

theorem shifted (p : Params) (n : Nat) (i j : Int) (hp : r p n % 2 = p.s)
    (hb : 0 ≤ B p n i) (hg : (m p:Int) ≤ C p n j) (hc : C p n j ≤ r p n) (hi : p.ok i j) :
    (w n (m p) (B p n i).toNat (C p n j).toNat : Int) =
      base p n - i*(i+p.A) - j*(j+p.C) := by
  have hbc : B p n i ≤ C p n j := by unfold Params.ok at hi;unfold B C;omega
  have h1 : m p ≤ (C p n j).toNat := by omega
  have h2 : (C p n j).toNat ≤ n+m p := by unfold r at hc;omega
  have h3 : (B p n i).toNat ≤ (C p n j).toNat := by omega
  rw [weight h1 h2 h3,Int.toNat_of_nonneg hb,Int.toNat_of_nonneg (by omega)]
  have hr : (r p n:Int) = 2*((r p n / 2:Nat):Int) + p.s := by omega
  rw [show (n:Int)+m p = (r p n:Int) by unfold r;omega]
  unfold B C base Params.A Params.C
  have he : (m p:Int) = 2*(p.d:Int)+p.e := by unfold m;omega
  rw [hr,he]
  grind


theorem gauss_as_Q {a : Int} (ha : -1 ≤ a) (hb : a ≤ 1) (x : Int) :
    gauss a x = Q (x*(x+a)) := by
  have hs : 0 ≤ x*(x+a) := by
    by_cases hp : 0 < x
    · exact Int.mul_nonneg (by omega) (by omega)
    by_cases hn : x < 0
    · have he : 0 ≤ (-x)*(-(x+a)) := Int.mul_nonneg (by omega) (by omega)
      rw [Int.neg_mul_neg] at he
      exact he
    rw [show x=0 by omega,Int.zero_mul];omega
  unfold gauss
  rw [← Q_nat,Int.toNat_of_nonneg hs]

theorem one_flag (p : Params) (n : Nat) (i j : Int) (hp : r p n % 2 = p.s)
    (hb : 0 ≤ B p n i) (hg : (m p:Int) ≤ C p n j) (hc : C p n j ≤ r p n) (hi : p.ok i j) :
    (flagCount n (m p) (B p n i).toNat (C p n j).toNat : Rat) =
    Q (-(base p n)) * (gauss p.A i * gauss p.C j) *
      (flagFactor n (B p n i).toNat (C p n j).toNat (a p n j) * recip (p.gap i j)) := by
  have hbc : B p n i ≤ C p n j := by unfold Params.ok at hi;unfold B C;omega
  have h1 : (C p n j).toNat - m p ≤ n := by unfold r at hc;omega
  have h2 : (B p n i).toNat ≤ (C p n j).toNat := by omega
  have hz := flag h1 h2 ((B p n i).toNat * (n + m p - (C p n j).toNat)
    + 2*(n+m p) - (B p n i).toNat - (C p n j).toNat)
  have he : a p n j = (C p n j).toNat-m p := by unfold a;omega
  have hg' : p.gap i j = (C p n j).toNat - (B p n i).toNat := by
    unfold Params.gap
    unfold B C at *
    omega
  have hs := p.hs
  have hu := p.he
  rw [he,hg',← hz,gauss_as_Q (a:=p.A) (by unfold Params.A;omega) (by unfold Params.A;omega),
    gauss_as_Q (a:=p.C) (by unfold Params.C;omega) (by unfold Params.C;omega),
    ← Q_add,← Q_add,show -base p n+(i*(i+p.A)+j*(j+p.C)) =
        -(w n (m p) (B p n i).toNat (C p n j).toNat : Int) by
          rw [shifted p n i j hp hb hg hc hi]; omega]
  let r0 := w n (m p) (B p n i).toNat (C p n j).toNat
  let y := (flagCount n (m p) (B p n i).toNat (C p n j).toNat : Rat)
  change y = Q (-(r0:Int)) * (y*q r0)
  rw [Q_neg,Q_nat]
  have := Rat.inv_mul_cancel _ (Rat.ne_of_gt (q_pos r0))
  grind


theorem level (p : Params) (n : Nat) (i j u v : Int) (t : Nat) (hp : r p n % 2 = p.s)
    (hv : valid p n i j u v t) (h1 : p.ok i j) (h2 : p.ok u v) :
    scale p n * finiteWeight p n i j u v t =
      (flagCount n (m p) (B p n i).toNat (C p n j).toNat : Rat) *
      (flagCount n (m p) (B p n u).toNat (C p n v).toNat : Rat) *
      chance n ((C p n j).toNat-m p) ((C p n v).toNat-m p) (p.h j v t) := by
  obtain ⟨a₁,a₂,h₁,h₂,hk,_,_⟩ := offset_id hp hv h1 h2
  obtain ⟨b₁,b₂,g₁,g₂,c₁,c₂⟩ := hv
  have he : a p n j = (C p n j).toNat-m p := by unfold a;omega
  have he' : a p n v = (C p n v).toNat-m p := by unfold a;omega
  have ht : valid p n i j u v t := ⟨b₁,b₂,g₁,g₂,c₁,c₂⟩
  rw [finite_formula,ite_eq_left ht,one_flag p n i j hp b₁ (by omega) c₁ h1,
    one_flag p n u v hp b₂ (by omega) c₂ h2,← he,← he',intersection h₁ h₂ a₁ (by omega),
    show n-a p n j-(a p n v - p.h j v t) = p.k j v t by omega]
  rw [Params.mass,ite_eq_left ⟨h1,h2⟩,Params.bare,scale,
    show -(base p n + base p n) = -base p n + -base p n by omega,Q_add]
  have hh : ∀ x y : Rat, recip n * (x*(P n*y)) = x*y := by
    intro x y
    have := P_cancel n
    grind
  rw [Rat.mul_assoc (Q _ * Q _) (recip n),hh]
  grind


end Dicyclic.FlagScale

end
section -- FlagLaw

/-! Exact weighted law of a pair of flags at a level of the centered sum. -/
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
def upperPair (d : Domain A) (E : A → Prop) (c c' l : Nat) (z : Pair A) :=
  upper d E c z.1 ∧ upper d E c' z.2 ∧ sz d (Flags.meet z.1 z.2) = 2^l

def outerAvg (d : Domain A) (E : A → Prop) (b c b' c' l k : Nat) (f : Nat → Rat) :=
  avg (pairsOf d) (upperPair d E c c' l) (fun z => fixed d z.1 z.2 b b' k f)

def corrected (p : Params) (n : Nat) (d : Domain A) (E : A → Prop) (f : Nat → Rat) :
    Kernel := fun i j u v t =>
  outerAvg d E (B p n i).toNat (C p n j).toNat (B p n u).toNat (C p n v).toNat
    (p.cols j v t) (p.k j v t) f

theorem corrected_test (p : Params) (n : Nat) (d : Domain A) (E : A → Prop)
    {f : Nat → Rat} (hf : UnitTest f) : Test (corrected p n d E f) :=
  fun _ _ _ _ _ => avg_unit _ _ (fun _ _ => fixed_unit d _ _ _ _ _ hf)

/-- Simultaneous dimension and feasibility constraints at one level. -/
structure Level (n m b c b' c' l k : Nat) : Prop where
  bc : b ≤ c
  bc' : b' ≤ c'
  ml : m ≤ l
  lc : l ≤ c
  lc' : l ≤ c'
  kr : k ≤ n+m
  rank : c+c'-l = n+m-k

variable {n m : Nat}

theorem level_of_valid {p : Params} {i j u v : Int} {t : Nat}
    (hp : Variation.r p n % 2 = p.s) (hv : valid p n i j u v t)
    (hi : p.ok i j) (hu : p.ok u v) :
    Level n (Variation.m p) (B p n i).toNat (C p n j).toNat (B p n u).toNat
      (C p n v).toNat (p.cols j v t) (p.k j v t) := by
  obtain ⟨a₁,a₂,h₁,h₂,hk,g₁,g₂⟩ := offset_id hp hv hi hu
  unfold valid at hv
  have he : p.cols j v t = Variation.m p + p.h j v t := by
    unfold Params.cols Variation.m; omega
  unfold a at *
  constructor <;> omega

theorem upper_card (d : Domain A) (e : Base E) (we : ∀ x, E x → W x)
    (me : sz d E = 2^m) (hw : sz d W = 2^(n+m))
    (g : Level n m b c b' c' l k) :
    sz (pairsOf d) (upperPair d E c c' l) =
      Flags.gauss n (c-m) * ways n (c-m) (c'-m) (l-m) := by
  obtain ⟨_,_,ml,lc,lc',kr,rank⟩ := g
  have mc : m ≤ c := by omega
  have cr : c ≤ n+m := by omega
  have hp := RelativeFlags.relative_count d e wbase we (fun _ hx => hx) me hw mc cr
  rw [Nat.add_sub_cancel] at hp
  rw [← hp,pairsOf,sz,sz,product_sum (predicates d) (predicates d),← Domain.mulRight]
  apply Domain.congr
  intro P
  by_cases hh : upper d E c P
  · rw [show ind (subs d E W (2^c)) P = 1 from ite_eq_left hh,Nat.one_mul]
    have ht := intersection_count d e hh.1 wbase hh.2.1 hh.2.2.1 (fun _ hx => hx)
      (show l-m ≤ c-m by omega) (show l-m ≤ c'-m by omega)
      (show c-m ≤ n by omega) (by omega)
      (by rw [me,Nat.pow_sub_mul_pow _ mc,hh.2.2.2]) (by rw [me,← Nat.pow_add,hw])
    rw [me,Nat.pow_sub_mul_pow _ ml,Nat.pow_sub_mul_pow _ (show m ≤ c' by omega)] at ht
    unfold ways
    rw [← ht]
    apply Domain.congr
    intro T
    have hc : Flags.meet T P = Flags.meet P T := funext fun _ => propext and_comm
    unfold upper at hh
    simp only [ind,upperPair,hc,and_iff_right hh,upper]
  · simp [ind,upperPair,hh,show ¬ subs d E W (2^c) P from hh,Domain.const]

theorem upper_pos (d : Domain A) (e : Base E) (we : ∀ x, E x → W x)
    (me : sz d E = 2^m) (hw : sz d W = 2^(n+m))
    (g : Level n m b c b' c' l k) :
    0 < sz (pairsOf d) (upperPair d E c c' l) := by
  rw [upper_card d e we me hw g,ways]
  obtain ⟨_,_,ml,lc,lc',kr,rank⟩ := g
  repeat' first | apply Nat.mul_pos | exact Nat.two_pow_pos _ | exact Rat.natCast_pos.mp (positive (by omega))

theorem corrected_coupled {p : Params} (d : Domain A) (e : Base E) (we : ∀ x, E x → W x)
    (me : sz d E = 2^(Variation.m p)) (hw : sz d W = 2^(Variation.r p n))
    (hp : Variation.r p n % 2 = p.s) {f : Nat → Rat} (hf : UnitTest f) :
    Coupled p n (corrected p n d E f) (trial p f) := by
  intro i j u v t hv hi hu
  have g := level_of_valid hp hv hi hu
  obtain ⟨_,_,_,_,_,g₁,g₂⟩ := offset_id hp hv hi hu
  apply avg_close _ _ _ (upper_pos d e we me hw g)
  intro z hz
  rw [trial,show p.gap i j = (C p n j).toNat-(B p n i).toNat by omega,
    show p.gap u v = (C p n v).toNat-(B p n u).toNat by omega]
  exact fixed_error d hz.1.1 hz.2.1.1 hz.1.2.2.1 hz.2.1.2.2.1 hz.1.2.2.2
    hz.2.1.2.2.2 hz.2.2 g.bc g.bc' _ hf


def stratum (d : Domain A) (E : A → Prop) (b c b' c' l : Nat) (z : Pair A) :=
  classAt d E b c z.1 ∧ classAt d E b' c' z.2 ∧ sz d (Flags.meet (soc z.1) (soc z.2)) = 2^l

def upperOf (z : Pair A) : Pair A := (soc z.1,soc z.2)
def lowerOf (z : Pair A) : Pair A := (dbl z.1,dbl z.2)
def weightAt (d : Domain A) (r : Nat) (f : Nat → Nat) (z : Pair A) :=
  d.card / sz d z.1 * (d.card / sz d z.2 * f (missed d r z.1 z.2))
def cell (d : Domain A) (E : A → Prop) (r b c b' c' l : Nat) (f : Nat → Nat) :=
  (pairsOf d).sum (fun z => if stratum d E b c b' c' l z then weightAt d r f z else 0)

theorem split_flag (d : Domain A) (four : ∀ x : A, W (x+x)) (we : ∀ x, E x → W x) :
    (dbl H = U ∧ soc H = P ∧ classAt d E b c H) ↔
    (upper d E c P ∧ lower d P b U ∧ realization U P H) := by
  constructor
  · rintro ⟨rfl,rfl,hh,eh,hb,hc⟩
    exact ⟨⟨soc_base hh,fun x hx => ⟨eh x hx,we x hx⟩,fun _ hx => hx.2,hc⟩,
      ⟨dbl_base hh,by rintro _ rfl;exact (dbl_base hh).zero,flag four hh,hb⟩,hh,rfl,rfl⟩
  · rintro ⟨hp,hu,hh,rfl,rfl⟩
    exact ⟨rfl,rfl,hh,fun x hx => (hp.2.1 x hx).1,hu.2.2.2,hp.2.2.2⟩

theorem split_pair (d : Domain A) (four : ∀ x : A, W (x+x)) (we : ∀ x, E x → W x)
    (x y z : Pair A) :
    (lowerOf z = y ∧ upperOf z = x ∧ stratum d E b c b' c' l z) ↔
    (upperPair d E c c' l x ∧ both (lower d x.1 b) (lower d x.2 b') y ∧
      both (realization y.1 x.1) (realization y.2 x.2) z) := by
  constructor
  · rintro ⟨rfl,rfl,h₁,h₂,hl⟩
    obtain ⟨a,b,u⟩ := (split_flag d four we).mp ⟨rfl,rfl,h₁⟩
    obtain ⟨a',b',u'⟩ := (split_flag d four we).mp ⟨rfl,rfl,h₂⟩
    exact ⟨⟨a,a',hl⟩,⟨b,b'⟩,u,u'⟩
  · rintro ⟨⟨a,a',hl⟩,⟨b,b'⟩,u,u'⟩
    obtain ⟨u₁,v₁,h₁⟩ := (split_flag d four we).mpr ⟨a,b,u⟩
    obtain ⟨u₂,v₂,h₂⟩ := (split_flag d four we).mpr ⟨a',b',u'⟩
    exact ⟨Prod.ext u₁ u₂,Prod.ext v₁ v₂,h₁,h₂,by rw [v₁,v₂];exact hl⟩

def perLift (d : Domain A) (r : Nat) (f : Nat → Nat) (x y : Pair A) :=
  (pairsOf d).sum (fun z => if both (realization y.1 x.1) (realization y.2 x.2) z
    then weightAt d r f z else 0)

theorem cell_split (d : Domain A) (four : ∀ x : A, W (x+x)) (we : ∀ x, E x → W x)
    (r b c b' c' l : Nat) (f : Nat → Nat) :
    cell d E r b c b' c' l f =
      (pairsOf d).sum (fun x => if upperPair d E c c' l x then
        (pairsOf d).sum (fun y => if both (lower d x.1 b) (lower d x.2 b') y then
          perLift d r f x y else 0) else 0) := by
  let o := pairsOf d
  rw [cell,o.split o upperOf]
  apply o.congr
  intro x
  rw [o.split o lowerOf]
  have pull (p : Prop) (g : Pair A → Nat) :
      (if p then o.sum g else 0) = o.sum (fun z => if p then g z else 0) := by
    by_cases hp : p <;> simp [hp,Domain.const]
  rw [pull]
  apply o.congr
  intro y
  rw [perLift,pull,pull]
  apply o.congr
  intro z
  have combine (a b : Prop) [Decidable a] [Decidable b] (k : Nat) : (if a then (if b then k else 0) else 0) =
      if a ∧ b then k else 0 := by by_cases h : a <;> simp [h]
  simp only [combine,split_pair d four we]

theorem index (d : Domain A) (four : ∀ x : A, W (x+x))
    (onto : ∀ z : A, W z → ∃ x, x+x=z) {r : Nat} (hw : sz d W = 2^r)
    (hp : upper d E c P) (hu : lower d P b U) (hh : realization U P H)
    (bc : b ≤ c) (cr : c ≤ r) : d.card / sz d H = 2^(2*r-b-c) := by
  rw [subgroup_size d hh.1,hh.2.2,hh.2.1,hp.2.2.2,hu.2.2.2,cardinal_square d four onto,hw,
    ← Nat.pow_add,← Nat.pow_add,show r+r=2*r-b-c+(c+b) by omega,Nat.pow_add]
  exact Nat.mul_div_cancel _ (Nat.two_pow_pos _)

theorem perLift_restrict (d : Domain A) (r : Nat) (f : Nat → Nat) (x y : Pair A) :
    perLift d r f x y =
      (fiberDomain d y.1 x.1).sum fun H => (fiberDomain d y.2 x.2).sum fun K =>
        weightAt d r f (H.val,K.val) := by
  rw [perLift,pairsOf,product_sum (predicates d) (predicates d)]
  unfold fiberDomain
  rw [← InternalBounds.restrict_sum (predicates d) _ (fun H =>
    (Types.restrict (predicates d) (realization y.2 x.2)).sum fun K => weightAt d r f (H,K.val))]
  apply Domain.congr
  intro H
  rw [← InternalBounds.restrict_sum (predicates d) _ (fun K => weightAt d r f (H,K))]
  by_cases hh : realization y.1 x.1 H <;> simp [both,hh,Domain.const]


def multiplicity (r b c : Nat) := 2^(b*(r-c)+2*r-b-c)

theorem perLift_eval (d : Domain A) (four : ∀ x : A, W (x+x))
    (onto : ∀ z : A, W z → ∃ x, x+x=z) (hw : sz d W = 2^(n+m))
    (g : Level n m b c b' c' l k) (f : Nat → Nat)
    (x y : Pair A) (hx : upperPair d E c c' l x)
    (hy : both (lower d x.1 b) (lower d x.2 b') y) :
    (perLift d (n+m) f x y : Rat) =
      ((multiplicity (n+m) b c : Rat)*multiplicity (n+m) b' c') *
        lastMap (fun i => (f i : Rat)) k (sz d (Flags.meet y.1 y.2)).log2 := by
  obtain ⟨bc,bc',_,lc,lc',kr,rank⟩ := g
  have cr : c ≤ n+m := by omega
  have cr' : c' ≤ n+m := by omega
  have he : perLift d (n+m) f x y =
      2^(2*(n+m)-b-c) * 2^(2*(n+m)-b'-c') *
        ((fiberDomain d y.1 x.1).sum fun H => (fiberDomain d y.2 x.2).sum
          (fun K => f (missed d (n+m) H.val K.val))) := by
    rw [perLift_restrict,← Domain.mulLeft]
    apply Domain.congr
    intro H
    rw [← Domain.mulLeft]
    apply Domain.congr
    intro K
    rw [weightAt,index d four onto hw hx.1 hy.1 H.property bc cr,
      index d four onto hw hx.2.1 hy.2 K.property bc' cr',Nat.mul_assoc]
  have ht := RelativeFlags.sum_dim d hx.1.1 hx.2.1.1 hx.1.2.2.2 hx.2.1.2.2.2 hx.2.2
  rw [rank] at ht
  obtain ⟨j,_,hj⟩ := InternalBounds.dim_exists d (meet_base hy.1.1 hy.2.1) hy.1.1
    (fun _ a => a.1) hy.1.2.2.2
  rw [he,Rat.natCast_mul,lift_mean d four hw ht kr hj f,hj,Nat.log2_two_pow,last_nat,
    lift_card d hy.1.1 hx.1.1 hy.1.2.2.1 hx.1.2.2.1 onto hy.1.2.2.2 hx.1.2.2.2 hw,
    lift_card d hy.2.1 hx.2.1.1 hy.2.2.2.1 hx.2.1.2.2.1 onto hy.2.2.2.2 hx.2.1.2.2.2 hw]
  have hm {b c : Nat} (bc : b ≤ c) (cr : c ≤ n+m) :
      multiplicity (n+m) b c = 2^(b*(n+m-c))*2^(2*(n+m)-b-c) := by
    rw [multiplicity,← Nat.pow_add,show b*(n+m-c)+2*(n+m)-b-c =
      b*(n+m-c)+(2*(n+m)-b-c) by omega]
  rw [hm bc cr,hm bc' cr']
  simp only [Rat.natCast_mul]
  grind

theorem lower_size (d : Domain A) (hp : upper d E c P) (bc : b ≤ c) :
    sz (predicates d) (lower d P b) = Flags.gauss c b := by
  have z : Base (fun x : A => x=0) := ⟨rfl,by grind,by grind⟩
  have h := subspace_count d z hp.1 hp.2.2.1 (by rintro _ rfl; exact hp.1.zero)
    bc (by rw [sz_one,Nat.mul_one,hp.2.2.2])
  rw [sz_one,Nat.mul_one] at h
  exact h

theorem sel_average (d : Domain X) (s : X → Prop) (f : X → Rat) (hp : 0 < sz d s) :
    sel d s f = (sz d s : Rat)*avg d s f := by
  rw [avg,Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hp))]

theorem lower_mass (d : Domain A) (hp : upper d E c P) (hp' : upper d E c' P')
    (bc : b ≤ c) (bc' : b' ≤ c') (k : Nat) (f : Nat → Rat) :
    sel (pairsOf d) (both (lower d P b) (lower d P' b'))
      (fun y => lastMap f k (sz d (Flags.meet y.1 y.2)).log2) =
    ((Flags.gauss c b : Rat)*Flags.gauss c' b') * fixed d P P' b b' k f := by
  rw [sel_average,pairsOf,product_size,lower_size d hp bc,lower_size d hp' bc',Rat.natCast_mul]
  · rfl
  rw [pairsOf,product_size,lower_size d hp bc,lower_size d hp' bc']
  exact Nat.mul_pos (Rat.natCast_pos.mp (positive bc)) (Rat.natCast_pos.mp (positive bc'))


theorem cell_eval (d : Domain A) (four : ∀ x : A, W (x+x))
    (onto : ∀ z : A, W z → ∃ x, x+x=z) (e : Base E) (we : ∀ x, E x → W x)
    (me : sz d E = 2^m) (hw : sz d W = 2^(n+m))
    (g : Level n m b c b' c' l k) (f : Nat → Nat) :
    (cell d E (n+m) b c b' c' l f : Rat) =
      (flagCount n m b c : Rat)*flagCount n m b' c' * chance n (c-m) (c'-m) (l-m) *
      outerAvg d E b c b' c' l k (fun i => (f i : Rat)) := by
  let a := (multiplicity (n+m) b c : Rat)*multiplicity (n+m) b' c'
  let w := a*((Flags.gauss c b : Rat)*Flags.gauss c' b')
  let F (x : Pair A) := fixed d x.1 x.2 b b' k (fun i => (f i : Rat))
  have he : (cell d E (n+m) b c b' c' l f : Rat) =
      sel (pairsOf d) (upperPair d E c c' l) (fun x => w * F x) := by
    rw [cell_split d four we,← sel_cast]
    apply sel_congr
    intro x hx
    rw [← sel_cast]
    refine Eq.trans (sel_congr _ _ (perLift_eval d four onto hw g f x · hx ·)) ?_
    rw [sel_mul,lower_mass d hx.1 hx.2.1 g.bc g.bc',← Rat.mul_assoc]
  rw [he,sel_mul,sel_average _ _ F (upper_pos d e we me hw g),
    upper_card d e we me hw g,Rat.natCast_mul,← Rat.mul_assoc]
  apply congrArg (· * outerAvg d E b c b' c' l k (fun i => (f i : Rat)))
  have cr' : c'-m ≤ n := by
    obtain ⟨_,_,_,_,_,_,_⟩ := g
    omega
  have hx := Rat.mul_inv_cancel _ (Rat.ne_of_gt (positive cr'))
  simp only [w,a,multiplicity,chance,Rat.div_def,flagCount,Rat.natCast_mul]
  grind

theorem corrected_one {p : Params} (d : Domain A) (e : Base E) (we : ∀ x, E x → W x)
    (me : sz d E = 2^(Variation.m p)) (hw : sz d W = 2^(Variation.r p n))
    (hp : Variation.r p n % 2 = p.s) {i j u v : Int} {t : Nat}
    (hv : valid p n i j u v t) (hi : p.ok i j) (hu : p.ok u v) :
    corrected p n d E (fun _ => 1) i j u v t = 1 := by
  have g := level_of_valid hp hv hi hu
  have avg_eq {X : Type} (o : Domain X) (s : X → Prop) (f : X → Rat) (hs : 0 < sz o s)
      (h : ∀ x, s x → f x=1) : avg o s f = 1 := by
    rw [← avg_constant o s 1 hs]
    exact congrArg (· / (sz o s : Rat)) (sel_congr o s h)
  apply avg_eq _ _ _ (upper_pos d e we me hw g)
  intro x hx
  apply avg_eq
  · rw [product_size,lower_size d hx.1 g.bc,lower_size d hx.2.1 g.bc']
    exact Nat.mul_pos (Rat.natCast_pos.mp (positive g.bc)) (Rat.natCast_pos.mp (positive g.bc'))
  intro y _
  apply avg_constant
  rw [sz_full,mat_card]
  exact Nat.two_pow_pos _


theorem corrected_linear {p : Params} (d : Domain A) (E : A → Prop)
    {f g : Nat → Rat} {a : Rat} (hf : ∀ x, x ≤ Variation.r p n → f x=a*g x)
    {j v : Int} {t : Nat} (hk : p.k j v t ≤ Variation.r p n) (i u : Int) :
    corrected p n d E f i j u v t = a * corrected p n d E g i j u v t := by
  have lin {X : Type} (o : Domain X) (s : X → Prop) (y z : X → Rat)
      (he : ∀ x, s x → y x=a*z x) : avg o s y = a*avg o s z := by
    rw [avg,sel_congr o s he,sel_mul,avg,Rat.div_def,Rat.div_def,Rat.mul_assoc]
  apply lin
  intro x _
  apply lin
  intro y _
  apply lin
  intro M _
  exact hf _ (Nat.le_trans (Nat.sub_le _ _) hk)

def atLevel (p : Params) (n : Nat) (i j u v : Int) (t : Nat) :=
  valid p n i j u v t ∧ p.ok i j ∧ p.ok u v

def levelTest (p : Params) (n : Nat) (d : Domain A) (E : A → Prop)
    (f : Nat → Nat) : Kernel := fun i j u v t =>
  if atLevel p n i j u v t then
    (cell d E (Variation.r p n) (B p n i).toNat (C p n j).toNat (B p n u).toNat
      (C p n v).toNat (p.cols j v t) f : Rat)
  else 0

theorem mass_zero {p : Params} {i j u v : Int} {t : Nat}
    (hx : ¬ atLevel p n i j u v t) : finiteWeight p n i j u v t = 0 := by
  rw [finiteWeight]
  split
  next hv =>
    have he : ¬ (p.ok i j ∧ p.ok u v) := fun h => hx ⟨hv,h⟩
    rw [Params.mass,ite_eq_right he,Rat.zero_mul]
  next => rfl

theorem level_test {p : Params} (d : Domain A) (four : ∀ x : A, W (x+x))
    (onto : ∀ z : A, W z → ∃ x, x+x=z) (e : Base E) (we : ∀ x, E x → W x)
    (me : sz d E = 2^(Variation.m p)) (hw : sz d W = 2^(Variation.r p n))
    (hp : Variation.r p n % 2 = p.s) (f : Nat → Nat) (i j u v : Int) (t : Nat) :
    levelTest p n d E f i j u v t =
      scale p n * weightTest (finiteWeight p n)
        (corrected p n d E (fun i => (f i : Rat))) i j u v t := by
  rw [levelTest,weightTest,← Rat.mul_assoc]
  split
  next ha =>
    obtain ⟨hv,hi,hu⟩ := ha
    have g := level_of_valid hp hv hi hu
    rw [Variation.r,cell_eval d four onto e we me hw g f,level p n i j u v t hp hv hi hu,
      show p.cols j v t - Variation.m p = p.h j v t by unfold Params.cols Variation.m;omega]
    rfl
  next ha => rw [mass_zero ha,Rat.mul_zero,Rat.zero_mul]

end
end Dicyclic.FlagLaw

end
