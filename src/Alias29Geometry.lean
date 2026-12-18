import Std.Tactic

namespace Short2755.Primary.RootGame.Alias29.Geometry

/-- Signed lifts keep wraparound out of the inequality proofs. -/
def same (x y : Int) : Prop := x % 2049 = y % 2049
def size (h : Nat) : Int := 2^h
def child (x b : Int) : Int := (2*x + b) % 2049
def bit (b : Int) : Prop := 0 ≤ b ∧ b ≤ 1
def reaches (x : Int) (n : Nat) (y : Int) : Prop :=
  ∃ w : Int, 0 ≤ w ∧ w < size n ∧ same (size n*x+w) y
def cone (L y : Int) : Prop := ∃ z, L ≤ z ∧ z < 2*L ∧ same z y
def alt (a b y : Int) : Prop := ∃ z, a ≤ z ∧ z ≤ b ∧ same (1024+z) y

theorem size_add (h n : Nat) : size (h+n) = size h * size n := Int.pow_add _ _ _
theorem size_succ (h : Nat) : size (h+1) = 2 * size h := by
  rw [size_add]; change size h * 2 = _; exact Int.mul_comm _ _
theorem size_pos (h : Nat) : 1 ≤ size h := by
  induction h with
  | zero => exact Int.le_refl _
  | succ h ih => rw [size_succ]; omega
theorem size_mono {i j : Nat} (h : i ≤ j) : size i ≤ size j := by
  induction h with
  | refl => exact Int.le_refl _
  | @step j _ ih => rw [size_succ]; have := size_pos j; omega

theorem different {x y : Int} (h : x < y) (w : y-x < 2049) : ¬same x y := by
  unfold same; omega
theorem same_of_double {x y : Int} (e : same (2*x) (2*y)) : same x y := by
  unfold same at *
  have p (z : Int) : (1025*(2*z)) % 2049 = z % 2049 := by
    rw [show 1025*(2*z) = z + z*2049 by omega, Int.add_mul_emod_self_right]
  rw [← p x,← p y, Int.mul_emod, e, ← Int.mul_emod]

theorem oneStep {x y : Int} {h : Nat} :
    reaches x (h+1) y ↔ ∃ z b, reaches x h z ∧ bit b ∧ same (child z b) y := by
  unfold reaches bit child same
  rw [size_succ, Int.mul_assoc]
  constructor
  · rintro ⟨w,hw,lt,e⟩
    exact ⟨size h*x+w/2, w%2, ⟨w/2,by omega,by omega,rfl⟩,by omega,by omega⟩
  · rintro ⟨z,b,⟨w,hw,lt,e⟩,hb,f⟩
    exact ⟨2*w+b,by omega,by omega,by omega⟩

/-- Reflect at the missing sibling if the continuing target is the left child. -/
def orient (left : Bool) (s x : Int) (h : Nat) : Int :=
  if left then size h*s-x+(size h-1) else x-size h*s
theorem orientStep (left : Bool) (s x b : Int) (h : Nat) :
    same (orient left s (child x b) (h+1))
      (child (orient left s x h) (if left then 1-b else b)) := by
  cases left <;> simp only [same,orient,child,size_succ,Int.mul_assoc,Bool.false_eq_true,
    if_false,if_true] <;> omega

/-- Lift of the descendants of an alternate after one or more steps. -/
theorem lift {x y : Int} {n : Nat} (r : reaches (1024+x) (n+1) y) :
    ∃ z, 2*size n*x-size n ≤ z ∧ z < 2*size n*x+size n ∧ same z y := by
  rcases r with ⟨w,hw,lt,e⟩
  rw [size_succ] at lt e
  rw [Int.mul_add] at e
  refine ⟨2*size n*x-size n+w,by omega,by omega,?_⟩
  unfold same at *
  omega

variable {n j : Nat} {x y L J : Int}

private theorem cancel {a b c : Int} (e : same a c) (f : same b c) : same a b :=
  Eq.trans e (Eq.symm f)

theorem altExclusion {z a b : Int} (e : same z y) (lo : z < 1024+a)
    (hi : 1024+b-z < 2049) : ¬ alt a b y := by
  rintro ⟨t,ta,tb,f⟩
  exact different (by omega) (by omega) (cancel e f)
theorem coneExclusion {z : Int} (e : same z y) (lo : z < L)
    (hi : 2*L-z ≤ 2049) : ¬ cone L y := by
  rintro ⟨t,ta,tb,f⟩
  exact different (by omega) (by omega) (cancel e f)

theorem splitSize (j n : Nat) : size (j+(n+1)) = 2*size n * size j := by
  rw [size_add,size_succ,Int.mul_comm]

/-- A single lift valid at all later generations, with no reduction in the bounds. -/
theorem enclosure (r : reaches (1024+x) (n+1) y) (hx : 0 ≤ x) (h : x ≤ J)
    (p : 1 ≤ J) (e : L = 2*size n*J) :
    ∃ z, same z y ∧ -L ≤ 2*z ∧ 2*z < 3*L ∧
      (0 < x → 0 ≤ z) ∧ (x < J → z < L) := by
  obtain ⟨z,a,b,c⟩ := lift r
  have t := size_pos n
  have lt : 0 ≤ 2*size n := by omega
  have m := Int.mul_le_mul_of_nonneg_left p lt
  have u := Int.mul_le_mul_of_nonneg_left hx lt
  have v := Int.mul_le_mul_of_nonneg_left h lt
  refine ⟨z,c,by omega,by omega,?_,?_⟩
  · intro pos
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ x by omega) lt
    omega
  · intro hlt
    have v' := Int.mul_le_mul_of_nonneg_left (show x+1 ≤ J by omega) lt
    rw [Int.mul_add] at v'
    omega

theorem wholeUnique (r : reaches (1024+x) (n+1) y) (hx : 0 ≤ x) (h : x ≤ size j)
    (stop : j+(n+1) ≤ 9) : ¬alt 0 (size (j+(n+1))) y := by
  have v := size_mono stop
  change _ ≤ 512 at v
  obtain ⟨_,a,b,c,_⟩ := enclosure r hx h (size_pos j) (splitSize j n)
  exact altExclusion a (by omega) (by omega)

/-- In the outer half an additional generation of uniqueness is available. -/
theorem outerUnique (r : reaches (1024+x) (n+1) y) (hx : 0 ≤ x) (h : 2*x ≤ size j)
    (stop : j+(n+1) ≤ 10) : ¬alt 0 (size (j+(n+1))/2) y := by
  have v := size_mono stop
  change _ ≤ 1024 at v
  have s := splitSize j n
  have t := size_pos n
  have p := size_pos j
  have m := Int.mul_le_mul_of_nonneg_left p (show 0 ≤ 2*size n by omega)
  obtain ⟨z,a,b,c⟩ := lift r
  have u := Int.mul_le_mul_of_nonneg_left hx (show 0 ≤ 2*size n by omega)
  have w := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ 2*size n by omega)
  rw [Int.mul_left_comm] at w
  by_cases f : x=0
  · subst x; exact altExclusion c (by omega) (by omega)
  · have l := Int.mul_le_mul_of_nonneg_left (show 2 ≤ size j by omega)
      (show 0 ≤ 2*size n by omega)
    exact altExclusion c (by omega) (by omega)

theorem noTarget (r : reaches (1024+x) (n+1) y) (hx : 0 ≤ x) (h : x < size j)
    (stop : j+(n+1) ≤ 9 ∨ (0<x ∧ j+(n+1) ≤ 10)) :
    ¬cone (size (j+(n+1))) y := by
  obtain ⟨_,a,b,_,d,f⟩ := enclosure r hx (Int.le_of_lt h) (size_pos j) (splitSize j n)
  apply coneExclusion a (f h)
  rcases stop with u|⟨u,v⟩
  · have := size_mono u; change _ ≤ 512 at this; omega
  · have := size_mono v; change _ ≤ 1024 at this; exact (by have := d u; omega)

/-- First possible independent return to a later alternate is at age nine.
At age nine only the far endpoint can return. -/
theorem noReturn (r : reaches (1024+x) (n+1) y) (hx : 0 ≤ x) (h : x ≤ size j)
    (stop : j+(n+1) ≤ 8 ∨ (0<x ∧ j+(n+1) ≤ 9)) :
    ¬alt (size (j+(n+1))) (2*size (j+(n+1))) y := by
  obtain ⟨_,a,b,c,d,_⟩ := enclosure r hx h (size_pos j) (splitSize j n)
  rcases stop with u|⟨u,v⟩
  · have := size_mono u; change _ ≤ 256 at this
    exact altExclusion a (by omega) (by omega)
  · have m := size_mono v; change _ ≤ 512 at m; have := d u
    exact altExclusion a (by omega) (by omega)

/-- No hidden reversal of the order of assignments. An earlier alternate
in the continuing cone cannot feed a retained marker at generation ≤8. -/
theorem noReverse (r : reaches (1024+x) (n+1) y)
    (hx : size j ≤ x) (h : x ≤ 2*size j) (stop : j+(n+1) ≤ 8) :
    ¬alt 0 (size (j+(n+1))) y := by
  have v := size_mono stop
  change _ ≤ 256 at v
  obtain ⟨z,a,b,c⟩ := lift r
  have s := splitSize j n
  have p := size_pos j
  have t := size_pos n
  have lt : 0 ≤ 2*size n := by omega
  have m := Int.mul_le_mul_of_nonneg_left p lt
  have u := Int.mul_le_mul_of_nonneg_left hx lt
  have w := Int.mul_le_mul_of_nonneg_left h lt
  rw [Int.mul_left_comm] at w
  exact altExclusion c (by omega) (by omega)

theorem sameTime (p : 1 ≤ J) (h : J ≤ 256)
    (r : alt 0 J y) (s : alt J (2*J) y) : same (1024+J) y := by
  obtain ⟨z,a,b,c⟩ := r
  obtain ⟨w,d,e,f⟩ := s
  by_cases t : z=J
  · subst z; exact c
  · exact False.elim (different (by omega) (by omega) (cancel c f))

theorem centeredBefore (r : reaches x n y)
    (hx : size j ≤ x) (h : x < 2*size j) :
    cone (size (j+n)) y := by
  obtain ⟨w,a,b,c⟩ := r
  have lt : 0 ≤ size n := by have := size_pos n; omega
  have u := Int.mul_le_mul_of_nonneg_left hx lt
  have v := Int.mul_le_mul_of_nonneg_left (show x+1 ≤ 2*size j by omega) lt
  rw [Int.mul_add,Int.mul_left_comm] at v
  rw [size_add,Int.mul_comm]
  exact ⟨_,by omega,by omega,c⟩

theorem centerNotMarker (r : cone L y) (stop : L ≤ 512) : ¬alt 0 L y := by
  obtain ⟨z,a,b,c⟩ := r
  exact altExclusion c (by omega) (by omega)

/-- For the boundary endpoint only, the leading suffix bit determines entry
into the target cone. The remaining suffix is shared on the inward branch. -/
theorem seam {w : Int} (hw : 0 ≤ w) (lt : w < size (n+1))
    (stop : j+(n+1) ≤ 10)
    (e : same (size (n+1)*(1024+size j)+w) y) :
    cone (size (j+(n+1))) y ↔ size n ≤ w := by
  have u := size_mono stop
  change _ ≤ 1024 at u
  have p := size_pos j
  have t := size_pos n
  have m := Int.mul_le_mul_of_nonneg_left p (show 0 ≤ 2*size n by omega)
  have s := splitSize j n
  rw [size_succ] at lt e
  rw [Int.mul_add] at e
  have eq : same (size (j+(n+1))-size n+w) y := by unfold same at *; omega
  constructor
  · intro c
    by_cases h : size n ≤ w
    · exact h
    · exact False.elim (coneExclusion (L:=size (j+(n+1))) eq (by omega) (by omega) c)
  · intro h; exact ⟨_,by omega,by omega,eq⟩

theorem sharedChild (b : Int) (hb : bit b) :
    child (1024+J) b = child J (1-b) ↔ b=1 := by
  unfold bit at hb
  unfold child
  omega

theorem outwardNever {z : Int} (hz : z = 2*size j-1) (r : reaches z n y)
    (stop : j+(n+1) ≤ 10) : ¬cone (size (j+(n+1))) y := by
  subst z
  obtain ⟨w,a,b,c⟩ := r
  rw [Int.mul_sub,Int.mul_one,← Int.mul_assoc,Int.mul_comm (size n) 2] at c
  have u := size_mono stop; change _ ≤ 1024 at u
  have p := size_pos j
  have m := Int.mul_le_mul_of_nonneg_left p (show 0 ≤ 2*size n by have := size_pos n; omega)
  have s := splitSize j n
  exact coneExclusion c (by omega) (by omega)

/-- A release at the sibling or one further out cannot help at a later
alternate of the target family in the first eight steps. -/
theorem directExclusion (r : reaches x n y) (hx : -1 ≤ x) (h : x ≤ 0)
    (stop : n ≤ 8) : ¬alt (size n) (2*size n) y := by
  obtain ⟨w,a,b,c⟩ := r
  have u := size_mono stop; change _ ≤ 256 at u
  have t : 0 ≤ size n := by have := size_pos n; omega
  have l := Int.mul_le_mul_of_nonneg_left hx t
  have v := Int.mul_le_mul_of_nonneg_left h t
  rw [Int.mul_neg,Int.mul_one] at l
  exact altExclusion c (by omega) (by omega)

variable {b c : Int}

theorem extend (r : reaches x n y) (hb : bit b) :
    reaches x (n+1) (child y b) :=
  oneStep.mpr ⟨y,b,r,hb,rfl⟩

theorem complement (h : bit b) : bit (1-b) := by unfold bit at *; omega

/-- Entry from an existing marker into a terminal atom entails that the
marker had already followed the inward seam at all intervening steps. -/
theorem coneParent (r : reaches (1024+x) (n+1) y) (hx : 0 ≤ x) (h : x ≤ size j)
    (stop : j+(n+1)+1 ≤ 9) (hb : bit b)
    (hit : cone (size (j+(n+1)+1)) (child y b)) :
    x=size j ∧ cone (size (j+(n+1))) y := by
  have eq : x=size j := by
    by_cases q : x < size j
    · exact False.elim (noTarget (extend r hb) hx q (Or.inl stop) hit)
    · omega
  subst x
  obtain ⟨w,a,l,d⟩ := r
  refine ⟨rfl,(seam a l (by omega) d).mpr ?_⟩
  have e : same (size (n+1+1)*(1024+size j)+(2*w+b)) (child y b) := by
    rw [size_succ (n+1),Int.mul_assoc]
    unfold same child at *
    omega
  unfold bit at hb
  have lt : 2*w+b < size (n+1+1) := by rw [size_succ (n+1)]; omega
  have v := (seam (by omega) lt (by omega) e).mp hit
  rw [size_succ] at v
  omega

/-- If either a visit or a send in either guard row is in the continuing
cone, the entire actual two-bit guard is available on the copied branch. -/
theorem guardBefore (r : reaches (1024+x) (n+1) y) (hx : 0 ≤ x) (h : x ≤ size j)
    (stop : j+(n+1) ≤ 7) (hb : bit b) (hc : bit c)
    (hit : cone (size (j+(n+1)+1)) (child y b) ∨
      cone (size (j+(n+1)+2)) (child (child y b) c)) :
    x=size j ∧ cone (size (j+(n+1))) y := by
  apply coneParent r hx h (by omega) hb
  rcases hit with a|a
  · exact a
  · exact (coneParent (extend r hb) hx h (by omega) hc a).2

theorem nearBit {z : Int} (hb : bit b) (h : x ≤ J) (hx : 0 ≤ x)
    (p : 1 ≤ J) (v : J ≤ 256) (hit : cone (2*J) z)
    (e : same (2*(1024+x)+b) z) : x=J ∧ b=1 := by
  have k : same (2*x-1+b) z := by unfold same at *; omega
  unfold bit at hb
  by_cases a : 2*x-1+b<2*J
  · exact False.elim (coneExclusion k a (by omega) hit)
  · omega

/-- Marker at the tested guard row. For a sent atom instantiate b by the
complement of the actual bit. Both interpretations preserve its type. -/
theorem guardAt (hx : 0 ≤ x) (h : x ≤ size j) (stop : j ≤ 8)
    (hb : bit b) (hit : cone (size (j+1)) (child (1024+x) b)) :
    x = size j ∧ child (1024+x) b = child (size j) (1-b) := by
  have v := size_mono stop; change _ ≤ 256 at v
  rw [size_succ] at hit
  obtain ⟨u,q⟩ := nearBit hb h hx (size_pos j) v hit (by unfold same child;omega)
  subst x
  exact ⟨rfl,(sharedChild b hb).mpr q⟩

theorem guardAtLeaf (hx : 0 ≤ x) (h : x ≤ size j) (stop : j ≤ 7)
    (hb : bit b) (hc : bit c)
    (hit : cone (size (j+2)) (child (child (1024+x) b) c)) :
    x=size j ∧ child (child (1024+x) b) c = child (child (size j) (1-b)) c := by
  have w : reaches (1024+x) 0 (1024+x) := by
    refine ⟨0, by decide, by decide, ?_⟩
    simp [size,same]
  have d := (coneParent (extend w hb) hx h (by omega) hc hit).2
  obtain ⟨u,q⟩ := guardAt hx h (by omega) hb d
  exact ⟨u,congrArg (fun a => child a c) q⟩

/-- When the marker itself is at depth 45 neither it nor its sent partner
can supply the first row. Apply guardAt for the final child of that marker. -/
theorem guardAfter (hx : 0 ≤ x) (h : x ≤ size j) (stop : j ≤ 8)
    (hb : bit b) (hc : bit c) (e : same (child y b) (1024+x)) :
    ¬cone (size j) (child y c) := by
  have v := size_mono stop; change _ ≤ 256 at v
  have p := size_pos j
  unfold bit at hb hc
  have k : same (1024+x-b+c) (child y c) := by unfold same child at *;omega
  rintro ⟨z,a,d,f⟩
  exact different (by omega) (by omega) (cancel f k)

/-- Any reachable point carries a single quotient label among at most
2^(n-11) choices. The injection below also applies to intervals of sources. -/
theorem pointBounds {w : Int} (lo : 0 ≤ w) (hi : w < size n) :
    0 ≤ w/2048 ∧ w/2048 < size (n-11) := by
  by_cases h : n ≤ 11
  · have m := size_mono h
    change _ ≤ 2048 at m
    have := size_pos (n-11)
    omega
  · have e : size n = 2048*size (n-11) := by
      change size n = size 11 * size (n-11)
      rw [← size_add 11 (n-11),show 11+(n-11)=n by omega]
    omega

theorem pointInj {w v a : Int} (s : same (a+w) y) (t : same (a+v) y)
    (q : w/2048 = v/2048) : w=v := by
  have := cancel s t
  unfold same at this
  omega

theorem withinPoint {u v : Int} (a : 0 ≤ u) (d : u < size n)
    (f : 0 ≤ v) (g : v < size n) (h : size n*x+u = size n*y+v) :
    x=y ∧ u=v := by
  have p := size_pos n
  have pos : 0 ≤ size n := by omega
  by_cases m : x < y
  · have l := Int.mul_le_mul_of_nonneg_left (show x+1 ≤ y by omega) pos
    rw [Int.mul_add,Int.mul_one] at l
    omega
  by_cases k : y < x
  · have l := Int.mul_le_mul_of_nonneg_left (show y+1 ≤ x by omega) pos
    rw [Int.mul_add,Int.mul_one] at l
    omega
  have eq : x=y := by omega
  subst y; omega

/-- A small displacement stays signed until wrapping. The formula includes
the two independent binary suffixes from the previous stop. -/
def gap (d : Int) (h : Nat) (z : Int) : Prop :=
  ∃ u v : Int, 0 ≤ u ∧ u < size h ∧ 0 ≤ v ∧ v < size h ∧ same (size h*d+u-v) z

theorem gapBound {d m z : Int} (e : gap d n z) (a : -m ≤ d) (b : d ≤ m) :
    ∃ y, same y z ∧ -(m+1)*size n < y ∧ y < (m+1)*size n ∧
      (0 < d → 0 < y) ∧ (d < 0 → y < 0) := by
  obtain ⟨u,v,i,l,r,s,t⟩ := e
  have pos : 0 ≤ size n := by have := size_pos n; omega
  have lo := Int.mul_le_mul_of_nonneg_left a pos
  have hi := Int.mul_le_mul_of_nonneg_left b pos
  rw [Int.mul_neg] at lo
  refine ⟨_,t,?_,?_,?_,?_⟩
  · rw [Int.neg_mul,Int.add_mul,Int.one_mul,Int.mul_comm m];omega
  · rw [Int.add_mul,Int.one_mul,Int.mul_comm m];omega
  · intro h
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) pos
    omega
  · intro h
    have q := Int.mul_le_mul_of_nonneg_left (show d ≤ -1 by omega) pos
    rw [Int.mul_neg,Int.mul_one] at q
    omega

theorem freshRank {d z : Int} (e : gap d n z) (a : -5 ≤ d) (b : d ≤ 5)
    (h : n ≤ 3) : ¬same 1024 z := by
  obtain ⟨u,k,f,g,_⟩ := gapBound e a b
  have t := size_mono h;change _ ≤ 8 at t
  intro q; exact different (by omega) (by omega) (cancel k q)

theorem noInsideWord {d z : Int} (e : gap d n z) (a : -2 ≤ d) (b : d ≤ 2)
    (h : n ≤ 3) (ne : d ≠ 0) : ¬same 0 z ∧ ¬alt (-1) 2 z := by
  obtain ⟨u,k,f,g,p,q⟩ := gapBound e a b
  have t := size_mono h;change _ ≤ 8 at t
  refine ⟨?_,altExclusion k (by omega) (by omega)⟩
  intro r
  by_cases c : d < 0
  · exact different (q c) (by omega) (cancel k r)
  · exact different (p (by omega)) (by omega) (cancel r k)

/-- Pointwise age cut for the two inner aliases and the oriented outer
parent. At the extremal age-nine displacement the target parity excludes
the only apparent outer hit. -/
theorem ordinaryAge {d u v : Int} (a : 0 ≤ u) (b : u < size n)
    (c : 0 ≤ v) (e : v < size n)
    (young : (-1 ≤ d ∧ d ≤ 1 ∧ n ≤ 9) ∨ (-2 ≤ d ∧ d ≤ 2 ∧ n ≤ 8) ∨
       (-4 ≤ d ∧ d ≤ 4 ∧ n ≤ 7)) :
    let z := size n*d+u-v
    ¬same z 1024 ∧ ¬same z (-1024) ∧ ¬same z (if v%2=0 then -1023 else 1023) := by
  have pos : 0 ≤ size n := by have := size_pos n; omega
  have bnd : size n ≤ 512 ∧ -512 ≤ size n*d ∧ size n*d ≤ 512 := by
    rcases young with ⟨l,h,t⟩|⟨l,h,t⟩|⟨l,h,t⟩
    all_goals
      have lo := Int.mul_le_mul_of_nonneg_left l pos
      have hi := Int.mul_le_mul_of_nonneg_left h pos
      have m := size_mono t
      rw [Int.mul_neg] at lo
    · change _ ≤ 512 at m; omega
    · change _ ≤ 256 at m; omega
    · change _ ≤ 128 at m; omega
  dsimp only
  constructor
  · exact different (by omega) (by omega)
  constructor
  · intro r; exact different (by omega) (by omega) (Eq.symm r : same (-1024) (size n*d+u-v))
  split
  · intro r; exact different (by omega) (by omega) (Eq.symm r : same (-1023) (size n*d+u-v))
  · exact different (by omega) (by omega)

/-- Agreement before the next selection is possible only at the shared
boundary. Reverse-time overlaps are ruled out by the generation cap. -/
def compatible (x : Int) (i : Nat) (y : Int) (h : Nat) : Prop :=
  (i ≤ h ∧ reaches x (h-i) y) ∨ (h ≤ i ∧ reaches y (i-h) x)

theorem zeroReach {x y : Int} (r : reaches x 0 y) : same x y := by
  obtain ⟨w,l,h,e⟩ := r
  change w < 1 at h
  change same (1*x+w) y at e
  unfold same at *;omega

theorem laterMarker {h : Nat} (hj : j ≤ 8) (hx : 0 ≤ x) (hxx : x ≤ size j)
    (hy : size h ≤ y) (hyy : y ≤ 2*size h)
    (c : compatible (1024+x) j (1024+y) h) :
    (j=h ∧ x=size j ∧ y=size h) ∨ (9 ≤ h ∧ (h=9 → x=0)) := by
  by_cases t : j=h
  · subst h
    have u := size_mono hj;change _ ≤ 256 at u
    have r : same (1024+x) (1024+y) := by
      rcases c with ⟨_,q⟩|⟨_,q⟩ <;> rw [Nat.sub_self] at q
      · exact zeroReach q
      · exact Eq.symm (zeroReach q)
    unfold same at r
    left;omega
  right
  rcases c with ⟨le,r⟩|⟨le,r⟩
  · let l := h-j-1
    have a : h-j=l+1 := by unfold l;omega
    have e : j+(l+1)=h := by omega
    rw [a] at r
    have w : alt (size (j+(l+1))) (2*size (j+(l+1))) (1024+y) :=
      ⟨y, by rw [e];exact hy, by rw [e];exact hyy,rfl⟩
    by_cases m : h≤8
    · exact False.elim (noReturn r hx hxx (Or.inl (by omega)) w)
    refine ⟨by omega,?_⟩
    intro m'
    by_cases z : x=0
    · exact z
    · exact False.elim (noReturn r hx hxx (Or.inr ⟨by omega,by omega⟩) w)
  · let l := j-h-1
    have a : j-h=l+1 := by unfold l;omega
    have e : h+(l+1)=j := by omega
    rw [a] at r
    exact False.elim (noReverse r hy hyy (by omega) ⟨x,hx,by rw [e];exact hxx,rfl⟩)

/-- A selected positive-width outer or inner marker strictly before the
seam can overlap another slot only at absolute offset at least ten. -/
theorem quotaOffset {h i : Nat} (hi : 1 ≤ i) (hj : j ≤ 8)
    (hx : 0 ≤ x) (hxx : x < size j)
    (hy : size h ≤ y) (hyy : y ≤ 2*size h)
    (c : compatible (1024+x) j (1024+y) h) : 10 ≤ i+h := by
  have := laterMarker hj hx (Int.le_of_lt hxx) hy hyy c
  omega

/-- Point preimages from an interval of m consecutive starting sites at a.
Each occurrence keeps both its starting site and its full suffix word. -/
def preimages (a m : Int) (n : Nat) (dest : Int) :=
  {p : Int × Int // 0 ≤ p.1 ∧ p.1 < m ∧ 0 ≤ p.2 ∧ p.2 < size n ∧
    same (size n*a+(size n*p.1+p.2)) dest}

variable {a m dest : Int}

def offset (p : preimages a m n dest) : Int := size n*p.val.1+p.val.2

theorem intervalBounds (p : preimages a m n dest) :
    0 ≤ offset p ∧ offset p < size n*m := by
  obtain ⟨l,h,r,s,_⟩ := p.property
  have pos : 0 ≤ size n := by have := size_pos n; omega
  have u := Int.mul_le_mul_of_nonneg_left l pos
  have w := Int.mul_le_mul_of_nonneg_left (show p.val.1+1 ≤ m by omega) pos
  rw [Int.mul_add,Int.mul_one] at w
  unfold offset
  omega

theorem quotientInj (p q : preimages a m n dest)
    (e : offset p/2048=offset q/2048) : p=q := by
  obtain ⟨_,_,u,v,e1⟩ := p.property
  obtain ⟨_,_,r,s,e2⟩ := q.property
  have h := pointInj e1 e2 e
  have z := withinPoint u v r s h
  exact Subtype.ext (Prod.ext z.1 z.2)

def encode {k : Int} (bound : size n*m ≤ 2048*k)
    (p : preimages a m n dest) : Fin k.toNat :=
  ⟨(offset p/2048).toNat,by have := intervalBounds p; omega⟩

theorem encodeInj {k : Int} (bound : size n*m ≤ 2048*k)
    (p q : preimages a m n dest) (e : encode bound p = encode bound q) : p=q := by
  have i := congrArg Fin.val e
  change (offset p / 2048).toNat = (offset q / 2048).toNat at i
  have h := intervalBounds p
  have l := intervalBounds q
  exact quotientInj p q (by omega)

/-- Uniform point density in a form usable without importing a measure library. -/
theorem pointCode (a dest : Int) (n : Nat) :
    ∃ f : preimages a 1 n dest → Fin (size (n-11)).toNat,
       ∀ p q, f p=f q → p=q := by
  have w : size n*1 ≤ 2048*size (n-11) := by
    have v := size_mono (show n ≤ 11+(n-11) by omega)
    rw [size_add] at v
    change size n ≤ 2048*size (n-11) at v
    omega
  exact ⟨encode w,encodeInj w⟩

/-- At ages up to eleven one adjacent endpoint run and the interior run
each fit into one length-2048 interval. The endpoint run has an extra bit. -/
theorem groupEarly {p q : Int} (hj : 2 ≤ j) (stop : j+n ≤ 11)
    (ep : 4*(p-1) ≤ size j) (inside : 2*q ≤ size j) :
    size (n+1)*p ≤ 2048 ∧ size n*q ≤ 2048 := by
  have pos : 0 ≤ size n := by have := size_pos n; omega
  have v := size_mono stop
  change size (j+n) ≤ 2048 at v
  rw [size_add,Int.mul_comm] at v
  have u := size_mono hj;change 4 ≤ size j at u
  have l := Int.mul_le_mul_of_nonneg_left (show 2*p ≤ size j by omega) pos
  rw [Int.mul_left_comm] at l
  have w := Int.mul_le_mul_of_nonneg_left (show q ≤ size j by omega) pos
  rw [size_succ,Int.mul_assoc]
  omega

/-- At age twelve and later use separate endpoints. Each costs at most
2^(age-12) hits, as does the entire run of interiors. -/
theorem groupLate {q : Int} (hj : 2 ≤ j) (stop : 12 ≤ j+n)
    (inside : 2*q ≤ size j) :
    size (n+1)*1 ≤ 2048*size (j+n-12) ∧ size n*q ≤ 2048*size (j+n-12) := by
  have v : size n*size j=4096*size (j+n-12) := by
    change _=size 12*size (j+n-12)
    rw [Int.mul_comm,←size_add,←size_add,show 12+(j+n-12)=j+n by omega]
  have u := size_mono hj;change 4 ≤ size j at u
  have pos : 0 ≤ size n := by have := size_pos n; omega
  have l := Int.mul_le_mul_of_nonneg_left u pos
  have w := Int.mul_le_mul_of_nonneg_left inside pos
  rw [Int.mul_left_comm] at w
  rw [size_succ]
  omega

theorem childInjective {z : Int} (e : child y z = child x z) : same y x := by
  apply same_of_double
  unfold same
  unfold child at e
  have f (a : Int) : (2*a)%2049 = ((2*a+z)%2049-z%2049)%2049 := by
    rw [←Int.sub_emod,Int.add_sub_cancel]
  rw [f x,f y,e]

/-- Alternative parent for either bit. The other input of the child
comes from x+1025 for the odd child and x+1024 for the even child. -/
theorem otherParent (_h : bit b) :
    child y (1-b) = child x b ↔ same y (x+1024+b) := by
  have k : child (x+1024+b) (1-b) = child x b := by
    unfold child
    rw [show 2*(x+1024+b)+(1-b) = 2*x+b+1*2049 by omega, Int.add_mul_emod_self_right]
  rw [←k]
  constructor
  · exact childInjective
  · intro e
    unfold same at e
    unfold child
    rw [Int.add_emod, Int.mul_emod, e, ←Int.mul_emod, ←Int.add_emod]

/-- An off-center helper hitting either member of the target child pair
must stand at one of the two ordinary alias sites. -/
theorem aliasOnly (hb : bit b) (hc : bit c) (ne : ¬same y x)
    (e : child y c = child x b) : same y (x+1024) ∨ same y (x+1025) := by
  by_cases t : b=c
  · subst c
    exact False.elim (ne (childInjective e))
  · have k : c=1-b := by unfold bit at *;omega
    rw [k] at e
    have := (otherParent hb).mp e
    unfold bit at hb
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
    · exact Or.inl (by simpa using this)
    · rw [Int.add_assoc] at this;exact Or.inr this

theorem startOrient (left : Bool) (s : Int) :
    orient left s s 0 = 0 ∧ orient left s (if left then s-1 else s+1) 0 = 1 := by
  cases left <;> simp [orient,size] <;> omega

theorem orientReach (left : Bool) (s : Int) (i : Nat) (r : reaches x n y) :
    reaches (orient left s x i) n (orient left s y (i+n)) := by
  induction n generalizing y with
  | zero =>
    have e := zeroReach r
    refine ⟨0, by decide, by decide, ?_⟩
    change same (1*orient left s x i+0) (orient left s y i)
    cases left <;> simp [orient,same] at * <;> omega
  | succ n ih =>
    obtain ⟨z,b,r,hb,e⟩ := oneStep.mp r
    refine oneStep.mpr ⟨_,if left then 1-b else b,ih r,?_,?_⟩
    · cases left <;> simp <;> first | exact hb | exact complement hb
    · have d := orientStep left s z b (i+n)
      rw [← Nat.add_assoc]
      cases left <;> simp only [same,orient,Bool.false_eq_true,if_false,if_true] at * <;> omega

/-- Interface matching the physical Fin 2049 step. No hypothesis on
earlier alignment or distinctness of different trajectories is used. -/
theorem tapeReach (p : Nat → Fin 2049) (d : Nat → Bool)
    (follows : ∀ i, p (i+1) =
      ⟨(2*(p i).val+(d i).toNat)%2049, Nat.mod_lt _ (by decide)⟩)
    (i n : Nat) : reaches (p i).val n (p (i+n)).val := by
  induction n with
  | zero => refine ⟨0,by decide,by decide,?_⟩; simp [same,size]
  | succ n ih =>
    rw [←Nat.add_assoc, follows (i+n)]
    apply oneStep.mpr
    refine ⟨_,(d (i+n)).toNat,ih,?_,?_⟩
    · cases d (i+n) <;> unfold bit <;> decide
    · unfold same child
      simp only [Int.natCast_emod,Int.natCast_add,Int.natCast_mul]
      omega

theorem tapeGap (r : reaches x n a) (s : reaches y n b) :
    gap (x-y) n (a-b) := by
  obtain ⟨u,p,q,f⟩ := r
  obtain ⟨v,h,g,e⟩ := s
  refine ⟨u,v,p,q,h,g,?_⟩
  rw [Int.mul_sub]
  unfold same at *
  omega

#print axioms laterMarker
#print axioms guardBefore
#print axioms ordinaryAge
#print axioms pointCode
#print axioms tapeReach
#print axioms orientReach
end Short2755.Primary.RootGame.Alias29.Geometry
