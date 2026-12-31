import Std.Tactic
namespace Short2755.Primary.RootGame.Alias29.Geometry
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
def orient (left : Bool) (s x : Int) (h : Nat) : Int :=
 if left then size h*s-x+(size h-1) else x-size h*s
theorem orientStep (left : Bool) (s x b : Int) (h : Nat) :
  same (orient left s (child x b) (h+1))
   (child (orient left s x h) (if left then 1-b else b)) := by
 cases left <;> simp only [same,orient,child,size_succ,Int.mul_assoc,Bool.false_eq_true,
  if_false,if_true] <;> omega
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
theorem noTarget (r : reaches (1024+x) (n+1) y) (hx : 0 ≤ x) (h : x < size j)
  (stop : j+(n+1) ≤ 9 ∨ (0<x ∧ j+(n+1) ≤ 10)) :
  ¬cone (size (j+(n+1))) y := by
 obtain ⟨_,a,b,_,d,f⟩ := enclosure r hx (Int.le_of_lt h) (size_pos j) (splitSize j n)
 apply coneExclusion a (f h)
 rcases stop with u|⟨u,v⟩
 · have := size_mono u; change _ ≤ 512 at this; omega
 · have := size_mono v; change _ ≤ 1024 at this; exact (by have := d u; omega)
theorem noReturn (r : reaches (1024+x) (n+1) y) (hx : 0 ≤ x) (h : x ≤ size j)
  (stop : j+(n+1) ≤ 8 ∨ (0<x ∧ j+(n+1) ≤ 9)) :
  ¬alt (size (j+(n+1))) (2*size (j+(n+1))) y := by
 obtain ⟨_,a,b,c,d,_⟩ := enclosure r hx h (size_pos j) (splitSize j n)
 rcases stop with u|⟨u,v⟩
 · have := size_mono u; change _ ≤ 256 at this
   exact altExclusion a (by omega) (by omega)
 · have m := size_mono v; change _ ≤ 512 at m; have := d u
   exact altExclusion a (by omega) (by omega)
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
variable {b c : Int}
theorem complement (h : bit b) : bit (1-b) := by unfold bit at *; omega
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
variable {a m dest : Int}
theorem childInjective {z : Int} (e : child y z = child x z) : same y x := by
 apply same_of_double
 unfold same
 unfold child at e
 have f (a : Int) : (2*a)%2049 = ((2*a+z)%2049-z%2049)%2049 := by
  rw [←Int.sub_emod,Int.add_sub_cancel]
 rw [f x,f y,e]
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
#print axioms tapeReach
#print axioms orientReach
end Short2755.Primary.RootGame.Alias29.Geometry
