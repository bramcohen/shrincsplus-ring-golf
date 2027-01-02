import Uniform2754ChainRepairOuter
import Uniform2754ChainRepairOuterCore
import Uniform2754ChainRepairOuterPool
import Uniform2754ChainRepairGapSource
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Brackets

def denom : ℕ := 2^52
def top (fine : Bool) (r j : ℕ) : ℕ :=
  if r ≤ 2 then [0,4503599627370496,7800463371553963,11915404618625492,17442366354791860,25074981509728014,35746213855876475,50752990253420164,71916718841526523,101805261688510008,144044802143415293,203759889229148752].getD j 0
  else if r ≤ 4 then [0,4503599627370496,10265987132289953,19381317875801768,34326396828658036,59167203744046651,100708281835594709,170377627038122779,287385538232152406,484033532750590305,814641442571313088,1370560327598734987].getD j 0
  else if fine then [0,4503599627370496,11777168058184193,24718411594272595,48154804739483075,90886892887596967,169037380997571525,312167747277689155,574489945724002821,1055426664662318378,1937318180330850482,3554576675979297351].getD j 0
  else (2^j-1)*denom

def value (fine : Bool) (r j : ℕ) :=
  if r ≤ 8 then (top fine r j : ℚ)/denom else flat r j

theorem allowed : ∀ fine : Bool,∀ r : Fin 9, ∀ j : Fin 12,2 ≤ r.val →
    ((2:ℚ)^j.val-1)^(r.val-1)  ≤  value fine r.val j.val ^ r.val := by decide +kernel

def scale (fine : Bool) : Scale where
  V := value fine
  nn := by
    intro r j
    rw [value]
    split
    · positivity
    exact sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  gain := by
    intro r j lo _ h
    by_cases e : r ≤ 8
    · exact allowed fine ⟨r,by omega⟩ ⟨j,by omega⟩ lo
    rw [value,if_neg e]
    exact flatOk j r lo

theorem none (fine : Bool) (r : ℕ) : (scale fine).V r 0=0 := by
  change value fine r 0=0
  simp only [value,top,flat]
  split_ifs <;> simp
end Brackets
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Grouped
variable {q j : ℕ}
theorem smaller (n q h : ℕ) (y : n ≤ q) : n.descFactorial h  ≤  q.descFactorial h := by
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ y)

theorem widen (t B m : ℕ) {p : ℚ} (hp : 0 ≤ p)
    (C : ℕ → ℚ) (hc : ∀ i,0 ≤ C i)
    (v : ℕ → ℚ) (hv : ∀ i ≤ q,i≠1 → 0 ≤ v i) (e : n ≤ q) :
    linear C t B m p n v  ≤  linear C t B m p q v := by
  have weight (h) : 0 ≤ C h * (price p B m * base t B ^ h) := by
    have := hc h; unfold price base;positivity
  have v0 := hv 0 (Nat.zero_le _) (by decide)
  unfold linear
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.add_le_add_right e 1)) ?_)
  · refine sum_le_sum fun h he => mul_le_mul_of_nonneg_left ?_ (weight _)
    have z := mem_range.mp he
    refine add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (smaller n q h e)) v0) ?_
    refine sum_le_sum fun i hi => ?_
    obtain ⟨a,b⟩ := mem_Icc.mp hi
    apply div_le_div_of_nonneg_right _ (by unfold discount; positivity)
    apply mul_le_mul_of_nonneg_right _ (hv _ (by omega) (by omega))
    exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ (smaller _ _ _ (Nat.sub_le_sub_right e _)))
  intro h he _
  have z := mem_range.mp he
  refine mul_nonneg (weight h) (add_nonneg (mul_nonneg (by positivity) v0) ?_)
  refine sum_nonneg fun i hi => ?_
  obtain ⟨a,b⟩ := mem_Icc.mp hi
  exact div_nonneg (mul_nonneg (by positivity) (hv i (by omega) (by omega)))
    (by unfold discount; positivity)

def coefficient (C : ℕ → ℚ) (t B m : ℕ) (p : ℚ) (n r : ℕ) : ℚ :=
  ∑ h∈range (n+1), C h * (price p B m * base t B ^ h) *
    (if r=0 then (n.descFactorial h : ℚ) else
      if 2 ≤ r ∧ r ≤ h then (count n h r:ℚ)/discount B t^(r-1) else 0)

theorem transpose (C : ℕ → ℚ) (t B m : ℕ) (p : ℚ) (n : ℕ) (v : ℕ → ℚ) :
    linear C t B m p n v = ∑ r∈range (n+1),coefficient C t B m p n r*v r := by
  unfold linear coefficient
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun h hh => ?_
  have limit := mem_range.mp hh
  simp only [mul_assoc,←mul_sum]
  refine congrArg (fun z : ℚ => C h*(price p B m*(base t B^h*z))) ?_
  rw [←add_sum_erase _ _ (mem_range.mpr (Nat.zero_lt_succ n)),if_pos rfl]
  congr 1
  symm
  have order : Icc 2 h ⊆ (range (n+1)).erase 0 := by
    intro r u
    obtain ⟨l,z⟩ := mem_Icc.mp u
    exact mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩
  rw [←sum_subset order]
  · refine sum_congr rfl fun i hi => ?_
    obtain ⟨l,z⟩ := mem_Icc.mp hi
    rw [if_neg (show i ≠ 0 by omega),if_pos (And.intro l z)]
    ring
  intro i u w
  rw [if_neg (mem_erase.mp u).1,if_neg (mt mem_Icc.mpr w),zero_mul]
end Grouped
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Grouped
variable {q j : ℕ} {I K : Type} (S : Finset I) (L : I → Instance n j)
variable [DecidableEq K] (p : I → K) (T : Finset K)
def fiber (v : K) := S.filter (fun i => p i=v)

theorem collect (sub : ∀ i∈S,p i∈T) {c : ℚ} (hc : 1 ≤ c) (Z : Scale)
    (b : ℕ) (a : K → Shape) (A : K → ℚ)
    (e : ∀ v∈T,agrees (fiber S p v) L (a v))
    {o x : ℚ} (ho : 0 ≤ o) (ha : ∀ v∈T,0 ≤ A v) (hx : 0 ≤ x)
    (nz : 0<x^b)
    (u : ∀ v∈T,budget (fiber S p v) L (a v) (A v) o) :
    inputs S L c Z b  ≤ 
    (∑ v∈T,A v * upper (a v) c o x (read Z b)) / x^b := by
  rw [inputs,←sum_fiberwise_of_maps_to sub,sum_div]
  exact sum_le_sum fun v h => (transform _ _ (e v h) hc ho (ha v h) hx Z b nz (u v h)).trans
    (le_of_eq (mul_div_assoc _ _ _).symm)

theorem dot {B m : ℕ} {p c : ℚ} (hc : 1 ≤ c) {v : ℕ → ℕ} (cert : Plan.Projected n B v)
    (lo : 29 ≤ n) (hi : n ≤ 73)
    (h : ∀ i∈S,loose (B/4) (L i).d.Q) (g : ∀ i∈S,∀ a,loose (B/4) ((L i).d.A a))
    (Z : Scale) (zero : ∀ r,Z.V r 0=0)
    (route : Route n (j+1) m p) (start : j+1  ≤  m) (stop : m ≤ B) (cut : j+12 ≤ B)
    {W : ℕ → ℚ} (offer : ∀ b ≤ n,b≠1 → inputs S L c Z b ≤ W b)
    (q : ℕ) (tier : n ≤ q) (pos : ∀ i ≤ q,i≠1 → 0 ≤ W i) :
    value S L c  ≤  ∑ r∈range (q+1),
      coefficient (Coins.Integers.census v) (j+12) B m p q r * W r := by
  refine (projected S L hc cert lo hi h g Z zero route start stop cut offer).trans ?_
  rw [←transpose]
  exact widen _ _ _ (pathNN route) _ (fun i => by
    unfold Coins.Integers.census Coins.Integers.norm;positivity) W pos tier
end Grouped
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Grouped
variable {j : ℕ} {I : Type} (S : Finset I) (L : I → Instance n j)

theorem cover (i : Fin 63) (k : Fin 3) {c : ℚ} (hc : 1 ≤ c) (p : ℕ)
    (windows : ∀ t∈S,p ≤ need n (j+12) (L t).d.w.depth (L t).d.w.width)
    (represented : ∀ x b,lengthEvent j i k n b x → ∃ t∈S,1 ≤ (L t).mult ∧ (L t).d.beginAt x b) :
    c^p * occurrenceCost (lengthEvent j i) k n ≤ Load.unitCap k * value S L c := by
  have swap {A : Type} [Fintype A] (f : I → A → ℚ) :
      avg (fun x => ∑ i∈S,f i x)=∑ i∈S,avg (f i) := by unfold avg;rw [sum_comm,sum_div]
  have h : avg (fun x => probability (fun b : Bucket n => lengthEvent j i k n b x)) ≤
      ∑ t∈S,(L t).mult*avg (fun x => probability ((L t).d.beginAt x)) := by
    simp_rw [←avgTimes, ←swap]
    apply avgMono
    intro x
    unfold probability
    simp_rw [←avgTimes, ←swap]
    apply avgMono
    intro b
    have nn (t : I) (_ : t∈S) : 0 ≤ (L t).mult * Masks.ind ((L t).d.beginAt x b) :=
      mul_nonneg (L t).nn (by unfold Masks.ind;split <;> norm_num)
    by_cases he : lengthEvent j i k n b x
    · obtain ⟨t,m,hv,hb⟩ := represented x b he
      exact le_trans (by simpa [Masks.ind,he,hb] using hv) (single_le_sum nn m)
    simpa [Masks.ind,he] using sum_nonneg nn
  rw [targetCost,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ c^p)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun t ht => ?_
  rw [mul_left_comm]
  unfold Plan.weight
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hc (windows t ht)) ?_) (L t).nn
  unfold avg
  exact div_nonneg (sum_nonneg fun _ _ => probNN _) (by positivity)

theorem pieceCover (i : Fin 63) (k : Fin 3) {c : ℚ} (hc : 1 ≤ c) (p : ℕ)
    (windows : ∀ t∈S,p ≤ need n (j+12) (L t).d.w.depth (L t).d.w.width)
    (represented : ∀ x b,∀ y∈starts i, piece j i k x y b →
        ∃ t∈S,1 ≤ (L t).mult ∧ (L t).d.beginAt x b) :
    c^p * occurrenceCost (lengthEvent j i) k n ≤ Load.unitCap k * value S L c := by
  apply cover S L i k hc p windows
  intro x b h
  obtain ⟨y,g,u⟩ := pieces j i k x b h
  exact represented x b y g u
end Grouped
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
variable {j : ℕ} {i : Fin 63} {J : Type}
structure Stem (n : ℕ) (k : Fin 3) (j : ℕ) where
  Q : Ticket → Prop
  A : Family n
  visible : Exposed k (j+1) Q
  vis : ∀ a,Exposed k (j+1) (A a)
  coherent : ∀ x y,Q x → Q y → firstFrame k x j=firstFrame k y j

structure Roster (n : ℕ) (k : Fin 3) (j : ℕ) (i : Fin 63) (J : Type) where
  H : Finset J
  node : J → Stem n k j
  w : WindowPlan j i
  early : j < 26
  depth : w.depth ≤ 11

variable (F : Roster n k j i J)
def records : Finset (J × ℤ × Demand n) :=
  F.H.biUnion fun a => (starts i).biUnion fun y =>
    (univ.filter (F.node a).Q).biUnion fun x =>
      (choices n j i k x y).image (fun xs => (a,y,xs))

abbrev Row := ↥(records F)
def label (z : Row F) := z.val.1
def start (z : Row F) := z.val.2.1
def marks (z : Row F) := z.val.2.2

theorem record (a y xs) : (a,y,xs) ∈ records F ↔ a∈F.H ∧ y∈starts i ∧
    ∃ x,(F.node a).Q x ∧ xs∈choices n j i k x y := by
  simp only [records,mem_biUnion,mem_filter,mem_univ,true_and,mem_image,Prod.mk.injEq]
  constructor
  · rintro ⟨v,hv,w,hw,x,hx,z,hz,rfl,rfl,rfl⟩
    exact ⟨hv,hw,x,hx,hz⟩
  rintro ⟨ha,hy,x,hx,h⟩
  exact ⟨a,ha,y,hy,x,hx,xs,h,rfl,rfl,rfl⟩

theorem spec (z : Row F) : label F z∈F.H ∧ start F z∈starts i ∧
    ∃ x,(F.node (label F z)).Q x ∧ marks F z∈choices n j i k x (start F z) := (record F (label F z) (start F z) (marks F z)).mp z.property

def target (z : Row F) := (spec F z).2.2.choose
def entry (z : Row F) : Instance n j :=
  let a := F.node (label F z)
  { key:=k, sample:=target F z, length:=i, start:=start F z, listed:=marks F z,
    mult:=1,nn:=zero_le_one,
    d:={Q:=a.Q,A:=a.A,visibleQ:=a.visible,vis:=a.vis,
        pattern:=(spec F z).2.2.choose_spec.2,early:=F.early,w:=F.w,depth:=F.depth}}

theorem covered {c : ℚ} (hc : 1 ≤ c)
    (reach : ∀ x b,deepAt j k n b x → ∃ a∈F.H,(F.node a).Q x ∧ history (F.node a).A b) :
    c^(need n (j+12) F.w.depth F.w.width) * occurrenceCost (lengthEvent j i) k n ≤
    Load.unitCap k * Grouped.value univ (entry F) c := by
  apply Grouped.pieceCover univ (entry F) i k hc _ (fun _ _ => le_rfl)
  intro x b y hy h
  obtain ⟨a,m,p,q⟩ := reach x b h.1.1.1.1
  let z : Row F := ⟨(a,y,sideLists n j i k x y b),(record F ..).mpr ⟨m,hy,x,p,listed n j i k x y h⟩⟩
  exact ⟨z,mem_univ _,le_rfl,p,q,(F.node a).coherent x _ p (spec F z).2.2.choose_spec.1,
    h,follows n j i k x y h⟩
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
