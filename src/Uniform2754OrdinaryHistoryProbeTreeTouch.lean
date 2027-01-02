import Uniform2754OrdinaryHistoryProbeCenterPhysical
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

section
section
section
section
section
section
section
section
section
section
section
section
namespace Signed
variable {X B : Type} [Fintype X] [DecidableEq B]
variable (hit : X → Finset B) (d : X)

def avoid (q : X → ℚ) (U : Finset B) :=
  ∑ x,if ∀ b ∈ U,b ∉ hit x then q x else 0

theorem restrictSet (S R : Finset B) :
    (S \ R).powerset = S.powerset.filter (fun U => ∀ b ∈ U,b ∉ R) := by
  ext U
  simp only [mem_powerset,mem_filter,subset_iff,mem_sdiff]
  grind

theorem iid (q : X → ℚ) (n : ℕ) (S : Finset B) :
    eval hit (List.replicate n q) S =
      ∑ U ∈ S.powerset,(-1:ℚ)^U.card * avoid hit q U ^ n := by
  induction n generalizing S with
  | zero =>
    have g : (∏ _ ∈ S,(1+(-1:ℚ))) = ∑ U ∈ S.powerset,∏ _ ∈ U,(-1:ℚ) := prod_one_add S
    simp only [List.replicate_zero,eval,pow_zero,mul_one]
    simp only [prod_const] at g
    rw [←g]
    by_cases e : S=∅
    · simp [e]
    simp [e,card_ne_zero.mpr (nonempty_iff_ne_empty.mpr e)]
  | succ n ih =>
    rw [List.replicate_succ,eval]
    simp_rw [ih,restrictSet,sum_filter,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro U _
    rw [pow_succ]
    conv => rhs;arg 2;arg 2;unfold avoid
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro x _
    split <;> ring
end Signed
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

variable {B X : Type} [Fintype X] [DecidableEq B] [DecidableEq X]
    (hit : X → Finset B) (d : X)
theorem adjustAvoid (dark : hit d=∅) (v : X → ℚ) (a : ℚ × ℚ) (U : Finset B) :
    Signed.avoid hit (Signed.adjust d v a) U =
      a.1 + a.2 * Signed.avoid hit v U := by
  let R := univ.filter (fun x => ∀ b ∈ U,b ∉ hit x)
  have h : d ∈ R := by simp [R,dark]
  simp only [Signed.avoid,←sum_filter]
  simp only [Signed.adjust,sum_add_distrib,←mul_sum]
  rw [sum_ite_eq']
  exact congrArg (fun m => m + a.2 * ∑ x ∈ R,v x) (if_pos h)

theorem powerDiff (dark : hit d=∅) (v : X → ℚ) (S : Finset B) (n : ℕ) :
    diff (fun i => Signed.eval hit (List.replicate i v) S) n =
    ∑ U ∈ S.powerset,(-1:ℚ)^U.card * (-2036+2048*Signed.avoid hit v U)^n := by
  have h := Signed.collect hit d dark v (List.replicate n (-2036,2048)) S
  rw [List.map_replicate,Signed.iid] at h
  simp only [adjustAvoid hit d dark] at h
  exact h.symm
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Center
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X : Type} {w a b : Path} {p : X → Path}

variable {N : Type} [Fintype N] [DecidableEq N]
  (r : Ranks J) (S : Finset Probe) (c : N → PhysicalRanks.Column) (j : N → J)
def silentWords (w : Path) (U : Finset Probe) (i : N) :=
  (univ : Finset Word).filter fun b => ∀ q ∈ U,q ∉ bright r S w b (c i) (j i)

theorem wordCount (w : Path) (U : Finset Probe) :
    (univ.filter fun b => ∀ q ∈ U,q ∉
      (univ.biUnion fun i => bright r S w (b i) (c i) (j i))) =
      Fintype.piFinset (silentWords r S c j w U) := by
  ext b
  simp only [mem_filter,mem_univ,true_and,mem_biUnion,Fintype.mem_piFinset,silentWords]
  grind

theorem centerSweep (w : Path) (fee : Finset Probe → ℚ) :
    (∑ b,∑ U ∈ (rest r S c j w b).powerset,fee U) =
      ∑ U ∈ S.powerset,(∏ i,((silentWords r S c j w U i).card:ℚ)) * fee U := by
  simp_rw [rest,Signed.restrictSet,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  rw [←sum_filter,wordCount,sum_const,nsmul_eq_mul,Fintype.card_piFinset,Nat.cast_prod]
end Center
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Center
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X : Type} {w a b : Path} {p : X → Path}

variable {N T : Type} [Fintype N] [DecidableEq N] [Fintype T] [Fintype J] [DecidableEq J]
    (j0 : J) (v : J → ℚ) (S : Finset Probe)

def margin (w : Path) (r : Ranks J) (U : Finset Probe) :=
  -2036+2048*Signed.avoid (recorded w r S) (homogeneous j0 v w) U

theorem expand (w : Path) (r : Ranks J) (Q : Finset Probe) (k : ℕ) :
    diff (moment j0 v (recorded w r S) Q) k =
      ∑ U ∈ Q.powerset,(-1:ℚ)^U.card * margin j0 v S w r U ^ k := by
  have dark : recorded w r S (none,j0) = ∅ :=
    subset_empty.mp ((recordsIn w r S none j0).trans (scope (recordsFit w S)).dark.le)
  exact powerDiff (recorded w r S) (none,j0) dark (homogeneous j0 v w) Q k

def sweep (w : Path) (r : Ranks J) (c : N → PhysicalRanks.Column) (j : N → J) (k : ℕ) :=
  ∑ U ∈ S.powerset,(∏ i,((silentWords r S c j w U i).card:ℚ)) *
    ((-1:ℚ)^U.card * margin j0 v S w r U ^ k)

theorem reduceDiff (m : T → ℚ) (target : T → Path) (ranks : T → Ranks J)
    (c : T → N → PhysicalRanks.Column) (j : T → N → J)
    (C : ∀ t,N → Row p (target t)) (k : ℕ) :
    diff (fun i => ∑ t,∑ b,m t * total (C t) *
      moment j0 v (recorded (target t) (ranks t) S)
        (rest (ranks t) S (c t) (j t) (target t) b) i) k =
      ∑ t,m t * total (C t) * sweep j0 v S (target t) (ranks t) (c t) (j t) k := by
  have h := mixSum (T:=T × (N → Word)) (List.replicate k (-2036,2048))
    (fun z => m z.1 * total (C z.1))
    (fun z => moment j0 v (recorded (target z.1) (ranks z.1) S)
      (rest (ranks z.1) S (c z.1) (j z.1) (target z.1) z.2)) 0
  simp only [Fintype.sum_prod_type] at h
  refine h.symm.trans ?_
  apply sum_congr rfl
  intro t _
  rw [←mul_sum]
  congr 1
  change (∑ b,diff (moment j0 v (recorded (target t) (ranks t) S)
    (rest (ranks t) S (c t) (j t) (target t) b)) k) = _
  simp_rw [expand]
  exact centerSweep (ranks t) S (c t) (j t) (target t) _
end Center
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Center
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X : Type} {w a b : Path} {p : X → Path}

variable [Fintype J] [DecidableEq J] (j0 : J) (v : J → ℚ) (S : Finset Probe)

def occupancy (w : Path) (r : Ranks J) (U : Finset Probe) (s : ↥(entire w)) :=
  ∑ a : Pattern s.val,∑ j,if ∀ q ∈ U,q ∉ recorded w r S (some ⟨s,a⟩,j) then 0
    else v j / (2^(8-s.val.1.val) * 1020)

theorem marginEq (tot : ∑ j,v j=1) (w : Path) (r : Ranks J) (U : Finset Probe) :
    margin j0 v S w r U = 12 - ∑ s,occupancy v S w r U s := by
  have one : ∑ x,homogeneous j0 v w x=1 :=
    (Signed.tagSum none j0 v tot _).trans (modelMass _ _)
  let p := homogeneous j0 v w
  let ok := fun x => ∀ q ∈ U,q ∉ recorded w r S x
  have eq : margin j0 v S w r U = 12 - ∑ x,if ok x then 0 else 2048*p x := by
    have h : Signed.avoid (recorded w r S) p U + ∑ x,(if ok x then 0 else p x) = 1 := by
      rw [Signed.avoid,←sum_add_distrib,←one]
      exact sum_congr rfl fun x _ => by dsimp only [ok,p];split <;> ring
    have e : (∑ x,if ok x then 0 else 2048*p x) = 2048 * ∑ x,if ok x then 0 else p x := by
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by split <;> ring
    rw [e]
    change -2036 + 2048 * Signed.avoid (recorded w r S) p U = _
    linarith
  have dark (j : J) : recorded w r S (none,j) = ∅ :=
    subset_empty.mp ((recordsIn w r S none j).trans (scope (recordsFit w S)).dark.le)
  rw [eq,Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_sigma]
  have zero : (∑ j,if ok (none,j) then 0 else 2048*p (none,j)) = 0 := by
    simp [ok,dark]
  rw [zero,zero_add]
  congr 1
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro j _
  dsimp only [ok]
  split
  · rfl
  simp [p,homogeneous,Signed.tag,Signed.conditional,model]
  ring
end Center
end Seam
end

namespace Seam.Tree
open Finset.Nat
abbrev Wire := Bool × ℕ × ℕ
def glue (x y : Wire) : Wire :=
  (x.1 || y.1,x.2.1 + x.1.toNat,y.2.2 + y.1.toNat)
def overlap (x y : Wire) : ℕ := max x.2.2 y.2.1
abbrev Action := ℕ → (Wire → ℚ) → ℚ

def single (w : Wire) (m : ℕ) (v : ℚ) : Action :=
  fun k f => v * (m.choose k : ℚ) * f w

def join (A B : Action) : Action :=
  fun k f => ∑ ij ∈ antidiagonal k,∑ ab ∈ antidiagonal ij.1,
    A ab.1 (fun x => B ab.2 (fun y => ((overlap x y).choose ij.2 : ℚ) * f (glue x y)))

theorem oneJoin (x y : Wire) (m n : ℕ) (u v : ℚ) :
    join (single x m u) (single y n v) =
      single (glue x y) (m+n+overlap x y) (u*v) := by
  funext k f
  simp only [join,single, Nat.add_choose_eq m n, Nat.add_choose_eq (m+n) (overlap x y),
    Nat.cast_sum,Nat.cast_mul,mul_sum,sum_mul]
  apply sum_congr rfl
  intro ij _
  apply sum_congr rfl
  intro ab _
  ring
end Seam.Tree
end

namespace Seam.Tree

inductive Leaves where
  | leaf (s : Bool)
  | node (x y : Leaves)
  deriving DecidableEq

def wire : Leaves → Wire
  | .leaf s => (s,0,0)
  | .node x y => glue (wire x) (wire y)
def blocked : Leaves → ℕ
  | .leaf _ => 0
  | .node x y => blocked x + blocked y + overlap (wire x) (wire y)
def count : Leaves → ℕ
  | .leaf s => s.toNat
  | .node x y => count x + count y
def unit (x : Leaves) : Action :=
  single (wire x) (blocked x) ((-1:ℚ)^count x)
def aggregate (X : Finset Leaves) : Action := fun k f => ∑ x ∈ X,unit x k f
def pair (x : Leaves × Leaves) := Leaves.node x.1 x.2

theorem unitJoin (x y : Leaves) : unit (.node x y) = join (unit x) (unit y) := by
  rw [unit,unit,unit,oneJoin,wire,blocked,count,pow_add]

theorem aggregateJoin (X Y : Finset Leaves) :
    aggregate ((X ×ˢ Y).image pair) = join (aggregate X) (aggregate Y) := by
  funext k f
  rw [aggregate,sum_image,sum_product]
  · simp only [pair,unitJoin,join,aggregate]
    conv => lhs;arg 2;ext x;rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro ij _
    conv => lhs;arg 2;ext x;rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro ab _
    apply sum_congr rfl
    intro x _
    simp only [unit,single,mul_sum]
  rintro ⟨x,y⟩ _ ⟨u,v⟩ _ h
  simp [pair] at h
  exact Prod.ext h.1 h.2
end Seam.Tree
end

namespace Seam.Tree

def all : ℕ → Finset Leaves
  | 0 => {.leaf false,.leaf true}
  | n+1 => ((all n) ×ˢ (all n)).image pair

def run : ℕ → Action
  | 0 => fun k f => if k=0 then f (false,0,0) - f (true,0,0) else 0
  | n+1 => join (run n) (run n)

theorem runEq (n : ℕ) : run n = aggregate (all n) := by
  induction n with
  | zero =>
    funext k f
    cases k with
    | zero => simp [run,all,aggregate,unit,single,wire,count,sub_eq_add_neg]
    | succ k => simp [run,all,aggregate,unit,single,blocked]
  | succ n ih => rw [run,all,aggregateJoin,ih]

def branch (b : Bool) : List Bool ↪ List Bool where
  toFun := List.cons b
  inj' := by intro x y h; exact (List.cons.inj h).2

@[simp] theorem branchApply (b : Bool) (xs : List Bool) : branch b xs = b::xs := rfl

def extend (X Y : Finset (List Bool)) := X.map (branch false) ∪ Y.map (branch true)
theorem memExtend (b : Bool) (xs : List Bool) (X Y : Finset (List Bool)) :
    b::xs ∈ extend X Y ↔ if b then xs ∈ Y else xs ∈ X := by
  cases b <;> simp [extend]

theorem distinct (X Y : Finset (List Bool)) :
    Disjoint (X.map (branch false)) (Y.map (branch true)) := by
  rw [disjoint_left]
  rintro _ h g
  obtain ⟨x,_,rfl⟩ := mem_map.mp h
  obtain ⟨y,_,h⟩ := mem_map.mp g
  simp at h

def paths : Leaves → Finset (List Bool)
  | .leaf s => if s then {[]} else ∅
  | .node x y => extend (paths x) (paths y)

theorem pathCount (x : Leaves) : (paths x).card = count x := by
  induction x with
  | leaf s => cases s <;> simp [paths,count]
  | node x y i j => rw [paths,extend,card_union_of_disjoint (distinct _ _),card_map,card_map,i,j,count]
end Seam.Tree
end

namespace Seam.Tree
abbrev SetOfPaths := Finset (List Bool)

def words : ℕ → SetOfPaths
  | 0 => {[]}
  | n+1 => extend (words n) (words n)

theorem memWords (n : ℕ) (ys : List Bool) :
    ys ∈ words n ↔ ys.length=n := by
  induction n generalizing ys with
  | zero => simp [words]
  | succ n ih =>
    cases ys with
    | nil => simp [words,extend]
    | cons b ys => simp [words,memExtend,ih]

def sub (b : Bool) (X : SetOfPaths) (n : ℕ) := (words n).filter fun y => b::y ∈ X

theorem subBack (X : SetOfPaths) (n : ℕ) (h : X ⊆ words (n+1)) :
    extend (sub false X n) (sub true X n) = X := by
  ext ys
  cases ys with
  | nil =>
    have e : [] ∉ X := fun p => by have q := (memWords _ _).mp (h p);simp at q
    simp [e,extend,branch]
  | cons b ys =>
    have q : b::ys ∈ X → ys ∈ words n := by
      intro p
      rw [memWords]
      simpa using (memWords _ _).mp (h p)
    cases b <;> simp [memExtend,sub] <;> grind

theorem splitAll {x : Leaves} {n : ℕ} (h : x ∈ all (n+1)) :
    ∃ y ∈ all n,∃ z ∈ all n,x=.node y z := by
  rw [all] at h
  obtain ⟨⟨y,z⟩,m,rfl⟩ := mem_image.mp h
  obtain ⟨i,j⟩ := mem_product.mp m
  exact ⟨y,i,z,j,rfl⟩

theorem existsTree {X : SetOfPaths} {n : ℕ} (h : X ⊆ words n) :
    ∃ x ∈ all n,paths x=X := by
  induction n generalizing X with
  | zero =>
    rcases X.eq_empty_or_nonempty with e|⟨x,hx⟩
    · exact ⟨.leaf false,by simp [all],by simp [e,paths]⟩
    have e := h hx
    rw [words,mem_singleton] at e
    subst x
    exact ⟨.leaf true,by simp [all],Subset.antisymm (by simpa [paths] using hx) h⟩
  | succ n ih =>
    obtain ⟨x,hx,e⟩ := ih (X:=sub false X n) (filter_subset _ _)
    obtain ⟨y,hy,f⟩ := ih (X:=sub true X n) (filter_subset _ _)
    refine ⟨.node x y,?_,by rw [paths,e,f,subBack X n h]⟩
    rw [all]
    exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩
end Seam.Tree
end

namespace Seam.Tree
theorem selected {x : Leaves} {n : ℕ} (h : x ∈ all n) : paths x ⊆ words n := by
  induction n generalizing x with
  | zero =>
    rw [all,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> simp [paths,words]
  | succ n ih =>
    obtain ⟨a,ha,b,hb,rfl⟩ := splitAll h
    rw [paths,words]
    intro t ht
    cases t with
    | nil => simp [extend] at ht
    | cons r t =>
      rw [memExtend] at ht ⊢
      split at ht <;> split <;> first | exact ih ha ht | exact ih hb ht | contradiction

theorem unique {x y : Leaves} {n : ℕ} (hx : x ∈ all n) (hy : y ∈ all n) (e : paths x=paths y) :
    x=y := by
  induction n generalizing x y with
  | zero =>
    rw [all,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp [paths] at *
  | succ n ih =>
    obtain ⟨a,ha,b,hb,rfl⟩ := splitAll hx
    obtain ⟨c,hc,d,hd,rfl⟩ := splitAll hy
    rw [paths,paths] at e
    have g (r : Bool) (z : List Bool) : (r::z ∈ extend (paths a) (paths b)) ↔ (r::z ∈ extend (paths c) (paths d)) := by rw [e]
    have p : paths a = paths c := by
      ext z
      simpa [memExtend] using g false z
    have q : paths b = paths d := by
      ext z
      simpa [memExtend] using g true z
    rw [ih ha hc p,ih hb hd q]

theorem signed (n : ℕ) (f : SetOfPaths → ℚ) :
    (∑ U ∈ (words n).powerset,(-1:ℚ)^U.card * f U) =
    ∑ x ∈ all n,(-1:ℚ)^count x * f (paths x) := by
  have h : (all n).image paths = (words n).powerset := by
    ext U
    rw [mem_image,mem_powerset]
    exact ⟨by rintro ⟨x,hx,rfl⟩;exact selected hx,existsTree⟩
  rw [←h,sum_image (fun _ hx _ hy e => unique hx hy e)]
  simp_rw [pathCount]
end Seam.Tree
end

namespace Seam.Tree

theorem live (x : Leaves) : (wire x).1=true ↔ (paths x).Nonempty := by
  induction x with
  | leaf b => cases b <;> simp [wire,paths]
  | node x y ix iy =>
    simp only [wire,glue,Bool.or_eq_true,ix,iy,paths,extend,union_nonempty,map_nonempty]

def reach (x : Leaves) (r : Bool) := if r then (wire x).2.2 else (wire x).2.1
def side (r : Bool) (d : ℕ) (X : SetOfPaths) :=
  ∃ t : List Bool,List.replicate d r ++ t ∈ X

theorem reaches (x : Leaves) (r : Bool) (d : ℕ) :
    d < reach x r ↔ side r (d+1) (paths x) := by
  induction x generalizing d with
  | leaf s =>
    cases s <;> simp [wire,paths,reach,side,List.replicate_succ]
  | node x y ix iy =>
    have k : side r (d+1) (paths (.node x y)) ↔
        side r d (paths (if r then y else x)) := by
      cases r <;> simp [side,List.replicate_succ,paths,memExtend]
    rw [k]
    have step (a : Leaves) (ih : ∀ e,e < reach a r ↔ side r (e+1) (paths a)) :
        d < reach a r + (wire a).1.toNat ↔ side r d (paths a) := by
      cases d with
      | zero =>
        have e : side r 0 (paths a) ↔ (paths a).Nonempty := by simp [side,Finset.Nonempty]
        rw [e,←live]
        cases h : (wire a).1 with
        | true => simp
        | false =>
          have t : reach a r=0 := by
            by_contra! u
            obtain ⟨z,hz⟩ := (ih 0).mp (by omega)
            have y := (live a).mpr ⟨_,hz⟩
            simp [h] at y
          simp [t]
      | succ d =>
        rw [←ih]
        cases h : (wire a).1 with
        | true => simp
        | false =>
          have t : reach a r=0 := by
            by_contra! u
            obtain ⟨z,hz⟩ := (ih 0).mp (by omega)
            have y := (live a).mpr ⟨_,hz⟩
            simp [h] at y
          simp [t]
    cases r with
    | false => exact step x ix
    | true => exact step y iy
end Seam.Tree
end

namespace Seam.Tree

inductive Boundary where
  | joint (d : ℕ)
  | inside (b : Bool) (e : Boundary)
  deriving DecidableEq

def atRoot : ℕ ↪ Boundary := ⟨Boundary.joint,by intro a b h; exact Boundary.joint.inj h⟩
def down (b : Bool) : Boundary ↪ Boundary := ⟨Boundary.inside b,by intro a c h; exact (Boundary.inside.inj h).2⟩

@[simp] theorem rootDef (d : ℕ) : atRoot d = .joint d := rfl
@[simp] theorem downDef (b : Bool) (e : Boundary) : down b e = .inside b e := rfl

def merged (n : ℕ) (X Y : Finset Boundary) :=
  (range n).map atRoot ∪ (X.map (down false) ∪ Y.map (down true))

def banned : Leaves → Finset Boundary
  | .leaf _ => ∅
  | .node x y => merged (overlap (wire x) (wire y)) (banned x) (banned y)

theorem mergedCard (n : ℕ) (X Y : Finset Boundary) :
    (merged n X Y).card = X.card + Y.card + n := by
  have a : Disjoint ((range n).map atRoot) (X.map (down false) ∪ Y.map (down true)) := by
    rw [disjoint_left]
    intro e h
    obtain ⟨d,_,rfl⟩ := mem_map.mp h
    simp
  have b : Disjoint (X.map (down false)) (Y.map (down true)) := by
    rw [disjoint_left]
    intro e h
    obtain ⟨d,_,rfl⟩ := mem_map.mp h
    simp
  rw [merged,card_union_of_disjoint a,card_union_of_disjoint b,card_map,card_map,card_map,
    card_range,add_comm n]

theorem banCount (x : Leaves) : (banned x).card = blocked x := by
  induction x with
  | leaf b => simp [banned,blocked]
  | node x y ix iy => rw [banned,mergedCard,ix,iy,blocked]
end Seam.Tree
end

namespace Seam.Tree
def address : Boundary → Bool → List Bool
  | .joint d,b => b :: List.replicate (d+1) (!b)
  | .inside s e,b => s :: address e b

def touched (e : Boundary) (X : SetOfPaths) := ∃ b t,address e b ++ t ∈ X

theorem rootTouched (x y : Leaves) (d : ℕ) :
    touched (.joint d) (paths (.node x y)) ↔ d < overlap (wire x) (wire y) := by
  rw [overlap,lt_max_iff]
  change _ ↔ d < reach x true ∨ d < reach y false
  rw [reaches,reaches]
  simp [touched,address,paths,memExtend,side,Bool.exists_bool]

theorem downTouched (x y : Leaves) (s : Bool) (e : Boundary) :
    touched (.inside s e) (paths (.node x y)) ↔ touched e (paths (if s then y else x)) := by
  cases s <;> simp [touched,address,paths,memExtend]

theorem touches (x : Leaves) (e : Boundary) :
    e ∈ banned x ↔ touched e (paths x) := by
  induction x generalizing e with
  | leaf b =>
    cases e <;> cases b <;> simp [touched,address,paths,banned]
  | node x y ix iy =>
    cases e with
    | joint d => rw [rootTouched];simp [banned,merged]
    | inside b e =>
      rw [downTouched]
      cases b <;> simp [banned,merged,ix,iy]
end Seam.Tree
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
