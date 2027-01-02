import Uniform2754OrdinaryHistoryProbePoolSieve
import Uniform2754HighSourceRollingMenu
import Uniform2754RimArithmeticDefNormalize
import Uniform2754OrdinaryHistoryProbeRimOrient
import Uniform2754RimArithmeticDefSlot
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
namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


def pack (b : Bool) (x : Leaves) : RimArithmetic.Branch :=
  ⟨(wire x).1,reach x b,reach x (!b),blocked x⟩

def fork (b : Bool) (x y : Leaves) := if b then Leaves.node y x else Leaves.node x y

theorem packFork (b : Bool) (x y : Leaves) :
    pack b (fork b x y) = RimArithmetic.join (pack b x) (pack b y) := by
  cases b
  · rfl
  simp only [pack,fork,reach,if_true,wire,glue,blocked,overlap,
    Bool.not_true,Bool.false_eq_true,if_false,RimArithmetic.join]
  rw [Bool.or_comm,add_comm (blocked y),max_comm]

def pad : ℕ → Leaves
  | 0 => .leaf false
  | n+1 => .node (pad n) (pad n)

def line (b : Bool) : ℕ → Leaves
  | 0 => .leaf true
  | n+1 => fork b (line b n) (pad n)

def shoot (b : Bool) : ℕ → Leaves
  | 0 => .leaf true
  | n+1 => fork b (line (!b) n) (pad n)

theorem padPack (b : Bool) (n : ℕ) : pack b (pad n) = ⟨false,0,0,0⟩ := by
  induction n with
  | zero => cases b <;> rfl
  | succ n ih =>
    rw [show pad (n+1) = fork b (pad n) (pad n) by cases b <;> rfl,packFork,ih]
    rfl

theorem linePack (b : Bool) (n : ℕ) : pack b (line b n) = ⟨true,n,0,0⟩ := by
  induction n with
  | zero => cases b <;> rfl
  | succ n ih =>
    rw [line,packFork,ih,padPack]
    rfl

theorem shootPack (b : Bool) (n : ℕ) :
    pack b (shoot b n) = ⟨true,min 1 n,0,n-1⟩ := by
  cases n with
  | zero => cases b <;> rfl
  | succ n =>
    have h : pack b (line (!b) n) = ⟨true,0,n,0⟩ := by
      have k := linePack (!b) n
      simp only [pack,Bool.not_not,RimArithmetic.Branch.mk.injEq] at k ⊢
      exact ⟨k.1,k.2.2.1,k.2.1,k.2.2.2⟩
    rw [shoot,packFork,h,padPack]
    rw [min_eq_left (by omega)]
    simp [RimArithmetic.join]
def suffixWord (b : Bool) : ℕ → List Bool
  | 0 => []
  | n+1 => b :: List.replicate n (!b)

def graft (b : Bool) (r : ℕ) : Leaves → Leaves
  | .leaf false => pad r
  | .leaf true => shoot b r
  | .node x y => .node (graft b r x) (graft b r y)

theorem forkMember {n : ℕ} {x y : Leaves}
    (b : Bool) (hx : x ∈ Seam.Tree.all n) (hy : y ∈ Seam.Tree.all n) :
    fork b x y ∈ Seam.Tree.all (n+1) := by
  rw [Seam.Tree.all]
  cases b
  · exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩
  exact mem_image.mpr ⟨(y,x),mem_product.mpr ⟨hy,hx⟩,rfl⟩

theorem padMember (n : ℕ) : pad n ∈ Seam.Tree.all n := by
  induction n with
  | zero => simp [pad,Seam.Tree.all]
  | succ n ih => exact forkMember false ih ih

theorem lineMember (b : Bool) (n : ℕ) : line b n ∈ Seam.Tree.all n := by
  induction n with
  | zero => simp [line,Seam.Tree.all]
  | succ n ih => exact forkMember b ih (padMember n)

theorem shootMember (b : Bool) (n : ℕ) : shoot b n ∈ Seam.Tree.all n := by
  cases n with
  | zero => simp [shoot,Seam.Tree.all]
  | succ n => exact forkMember b (lineMember (!b) n) (padMember n)

theorem graftMember (b : Bool) (r : ℕ) {x : Leaves} {n : ℕ}
    (h : x ∈ Seam.Tree.all n) : graft b r x ∈ Seam.Tree.all (r+n) := by
  induction n generalizing x with
  | zero =>
    rw [Seam.Tree.all,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact padMember r
    exact shootMember b r
  | succ n ih =>
    obtain ⟨x,hx,y,hy,rfl⟩ := splitAll h
    exact forkMember false (ih hx) (ih hy)
theorem padPaths (n : ℕ) : Seam.Tree.paths (pad n)=∅ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pad,Seam.Tree.paths,Seam.Tree.extend,ih]

theorem forkPaths (b : Bool) (x : Leaves) (n : ℕ) :
    Seam.Tree.paths (fork b x (pad n)) = (Seam.Tree.paths x).image (List.cons b) := by
  cases b <;> ext ys <;> simp [fork,Seam.Tree.paths,Seam.Tree.extend,padPaths]

theorem linePaths (b : Bool) (n : ℕ) :
    Seam.Tree.paths (line b n) = {List.replicate n b} := by
  induction n with
  | zero => rfl
  | succ n ih => simp [line,forkPaths,ih,List.replicate_succ]

theorem shootPaths (b : Bool) (n : ℕ) :
    Seam.Tree.paths (shoot b n) = {suffixWord b n} := by
  cases n with
  | zero => rfl
  | succ n => simp [shoot,forkPaths,linePaths,suffixWord]

theorem mapBranch (a : Bool) (X : SetOfPaths) (z : List Bool) :
    (X.image (· ++ z)).map (branch a) = (X.map (branch a)).image (· ++ z) := by
  simp only [map_eq_image,image_image]
  rfl

theorem graftPaths (b : Bool) (r : ℕ) (x : Leaves) :
    Seam.Tree.paths (graft b r x) =
      (Seam.Tree.paths x).image (· ++ suffixWord b r) := by
  induction x with
  | leaf u => cases u <;> simp [graft,Seam.Tree.paths,padPaths,shootPaths]
  | node x y a c => simp only [graft,Seam.Tree.paths,Seam.Tree.extend,a,c,image_union,mapBranch]
theorem graftFork (b : Bool) (r : ℕ) (x y : Leaves) :
    graft b r (fork b x y)=fork b (graft b r x) (graft b r y) := by
  cases b <;> rfl

theorem sumFork (b : Bool) (n : ℕ) (g : Leaves → ℤ) :
    (∑ x ∈ Seam.Tree.all (n+1),g x) =
      ∑ x ∈ Seam.Tree.all n,∑ y ∈ Seam.Tree.all n,g (fork b x y) := by
  rw [Seam.Tree.all,sum_image,sum_product]
  · cases b
    · rfl
    rw [sum_comm]
    rfl
  rintro ⟨x,y⟩ _ ⟨u,v⟩ _ e
  simp [Seam.Tree.pair] at e
  exact Prod.ext e.1 e.2

theorem forkCount (b : Bool) (x y : Leaves) :
    Seam.Tree.count (fork b x y)=Seam.Tree.count x+Seam.Tree.count y := by
  cases b <;> simp [fork,Seam.Tree.count,add_comm]

theorem treeEq (b : Bool) (r n : ℕ) (g : RimArithmetic.Branch → ℤ) :
    RimArithmetic.tree r n g =
      ∑ x ∈ Seam.Tree.all n,(-1:ℤ)^Seam.Tree.count x * g (pack b (graft b r x)) := by
  induction n generalizing g with
  | zero =>
    rw [RimArithmetic.tree,Seam.Tree.all,sum_insert (by simp),sum_singleton]
    simp only [graft,Seam.Tree.count,padPack,shootPack,Bool.toNat_false,Bool.toNat_true,
      pow_zero,pow_one,one_mul,neg_mul,sub_eq_add_neg]
  | succ n ih =>
    rw [RimArithmetic.tree,ih,sumFork b n]
    apply sum_congr rfl
    intro x _
    rw [ih,mul_sum]
    apply sum_congr rfl
    intro y _
    rw [graftFork,packFork,forkCount,pow_add,mul_assoc]
def cut (U : Rim.Span) : RimArithmetic.Cut := (U false,U true)

theorem cue (b : Bool) (U : Rim.Span) (x : Leaves)
    (g : RimArithmetic.Sym → RimArithmetic.Cut → ℕ → ℤ) :
    (let v := if b then (cut U).swap else cut U
     let p := pack b x
     let out : RimArithmetic.Cut := (v.1-1,p.left)
     g (p.used,v.2 == 0,v.1 == 0) (if b then out.swap else out)
       (p.cost + max p.right (v.2-1))) =
    g (Rim.orient b (Rim.flags U x)) (cut (Rim.updateSpan U b x))
      (blocked x + Rim.lost U b x) := by
  have eq (n : ℕ) : (n == 0) = decide (n=0) := by cases n <;> simp
  cases b <;> simp [eq,cut,pack,Rim.orient,Rim.flags,Rim.updateSpan,Rim.lost,max_comm]

theorem directed (b : Bool) (H : ℕ) (U : Rim.Span)
    (g : RimArithmetic.Sym → RimArithmetic.Cut → ℕ → ℤ) :
    RimArithmetic.directedSlot H (cut U) b g =
    ∑ x ∈ Seam.Tree.all 2,(-1:ℤ)^Seam.Tree.count x *
      (let y := graft b (H-2) x
       g (Rim.orient b (Rim.flags U y)) (cut (Rim.updateSpan U b y))
         (blocked y + Rim.lost U b y)) := by
  unfold RimArithmetic.directedSlot
  dsimp only
  rw [treeEq b]
  apply sum_congr rfl
  intro x _
  exact congrArg (fun a => (-1:ℤ)^Seam.Tree.count x * a) (cue b U _ g)
end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling

local instance poolChoiceProbe : DecidableEq Probe := Classical.typeDecidableEq Probe

def paint (w : Path) (t : ℕ) (ys : List Bool) :=
  Probe.later t (ys ++ suffixWord (w.dir t) (45-t-2))

theorem paintInj (w : Path) (t : ℕ) : Function.Injective (paint w t) := by
  intro xs ys h
  exact List.append_cancel_right (Probe.later.inj h).2

theorem paintMenu (w : Path) {t : ℕ} (ht : t ∈ slots) :
    (twoWords w t).image (Probe.later t) = (Seam.Tree.words 2).image (paint w t) := by
  have k : Seam.Tree.words 2 =
      (univ : Finset (Bool × Bool)).image (fun p => [p.1,p.2]) := by decide
  rw [k,twoWords,image_image,image_image]
  apply image_congr
  intro p _
  simp only [Function.comp_apply,twoBits,paint]
  have g := (inSlots t).mp ht
  by_cases h : t=43
  · subst t
    rfl
  rw [if_neg h,show 45-t-2 = 42-t+1 by omega,suffixWord]
 

theorem sumForkRat (b : Bool) (n : ℕ) (g : Leaves → ℚ) :
    (∑ x ∈ Seam.Tree.all (n+1),g x) =
      ∑ x ∈ Seam.Tree.all n,∑ y ∈ Seam.Tree.all n,g (fork b x y) := by
  rw [Seam.Tree.all,sum_image,sum_product]
  · cases b
    · rfl
    rw [sum_comm]
    rfl
  rintro ⟨x,y⟩ _ ⟨u,v⟩ _ e
  simp [Seam.Tree.pair] at e
  exact Prod.ext e.1 e.2

theorem treeEqRat (b : Bool) (r n : ℕ) (g : RimArithmetic.Branch → ℚ) :
    RimArithmetic.rationalTree r n g =
      ∑ x ∈ Seam.Tree.all n,(-1:ℚ)^Seam.Tree.count x * g (pack b (graft b r x)) := by
  induction n generalizing g with
  | zero =>
    rw [RimArithmetic.rationalTree,Seam.Tree.all,sum_insert (by simp),sum_singleton]
    simp only [graft,Seam.Tree.count,padPack,shootPack,Bool.toNat_false,Bool.toNat_true,
      pow_zero,pow_one,one_mul,neg_mul,sub_eq_add_neg]
  | succ n ih =>
    rw [RimArithmetic.rationalTree,ih,sumForkRat b n]
    apply sum_congr rfl
    intro x _
    rw [ih,mul_sum]
    apply sum_congr rfl
    intro y _
    rw [graftFork,packFork,forkCount,pow_add,mul_assoc]
theorem cueRat (b : Bool) (U : Rim.Span) (x : Leaves)
    (g : RimArithmetic.Sym → RimArithmetic.Cut → ℕ → ℚ) :
    (let v := if b then (cut U).swap else cut U
     let p := pack b x
     let out : RimArithmetic.Cut := (v.1-1,p.left)
     g (p.used,v.2 == 0,v.1 == 0) (if b then out.swap else out)
       (p.cost + max p.right (v.2-1))) =
    g (Rim.orient b (Rim.flags U x)) (cut (Rim.updateSpan U b x))
      (blocked x + Rim.lost U b x) := by
  have eq (n : ℕ) : (n == 0) = decide (n=0) := by cases n <;> simp
  cases b <;> simp [eq,cut,pack,Rim.orient,Rim.flags,Rim.updateSpan,Rim.lost,max_comm]

theorem directedRat (b : Bool) (H : ℕ) (U : Rim.Span)
    (g : RimArithmetic.Sym → RimArithmetic.Cut → ℕ → ℚ) :
    RimArithmetic.rationalDirection H (cut U) b g =
    ∑ x ∈ Seam.Tree.all 2,(-1:ℚ)^Seam.Tree.count x *
      (let y := graft b (H-2) x
       g (Rim.orient b (Rim.flags U y)) (cut (Rim.updateSpan U b y))
         (blocked y + Rim.lost U b y)) := by
  unfold RimArithmetic.rationalDirection
  dsimp only
  rw [treeEqRat b]
  apply sum_congr rfl
  intro x _
  exact congrArg (fun a => (-1:ℚ)^Seam.Tree.count x * a) (cueRat b U _ g)

theorem choose (w : Path) {t : ℕ} (ht : t ∈ slots) (f : Finset Probe → ℚ) :
    (∑ D ∈ ((twoWords w t).image (Probe.later t)).powerset,(-1:ℚ)^D.card * f D) =
    ∑ x ∈ Seam.Tree.all 2,(-1:ℚ)^Seam.Tree.count x *
      f (Seam.Tree.family t (Seam.Tree.paths (graft (w.dir t) (45-t-2) x))) := by
  rw [paintMenu w ht,powerset_image,
    sum_image (image_injOn_powerset_of_injOn (paintInj w t).injOn)]
  have h : (Seam.Tree.all 2).image Seam.Tree.paths = (Seam.Tree.words 2).powerset := by
    ext U
    rw [mem_image,mem_powerset]
    exact ⟨by rintro ⟨x,hx,rfl⟩;exact Seam.Tree.selected hx,existsTree⟩
  rw [←h,sum_image (fun _ hx _ hy e => Seam.Tree.unique hx hy e)]
  simp only [card_image_of_injective _ (paintInj w t),pathCount,Seam.Tree.family,graftPaths,image_image]
  rfl
theorem decodeFamily (t : ℕ) {x : Leaves} (hx : x ∈ Seam.Tree.all (45-t)) :
    Rim.decode (Seam.Tree.family t (Seam.Tree.paths x)) t = x := by
  obtain ⟨g,h⟩ := Rim.decoded (Seam.Tree.family t (Seam.Tree.paths x)) t
  apply Seam.Tree.unique g hx
  rw [h]
  ext ys
  have m : ys ∈ Seam.Tree.paths x → ys ∈ Seam.Tree.words (45-t) := fun p => Seam.Tree.selected hx p
  rw [Rim.seen,mem_filter,Seam.Tree.family,mem_image]
  constructor
  · rintro ⟨_,z,h,e⟩
    rwa [←(Probe.later.inj e).2]
  exact fun h => ⟨m h,ys,h,rfl⟩

theorem directedSlot (w : Path) {t : ℕ} (ht : t ∈ slots) (U : Rim.Span)
    (g : RimArithmetic.Sym → RimArithmetic.Cut → ℕ → ℚ) :
    RimArithmetic.rationalDirection (45-t) (cut U) (w.dir t) g =
    ∑ D ∈ ((twoWords w t).image (Probe.later t)).powerset,(-1:ℚ)^D.card *
      (let y := Rim.decode D t
       g (Rim.orient (w.dir t) (Rim.flags U y)) (cut (Rim.updateSpan U (w.dir t) y))
         (blocked y + Rim.lost U (w.dir t) y)) := by
  rw [directedRat,choose w ht]
  apply sum_congr rfl
  intro x hx
  have h := graftMember (w.dir t) (45-t-2) hx
  have q := (inSlots _).mp ht
  rw [show 45-t-2+2=45-t by omega] at h
  rw [decodeFamily t h]
def tests (w : Path) (t : ℕ) := (twoWords w t).image (Probe.later t)
def stack (w : Path) : ℕ → ℕ → Finset Probe
  | _,0 => ∅
  | t,n+1 => tests w t ∪ stack w (t+1) n

theorem testIff (w : Path) (s t : ℕ) (ys : List Bool) :
    Probe.later s ys ∈ tests w t ↔ s=t ∧ ys ∈ twoWords w t := by
  simp [tests,eq_comm,and_comm]

theorem stackIff (w : Path) (s t n : ℕ) (ys : List Bool) :
    Probe.later s ys ∈ stack w t n ↔ t ≤ s ∧ s < t+n ∧ ys ∈ twoWords w s := by
  induction n generalizing t with
  | zero => simp [stack] <;> omega
  | succ n ih =>
    rw [stack,mem_union,testIff,ih]
    constructor
    · rintro (⟨rfl,h⟩|⟨u,v,h⟩) <;> exact ⟨by omega,by omega,h⟩
    rintro ⟨u,v,h⟩
    by_cases e : s=t
    · subst s
      exact Or.inl ⟨rfl,h⟩
    exact Or.inr ⟨by omega,by omega,h⟩

theorem disjointStep (w : Path) (t n : ℕ) :
    Disjoint (tests w t) (stack w (t+1) n) := by
  rw [disjoint_left]
  intro y h g
  obtain ⟨ys,_,rfl⟩ := mem_image.mp h
  have k := ((stackIff _ _ _ _ _).mp g).1
  omega

theorem allTests (w : Path) : twoMenu w = guardSet ∪ stack w 36 8 := by
  rw [twoMenu]
  congr 1
  ext q
  cases q with
  | later s ys =>
    rw [stackIff,mem_biUnion]
    constructor
    · rintro ⟨t,h,u⟩
      obtain ⟨rfl,g⟩ := (testIff _ _ _ _).mp u
      have k := (inSlots _).mp (List.mem_toFinset.mp h)
      exact ⟨k.1,k.2,g⟩
    rintro ⟨a,b,c⟩
    exact ⟨s,List.mem_toFinset.mpr ((inSlots _).mpr ⟨a,b⟩),mem_image_of_mem _ c⟩
  | _ => simp [stack,tests]
def labeled (w : Path) : ℕ → List Rim.Label → List Rim.Glyph
  | _,[] => []
  | t,s::p => Rim.orient (w.dir t) s :: labeled w (t+1) p

abbrev Result := RimArithmetic.Pattern → RimArithmetic.Cut → ℕ → ℚ
def read (w : Path) (t : ℕ) (g : Result) (e : Rim.Message) :=
  g (labeled w t e.program) (cut e.last) e.count

def fixed (w : Path) : ℕ → ℕ → RimArithmetic.Cut → Result → ℚ
  | _,0,u,g => g [] u 0
  | t,n+1,u,g => RimArithmetic.rationalDirection (45-t) u (w.dir t)
      fun s v i => fixed w (t+1) n v (fun p z j => g (s::p) z (i+j))

theorem decodedStep {w : Path} {t n : ℕ} {C D : Finset Probe}
    (p : C ⊆ tests w t) (q : D ⊆ stack w (t+1) n) :
    Rim.decode (C ∪ D) t=Rim.decode C t := by
  have k : Rim.seen (C ∪ D) t=Rim.seen C t := by
    ext ys
    simp only [Rim.seen,mem_filter,mem_union]
    have z : Probe.later t ys ∉ D := fun h =>
      (Nat.not_succ_le_self _) ((stackIff _ _ _ _ _).mp (q h)).1
    simp [z]
  exact Seam.Tree.unique (Rim.decoded _ _).1 (Rim.decoded _ _).1
    ((Rim.decoded _ _).2.trans (k.trans (Rim.decoded _ _).2.symm))

theorem compiledStep {w : Path} {t n : ℕ} {C D : Finset Probe}
    (p : C ⊆ tests w t) (q : D ⊆ stack w (t+1) n) (U : Rim.Span) :
    Rim.compile w (Rim.decode (C ∪ D)) (t+1) n U =
      Rim.compile w (Rim.decode D) (t+1) n U := by
  apply Rim.same
  intro s u _ ys
  rw [mem_union]
  have z : Probe.later s ys ∉ C := by
    intro h
    have m := ((testIff _ _ _ _).mp (p h)).1
    omega
  simp [z]
theorem fixedEq (w : Path) (t n : ℕ) (lo : 36 ≤ t) (hi : t+n ≤ 44) (U : Rim.Span) (g : Result) :
    fixed w t n (cut U) g =
      ∑ D ∈ (stack w t n).powerset,(-1:ℚ)^D.card *
        read w t g (Rim.compile w (Rim.decode D) t n U) := by
  induction n generalizing t U g with
  | zero => simp [fixed,stack,read,Rim.compile,labeled]
  | succ n ih =>
    have l := (inSlots t).mpr ⟨lo,by omega⟩
    rw [fixed,directedSlot w l,stack,parts _ _ (disjointStep w t n)]
    apply sum_congr rfl
    intro C hC
    dsimp only
    rw [ih (t+1) (by omega) (by omega)]
    apply congrArg (fun q : ℚ => (-1:ℚ)^C.card*q)
    apply sum_congr rfl
    intro D hD
    have p : C ⊆ tests w t := mem_powerset.mp hC
    have q : D ⊆ stack w (t+1) n := mem_powerset.mp hD
    simp only [Rim.compile,decodedStep p q,compiledStep p q,read,labeled]
    simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


def heights : ℕ → ℕ → List ℕ
  | _,0 => []
  | t,n+1 => (45-t) :: heights (t+1) n

def strand : ℕ → List Bool → RimArithmetic.Cut → Result → ℚ
  | _,[],u,g => g [] u 0
  | t,b::bs,u,g => RimArithmetic.rationalDirection (45-t) u b
      fun s v i => strand (t+1) bs v (fun p z j => g (s::p) z (i+j))

def bits (w : Path) : ℕ → ℕ → List Bool
  | _,0 => []
  | t,n+1 => w.dir t :: bits w (t+1) n

theorem strandEq (w : Path) (t n : ℕ) (u : RimArithmetic.Cut) (g : Result) :
    strand t (bits w t n) u g = fixed w t n u g := by
  induction n generalizing t u g with
  | zero => rfl
  | succ n ih => simp only [bits,strand,fixed,ih]

theorem treeSum {A : Type} (X : Finset A) (r n : ℕ) (g : A → RimArithmetic.Branch → ℚ) :
    RimArithmetic.rationalTree r n (fun p => ∑ x ∈ X,g x p) =
      ∑ x ∈ X,RimArithmetic.rationalTree r n (g x) := by
  simp only [treeEqRat false,mul_sum]
  rw [sum_comm]

theorem slotSum {A : Type} (X : Finset A) (h : ℕ) (b : Bool) (u : RimArithmetic.Cut)
    (g : A → RimArithmetic.Sym → RimArithmetic.Cut → ℕ → ℚ) :
    RimArithmetic.rationalDirection h u b (fun s v i => ∑ x ∈ X,g x s v i) =
      ∑ x ∈ X,RimArithmetic.rationalDirection h u b (g x) := by
  have hcut : cut (fun b => if b then u.2 else u.1)=u := rfl
  rw [←hcut]
  simp only [directedRat,mul_sum]
  rw [sum_comm]

theorem pooled (t n : ℕ) (u : RimArithmetic.Cut) (g : Result) :
    RimArithmetic.rationalSlots (heights t n) u g =
      ∑ ys ∈ Seam.Tree.words n,strand t ys u g := by
  induction n generalizing t u g with
  | zero => simp [RimArithmetic.rationalSlots,heights,Seam.Tree.words,strand]
  | succ n ih =>
    rw [heights,RimArithmetic.rationalSlots,Seam.Tree.words,Seam.Tree.extend,
      sum_union (Seam.Tree.distinct _ _),sum_map,sum_map]
    have h (b : Bool) : RimArithmetic.rationalDirection (45-t) u b
        (fun s v i => RimArithmetic.rationalSlots (heights (t+1) n) v (fun p z j => g (s::p) z (i+j))) =
        ∑ ys ∈ Seam.Tree.words n,strand t (branch b ys) u g := by
      simp only [branchApply,strand,ih]
      exact slotSum _ _ _ _ (fun ys s v i => strand (t+1) ys v (fun p z j => g (s::p) z (i+j)))
    exact congrArg₂ (·+·) (h false) (h true)

theorem pooledPhysical (t n : ℕ) (lo : 36 ≤ t) (hi : t+n ≤ 44) (U : Rim.Span)
    (w : List Bool → Path) (cover : ∀ ys ∈ Seam.Tree.words n,bits (w ys) t n=ys)
    (g : Result) :
    RimArithmetic.rationalSlots (heights t n) (cut U) g =
      ∑ ys ∈ Seam.Tree.words n,∑ D ∈ (stack (w ys) t n).powerset,(-1:ℚ)^D.card *
        read (w ys) t g (Rim.compile (w ys) (Rim.decode D) t n U) := by
  rw [pooled]
  apply sum_congr rfl
  intro ys hy
  have p := strandEq (w ys) t n (cut U) g
  rw [cover ys hy] at p
  exact p.trans (fixedEq (w ys) t n lo hi U g)
end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


local instance poolNormProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J : Type}

def guardMoment (w : Path) (ranks : Ranks J) (B : Finset Probe)
    (U : Rim.Span) (n k : ℕ) :=
  ((base w ranks B:ℚ)/1020)^n * (((Rim.five ranks w U B:ℚ)/1020)/256)^k

theorem guardAverage (target : PhysicalRanks.Column → Path)
    (rho : PhysicalRanks.Column → Ranks J)
    (a : ∀ c,(target c).dir 44=c.1)
    (b : ∀ c,(target c).dir 45=c.2.1)
    (goal : ∀ c,(rho c).last=PhysicalRanks.word c.2.2.1)
    (hc : ∀ c d,(rho c).column d=PhysicalRanks.word d.2.2.1)
    (U : Rim.Span) (n k : ℕ) (size : n+k ≤ 78) :
    (∑ c,∑ B ∈ guardSet.powerset,(-1:ℚ)^B.card *
      guardMoment (target c) (rho c) B U n k)/1020 =
    RimArithmetic.normalized 1020 RimArithmetic.guards (cut U) n k := by
  have iden : (1020:ℚ)^79 = 1020^(78-n-k)*1020^n*1020^k*1020 := by
    rw [←pow_add,←pow_add,←pow_succ,show 78-n-k+n+k+1=79 by omega]
  have e : cut U=cutOf U := rfl
  rw [RimArithmetic.normalized,e,RimArithmetic.guards_eq_sieve,
    ←guardTotal target rho a b goal hc U n k]
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_sum,Int.cast_neg,Int.cast_one,
    Nat.cast_ofNat,guardValue,Int.cast_natCast]
  rw [iden,sum_mul,sum_div,sum_div]
  apply sum_congr rfl
  intro c _
  rw [sum_mul,sum_div,sum_div]
  apply sum_congr rfl
  intro B _
  simp only [guardMoment,div_pow]
  field_simp
end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


local instance poolSilentProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J : Type} (rho : Ranks J) (w : Path) (d : Rim.Draw J)
variable {B : Finset Probe} {t u : ℕ} {L : List Rim.Label}

def safe (B : Finset Probe) (t : ℕ) (L : List Rim.Label) (u : ℕ) :=
  ∀ q ∈ Rim.tags B t L, ¬(required q ∧ Rim.respondAt rho w d u q)

def quietTotal (B : Finset Probe) (t : ℕ) (L : List Rim.Label) :=
  ∑ u ∈ Icc t 44,if safe rho w d B t L u then 2^(43-u) else (0:ℕ)

theorem safeEarly (guard : ∀ q ∈ B,∀ i,Rim.future i q)
    (h : u < t) (hi : u < 44) : safe rho w d B t L u := by
  intro q hq m
  have z := Rim.tagDate guard L t q hq
  cases q with
  | early | cover => exact False.elim m.1
  | last i => exact hi.not_ge m.2.1
  | later s ys =>
    change t ≤ s at z
    have k : s ≤ u := m.2.1
    omega

theorem safeSplit (lo : 36 ≤ t) (hi : t < 44) (p : Rim.Label) :
    safe rho w d B t (p::L) u ↔
      (p.1=false ∨ ¬(t ≤ u ∧ (u=t ∨ rho.goal t ≤ rho.helper d.2 t))) ∧
        safe rho w d B (t+1) L u := by
  rw [safe,Rim.tags,forall_mem_union]
  refine and_congr ?_ Iff.rfl
  cases k : p.1 <;> simp [Rim.badge,required,Rim.respondAt,lo,hi]

theorem quietStep (guard : ∀ q ∈ B,∀ i,Rim.future i q)
    (lo : 36 ≤ t) (hi : t < 44) (p : Rim.Label) :
    quietTotal rho w d B t (p::L) =
      (if p.1 then 0 else 2^(43-t)) +
        if p.1 && decide (rho.goal t ≤ rho.helper d.2 t) then 0
        else quietTotal rho w d B (t+1) L := by
  have z : Icc t 44=insert t (Icc (t+1) 44) := by
    ext i
    simp only [mem_Icc,mem_insert]
    omega
  rw [quietTotal,z,sum_insert (by simp)]
  apply congrArg₂ (·+·)
  · have h := safeEarly rho w d (L:=L) guard (Nat.lt_succ_self t) hi
    cases k : p.1 <;> simp [safeSplit rho w d lo hi,k,h]
  have aux (P : Prop) [Decidable P] (f : ℕ → ℕ) :
      (if P then 0 else ∑ i ∈ Icc (t+1) 44,f i) = ∑ i ∈ Icc (t+1) 44,if P then 0 else f i := by
    rw [sum_ite_irrel,sum_const_zero]
  rw [quietTotal,aux]
  apply sum_congr rfl
  intro i h
  have m : t < i := (mem_Icc.mp h).1
  cases k : p.1 <;> by_cases y : rho.goal t ≤ rho.helper d.2 t <;>
    simp [safeSplit rho w d lo hi,k,y,m.le,m.ne']
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
