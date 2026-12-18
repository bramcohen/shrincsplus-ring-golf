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
#print axioms shootPack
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
#print axioms graftMember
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
#print axioms graftPaths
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
#print axioms treeEq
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
#print axioms directed
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
