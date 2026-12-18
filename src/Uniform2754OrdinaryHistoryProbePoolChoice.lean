import Uniform2754OrdinaryHistoryProbePoolBranch
import Uniform2754HighSourceRollingMenu
import Uniform2754RimArithmeticDefNormalize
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
#print axioms treeEqRat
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
#print axioms directedRat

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
#print axioms choose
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
#print axioms directedSlot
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
#print axioms allTests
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
#print axioms compiledStep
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
#print axioms fixedEq
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
