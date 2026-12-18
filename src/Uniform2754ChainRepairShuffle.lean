import Uniform2754ChainRepairPopulation
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
abbrev Pair := Bool × Bool
def swapEnds (x : Tape) (b : Pair) : Tape :=
  fun i => if i.val=1 then b.1 else if i.val=0 then b.2 else x i

def taps (x : Tape) : Pair := (x 1,x 0)

theorem taps_swap (x : Tape) (b : Pair) : taps (swapEnds x b)=b := rfl

theorem swap_swap (x : Tape) (b : Pair) : swapEnds (swapEnds x b) (taps x)=x := by
  funext i
  by_cases h : i.val=1
  · have j : i=1 := Fin.ext h
    subst i; rfl
  by_cases e : i.val=0
  · have j : i=0 := Fin.ext e
    subst i; rfl
  simp only [swapEnds,if_neg h,if_neg e]

theorem swapBit (x : Tape) (b : Pair) (h : s<44) : bitAt (swapEnds x b) s=bitAt x s := by
  simp only [bitAt,swapEnds,if_neg (by omega : ¬45-s=1),if_neg (by omega : ¬45-s=0)]

theorem swapSite (x : Tape) (b : Pair) (y : Site) (h : s≤44) :
    motion (swapEnds x b) y s = motion x y s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [motion,motion,swapBit _ _ (by omega),ih (by omega)]

theorem swapBack (x : Tape) (b : Pair) (y : Site) (h : B≤44) :
    backward (swapEnds x b) B y = backward x B y := by
  apply (travel x B).1
  change motion x _ B=motion x _ B
  rw [←swapSite x b (backward _ _ _) h]
  exact (right _ _ _).trans (right _ _ _).symm

def rotate (x : Seed) (b : Pair) : Seed := (x.1,swapEnds x.2 b)
theorem twice (x : Seed) (b : Pair) : rotate (rotate x b) (taps x.2)=x :=
  Prod.ext rfl (swap_swap x.2 b)

def stable (S : Finset Seed) := ∀ x∈S,∀ b,rotate x b ∈ S

theorem mapPool {Y : Type} [Fintype Y] (P : Prop) [Decidable P] (f : Y → Prop) [DecidablePred f]
    (g : Y → Y) (h : ∀ y,f y → f (g y)) :
    ∀ y∈(if P then univ else univ.filter f),g y ∈ (if P then univ else univ.filter f) := by
  split
  · exact fun _ _ => mem_univ _
  · exact fun _ m => mem_filter.mpr ⟨mem_univ _,h _ (mem_filter.mp m).2⟩

theorem poolStable (U : Finset (Fin n)) (i : Fin n) (h : B≤44) : stable (pool B U i) := by
  intro x m b
  exact mapPool (i∈U) (fun y : Seed => y.1=backward y.2 B (siteAt 0)) (fun y => rotate y b)
    (fun y e => e.trans (swapBack y.2 b (siteAt 0) h).symm) x m
#print axioms poolStable
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

