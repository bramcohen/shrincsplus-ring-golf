import Uniform2754ChainRepairPopulation
import Uniform2754ChainRepairCross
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
end Coins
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


namespace Coins
def same44 (a w : Contacts.Path) :=
  (∀ t,t≤44 → a.site t=w.site t) ∧ (∀ t,t<44 → a.dir t=w.dir t)

theorem sameSeed (x : Seed) (b : Pair) : same44 (play (rotate x b)) (play x) :=
  ⟨fun _ h => swapSite _ _ _ h,fun _ h => swapBit _ _ h⟩

theorem sameGoal (t : Tape) (b : Pair) (h : B≤44) :
    same44 (goal B (swapEnds t b)) (goal B t) := by
  unfold goal
  rw [swapBack _ _ _ h]
  exact ⟨fun _ h => swapSite _ _ _ h,fun _ h => swapBit _ _ h⟩

variable {x y : Contacts.Path}
theorem same44.frame (h : same44 x y) (l : s<44) :
    Reentry.Partial.frame x s=Reentry.Partial.frame y s := by
  rw [Reentry.Partial.frame,Reentry.Partial.frame,Sibling,Sibling,h.1 _ l.le,h.2 _ l]

theorem same44.keeps (l : s≤32) (t : Wide.Ticket) (u : same44 x y) (v : same44 a w) :
    t.keeps s x a ↔ t.keeps s y w := by
  have lt := t.small
  unfold Wide.Ticket.keeps inGroup
  rw [v.frame (by omega : s+t.d.val<44),u.1 (s+t.d.val+1+t.j) (by omega)]

theorem same44.events (l : s<44) (u : same44 x y) (v : same44 a w) :
    Reentry.event x a s=Reentry.event y w s := by
  rw [Reentry.event,Reentry.event,u.1 _ l.le,u.2 _ l,v.1 _ l.le,v.2 _ l]

theorem same44.models {r : Run} (l : s≤40) (u : same44 x y) (v : same44 a w) :
    Models x a s r ↔ Models y w s r := by
  unfold Models slot
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun e => ?_
  rw [same44.events (by omega) u v]

theorem same44.test {A : Finset (Fin n)} {Y : Wide.Repair.Offer (Fin n)}
    {r : Fin n → Run} {i : Fin n} {p q : Seed} (l : s≤32)
    (u : same44 (play p) (play q)) (v : same44 a w) :
    gate a s A Y r i p ↔ gate w s A Y r i q := by
  unfold gate
  simp only [same44.models (by omega : s≤40) u v,same44.keeps l _ u v]

theorem stableGate {S : Fin n → Finset Seed} (h : ∀ i,stable (S i))
    (A : Finset (Fin n)) (Y : Wide.Repair.Offer (Fin n)) (r : Fin n → Run) (l : s≤32)
    (i : Fin n) : stable (sieve S (gate w s A Y r) i) := by
  intro x m b
  obtain ⟨d,e⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨h i _ d b,(same44.test l (sameSeed x b)
    (show same44 w w from ⟨fun _ _ => rfl,fun _ _ => rfl⟩)).mpr e⟩
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
