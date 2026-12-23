import Uniform2754CompleteDensity
import Uniform2754ChainRepairPhysicalLedger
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

namespace Coins.Density
open Coins.Account Paired Wide.Repair.Hybrid
variable {n s t : ℕ} {x y : Seed} {a b w : Contacts.Path}

structure Agree (s : ℕ) (a b : Contacts.Path) : Prop where
  site : ∀ t, s ≤ t → a.site t = b.site t
  dir : ∀ t, s ≤ t → a.dir t = b.dir t

theorem agree (hs : s ≤ 36) (h : key s x = key s y) : Agree s (play x) (play y) := by
  have bit (t : ℕ) (ht : s ≤ t) : (play x).dir t = (play y).dir t :=
    congrFun (congrArg Prod.snd h) ⟨45-t,by omega⟩
  refine ⟨?_,bit⟩
  intro t ht
  induction t,ht using Nat.le_induction with
  | base => exact congrArg Prod.fst h
  | succ t l ih => rw [Contacts.Path.follows,Contacts.Path.follows (play y),ih,bit t l]

theorem rotateKey (hs : s ≤ 36) (h : key s x = key s y) (p : Coins.Pair) :
    key s (rotate x p) = key s (rotate y p) := by
  apply Prod.ext
  · change motion (swapEnds x.2 p) x.1 s = motion (swapEnds y.2 p) y.1 s
    rw [swapSite _ _ _ (by omega),swapSite _ _ _ (by omega)]
    exact congrArg Prod.fst h
  funext i
  change swapEnds x.2 p ⟨i.val,_⟩ = swapEnds y.2 p ⟨i.val,_⟩
  have e : x.2 ⟨i.val,by omega⟩ = y.2 ⟨i.val,by omega⟩ := congrFun (congrArg Prod.snd h) i
  simp only [swapEnds,e]

theorem Agree.emits (h : Agree s a b) (ht : s ≤ t) :
    Reentry.event a w t = Reentry.event b w t := by
  rw [Reentry.event,Reentry.event,h.site t ht,h.dir t ht]

theorem Agree.model (h : Agree s a b) (ht : s ≤ t) (r : Run) :
    Models a w t r ↔ Models b w t r := by
  unfold Models
  apply and_congr Iff.rfl
  apply forall_congr'
  intro i
  unfold Reentry.slot
  rw [h.emits (by omega : s ≤ t+i)]

theorem Agree.held (h : Agree s a b) (u : Visit) (hu : s ≤ u.block) :
    u.holds a w ↔ u.holds b w := by
  have g (i j : ℕ) : inGroup a w (u.block+u.slot.val) 8 i j ↔
      inGroup b w (u.block+u.slot.val) 8 i j := by
    unfold inGroup
    rw [h.site (u.block+u.slot.val+1+i) (by omega)]
  simp only [Visit.holds,kept,g]

theorem Agree.reads (h : Agree s a b) {c : Account} {xs : List Act}
    (ht : s ≤ t) (p : program t c xs) :
    Account.reads a w t xs ↔ Account.reads b w t xs := by
  induction xs generalizing t c with
  | nil => simp only [Account.reads]
  | cons x xs ih =>
    rw [program] at p
    rw [Account.reads,Account.reads,ih (by omega : s ≤ t+4) p.2.2]
    refine and_congr ?_ Iff.rfl
    cases x with
    | idle => rfl
    | direct r _ => exact h.model ht r
    | ticket u _ =>
      have e : u.block = t := p.2.1.2.1
      exact h.held u (by omega)

#print axioms Agree.reads
#print axioms rotateKey
end Coins.Density
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
