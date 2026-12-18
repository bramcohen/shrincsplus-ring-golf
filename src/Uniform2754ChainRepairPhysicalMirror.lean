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
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account
open Paired Wide.Repair.Hybrid
variable {u : Visit} {x y : Contacts.Path}

theorem mirrorVisit (u : Visit) (sx : same44 x y) (sw : same44 a w) :
    u.holds x a ↔ u.holds y w := by
  have low := u.early
  have sm := u.small
  unfold Visit.holds kept inGroup
  rw [sw.frame (by omega : u.block+u.slot.val<44),
      sx.1 (u.block+u.slot.val+1+u.grade) (by omega),
      sx.1 (u.block+u.slot.val+1+(u.grade+1)) (by omega)]

theorem mirrorLive (low : s≤36) (sx : same44 x y) (sw : same44 a w) :
    live x a s = live y w s := by
  unfold live Reentry.slot
  rw [same44.events (by omega) sx sw]

theorem mirrorReads {c : Account} {ys : List Act} (ok : program s c ys)
    (sx : same44 x y) (sw : same44 a w) : reads x a s ys → reads y w s ys := by
  induction ys generalizing s c with
  | nil => exact id
  | cons e es ih =>
    obtain ⟨stop,_,next⟩ := ok
    rintro ⟨p,q⟩
    refine ⟨?_,ih next q⟩
    cases e with
    | idle => trivial
    | ticket v b => exact (mirrorVisit v sx sw).mp p
    | direct r b => exact (same44.models (by omega : s≤40) sx sw).mp p

theorem mirrorStage {c : Fin n → Account} {ys : Fin n → List Act}
    {x y : Fin n → Contacts.Path} (st : staged a s c x ys)
    (sx : ∀ i,same44 (x i) (y i)) (sw : same44 a w) : staged w s c y ys := by
  intro i
  obtain ⟨ok,p,q⟩ := st i
  exact ⟨ok,mirrorReads ok (sx i) sw p,q.trans (mirrorLive le_rfl (sx i) sw)⟩

#print axioms mirrorStage
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

