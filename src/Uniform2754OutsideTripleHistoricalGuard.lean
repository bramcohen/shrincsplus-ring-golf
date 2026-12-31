import Alias29ContactsGuardOnly
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Contacts PhysicalRanks Batch _root_.Short2755.Primary.RootGame.Alias29.Event
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 10500

def guardEvent : Occurrence := fun k _ a r => Guard (Event.terminal k ∘ a) (Event.terminal k r)

theorem pureGuard (k : Fin 3) (n : ℕ) :
    occurrenceCost guardEvent k n ≤ Load.unitCap k * guardOnly n := by
  have point (xs : Bucket n) (r : Ticket) :
      Masks.ind (guardEvent k n xs r) ≤ tailMajor k n (fun i => pack k (xs i)) (pack k r) := by
    rw [guardEvent,show Event.terminal k ∘ xs = fun i => out (pack k (xs i)).1.val (pack k (xs i)).2.1 from
      funext fun i => pack_end k (xs i),pack_end]
    exact le_rfl
  have a := (Event.monoMean (fun xs => Event.monoMean (point xs))).trans
    ((Event.transfer (q:=n) (pack k) (tailMajor k n)).le.trans (tailBound k n))
  exact (avgTimes (Load.unitCap k) (fun xs : Bucket n =>
    avg (fun r : Ticket => Masks.ind (guardEvent k n xs r)))).le.trans
     (mul_le_mul_of_nonneg_left a (Load.capPos k))

#print axioms pureGuard
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

-- rss41003
