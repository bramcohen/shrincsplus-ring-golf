import Uniform2754HighSourceOrderedEventOrdSourcePriorFlag
import Uniform2754HighSourceOrderedEventOrdSourceChargeScale
import Uniform2754HighSourceOrderedEventOrdSourceHistoryCode

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

theorem hit_scale {u : Fin 3} {r : Ticket} {j d x n G : ℕ} {w : Bits G}
    (hw : targetBits u r j G = w) (hd : d ≤ 6) (hx : x ≤ 64) (hn : n ≤ 10)
    (b : Bool) (free : Bool)
    (K : Ticket → Prop) (hs : ∀ s, K s → occupied u r j (d,x) s)
    (h : Charges u r K (j+1+d+n) (1/2^(n+1)) ∨
      ((∃ y, occupied u r j (d,x) y ∧ ¬quiet u r (j+1+d) (j+1+d+n) y) ∧
        Charges u r K (j+1+d+n) (2/2^(n+1)))) :
    probability (fun s => K s ∧ offEvent u r (j+1+d+n) b s) ≤
      probability K * ((historyRate (recorded d x G w) (d+n) free b : ℚ)/2^48) := by
  let a := recorded d x G w
  by_cases he : ∃ s, K s ∧ offEvent u r (j+1+d+n) b s
  · obtain ⟨s,hk,hb⟩ := he
    have hp := positive_units a n hn b (contact_allowed hw (hs s hk) hb)
    change a.units (d+n) b = _ at hp
    rcases h with hh|⟨⟨y,hy,hq⟩,hh⟩
    · apply charge_scale n (by omega) 1 _ b (by simpa only [Nat.cast_one] using hh)
      rw [one_mul,←hp]
      exact history_first a _ (by change d+n ≤ d+10; omega) free b
    apply charge_scale n (by omega) 2 _ b (by simpa only [Nat.cast_ofNat] using hh)
    rw [←hp]
    exact history_again a _ (by change d+n ≤ d+10; omega) free b (prior_flag hw hy hd hx hn hq)
  rw [prob_zero _ (not_exists.mp he)]
  exact mul_nonneg (probNN _) (by positivity)

#print axioms hit_scale
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
