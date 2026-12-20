import Uniform2754HighSourceOrderedEventOrdSourceCeiling
import Uniform2754HighSourceOrderedEventOrdSourceCode
import Uniform2754HighSourceOrderedEventOrdSourceRadix
import Uniform2754HighSourceOrderedEventOrdPackCensus

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

theorem word_eq (d k t s : ℕ) : Code.word d k t s = total d k s 65536 1 t := by
  rw [Code.word,Raw.acc_sum,total]
  apply sum_congr rfl
  intro i _
  simp only [Code.piece,term,numerator,edges,overlap,offset,one_pow,mul_one,pow_succ]
  ring

theorem cost_eq (w c : ℕ) : Code.cost w c = evaluate 65536 w c (2^96) := by
  rw [Code.cost,Raw.acc_sum,evaluate]
  simp only [Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

theorem sound {d k t : ℕ} (hd : d+t ≤ 18) (hk : k+t ≤ 11)
    {s c u : ℕ} (hv : Code.valid (Code.word d k t s) c u = true) :
    CoversAt d k t c (2^96) (2^48) s u := by
  rw [Code.valid,word_eq,cost_eq,decode hd (small hk d s)] at hv
  simpa only [Bool.or_eq_true,decide_eq_true_eq,CoversAt] using hv

#print axioms sound
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
