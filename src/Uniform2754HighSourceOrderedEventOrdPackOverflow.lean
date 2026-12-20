import Uniform2754HighSourceOrderedEventOrdPackFree
import Uniform2754HighSourceOrderedEventOrdWinTable

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed
namespace PairData

def slot (P : PairData) (d : ℕ) :=
  pairRead P.base P.m P.n P.x P.y P.u P.v d

def total (P : PairData) := (P.x+P.y)^P.m * (P.u+P.v)^P.n

def pay (P : PairData) (F : ℕ → ℚ) :=
  ((∑ i ∈ range 16, (P.slot i : ℚ) * F i) +
    ((P.total : ℚ) - ∑ i ∈ range 16, (P.slot i : ℚ)) * F 16) / P.D^(P.m+P.n)

variable {P : PairData} {k : Fin 3} {a : ℕ} {p : Phase} {S : Res} {w : Days → ℚ}

theorem total_eq (hf : Fits P k a p S w) :
    winFactor k a p S w true 1 ^ P.m * winFactor k a p S w false 1 ^ P.n =
      (P.total : ℚ) / P.D^(P.m+P.n) := by
  have ht : winFactor k a p S w true 1 = ((P.x:ℚ)+P.y)/P.D := by
    rw [add_div,←hf.first,←hf.first_inc]
    ring
  have ha : winFactor k a p S w false 1 = ((P.u:ℚ)+P.v)/P.D := by
    rw [add_div,←hf.second,←hf.second_inc]
    ring
  rw [ht,ha,div_pow,div_pow,div_mul_div_comm,←pow_add,total]
  push_cast
  rfl

#print axioms total_eq
end PairData
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
