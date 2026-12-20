import Uniform2754IncompletePrefixTraceBridge
import Uniform2754IncompletePrefixExactTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

namespace Stem.Layout

def TraceBudget (j : Fin 44) (k : Fin 3) (q : ℕ) (M : ℕ → ℚ≥0) :=
  ∀ d ≤ q, ∃ (T : Type) (s : Finset T) (decode : Ticket → Bucket q → T → Fin q → ℕ)
    (charge : Ticket → Bucket q → T → ℚ) (A : ℚ),
    (∀ x y, ∀ a ∈ s, 0 ≤ charge x y a) ∧
    (∀ x y (p : Fin j.val → Stopped.Action q) (r : Fin q → ℕ),
      Stopped.Evidence k x y p r →
        ∃ a ∈ s, decode x y a = r ∧ decodedCost k j x y d r ≤ charge x y a) ∧
    avg (fun x => avg (fun y => ∑ a ∈ s, charge x y a)) ≤ A ∧
    A * rateScale k j ^ d ≤ (M d : ℚ)

theorem TraceBudget.stored {M : ℕ → ℚ≥0} (tab : TraceBudget j k q M)
    (hn : 0 < q) : Stored j k hn M := by
  apply SampleBound.stored
  intro d hd
  obtain ⟨T,s,decode,charge,A,nn,cover,raw,scaled⟩ := tab d hd
  refine ⟨A,le_trans ?_ raw,scaled⟩
  unfold avg
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by positivity)
  refine div_le_div_of_nonneg_right (sum_le_sum fun y _ => ?_) (by positivity)
  exact traceBridge s (decode x y) (charge x y) (nn x y) (cover x y)

end Stem.Layout
namespace Stem

theorem paidOfTraces {D : GapData}
    (data : ∀ j : Fin 44, inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
      SuffixChecks (D j k i) (i.val+1))
    (stored : ∀ j : Fin 44, inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
      Layout.TraceBudget j k (i.val+1) (D j k i).moment)
    (fees : ∀ j : Fin 44, inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
      ∀ s ∈ range (gapLimit (i.val+1) (j.val+1+11)),
        ∃ m ≤ Layout.minAge k (j.val+1), ExactTable (D j k i) m (i.val+1) (s+1)) : Paid D := by
  exact paidOfExact data (fun j hj k i lo => (stored j hj k i lo).stored (Nat.succ_pos i.val)) fees

#print axioms paidOfTraces
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
