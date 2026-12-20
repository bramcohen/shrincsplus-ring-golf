import Uniform2754IncompletePrefixDirect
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

namespace Stem

structure Charges (A : Row (j.val+1)) (k : Fin 3) (q L : ℕ) : Prop where
  explicit : A.explicitForest L = true → ∀ c, 2 ≤ c → c ≤ q →
    ExplicitChecks (j:=j) A k q L c
  area : A.explicitForest L = false → AreaChecks (j:=j) A k q L (Secondary.height (j.val+1) L)

theorem Charges.rows {A : Row (j.val+1)} (checks : Charges (j:=j) A k q L)
    (hj : inRange j) (lo : 4 ≤ q) (hi : q ≤ 28) (pos : 0 < L)
    (served : L ≤ gapLimit q (j.val+1+11)) : PrefixRows (j:=j) A k q L := by
  unfold inRange at hj
  have lim := served.trans (Secondary.bound lo hi (by omega) (by omega))
  refine Forest.prefixRows pos (fun e c low high =>
    (checks.explicit e c low high).indexed (by omega) (by omega)) ?_
  intro e
  exact (checks.area e).cover lo hi (by unfold Secondary.height; omega)
    (by unfold Secondary.height; omega) pos (Secondary.width lim)

theorem paidOfCharges {D : GapData}
    (data : ∀ j : Fin 44, inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
      SuffixChecks (D j k i) (i.val+1))
    (fees : ∀ j : Fin 44, inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
      ∀ s ∈ range (gapLimit (i.val+1) (j.val+1+11)),
        Charges (j:=j) (D j k i) k (i.val+1) (s+1)) : Paid D := by
  apply paidOfPrefixes data
  intro j hj k i lo s hs
  exact (fees j hj k i lo s hs).rows hj lo (by omega) (by omega) (mem_range.mp hs)

#print axioms paidOfCharges
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
