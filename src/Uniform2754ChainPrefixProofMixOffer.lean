import Uniform2754ChainPrefixProofPooledCore
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.PooledRows
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

def mixOffer (k : Fin 3) (i : Fin 28) :=
  let v : List ℕ := match k.val with
    | 0 => [0, 0, 114, 3619, 9696, 21695, 69952, 261256, 811943, 2136445, 4904152, 9789495, 17112151, 25329766, 35410105, 44726049, 51437749, 54273967, 52889884, 50610519, 43295567, 34703262, 26290714, 19075278, 13060763, 10235144, 6578031, 6360946]
    | 1 => [0, 0, 19, 314, 4035, 27661, 77736, 167181, 205016, 385715, 893191, 1635407, 2494374, 3552724, 5323235, 7288949, 9180646, 10681261, 11481985, 11539009, 10812232, 9496675, 8113980, 7586366, 5861348, 5376459, 4747976, 4087364]
    | 2 => [0, 0, 13, 18, 80, 512, 2449, 8552, 24724, 61931, 130640, 250607, 413766, 619212, 896889, 1200628, 1475220, 1686537, 1792263, 1800974, 1855382, 1649780, 1403281, 1197225, 924026, 686790, 487470, 342148]
    | _ => []
  v[i.val]?.getD 0

theorem sumMixOffer :
    (∑ k, ∑ i, mixOffer k i) = 649330237 := by decide +kernel

theorem withinMixed (h : ∀ k (i : Fin 28), 3 ≤ i.val+1 →
    (∑ p, charge k i p) ≤ mixOffer k i) :
    Edge.late * 10^6 ≤ batchedTargets.late :=
  fit mixOffer (by rw [sumMixOffer];decide) h

#print axioms withinMixed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.PooledRows
