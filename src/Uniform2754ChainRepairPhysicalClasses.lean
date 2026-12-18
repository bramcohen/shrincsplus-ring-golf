import Uniform2754ChainRepairGapTrimQuote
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


namespace Forest.Physical
open Return.OrbitBill

def span (j : ℕ) := min 11 (45-j)
theorem span_le (j : ℕ) : span j ≤ 11 := min_le_left ..

def piece (k : Fin 3) (n j : ℕ) (m : Fin 9) :=
  occurrenceCost (completeClass j (span j) (span_le j) m) k n

theorem closed {j : ℕ} (late : 34 ≤ j) :
    occurrenceCost (partialAt j (span j)) k n = 0 := by
  have no (b : Bucket n) (x : Ticket) : ¬partialAt j (span j) k n b x := by
    intro t
    apply t.2
    rw [span,min_eq_right (by omega : 45-j ≤ 11)]
    exact fullHorizon k b x t.1
  simp [occurrenceCost,Masks.ind,no,avgConst]

theorem partition (k : Fin 3) (n j : ℕ) :
    occurrenceCost (deepAt j) k n =
    (∑ m,piece k n j m) + if j<34 then occurrenceCost (partialAt j 11) k n else 0 := by
  rw [exactClasses k n j (span j) (span_le j)]
  change (∑ m,piece k n j m) + _ = _
  congr 1
  split
  · rw [span,min_eq_left (by omega : 11 ≤ 45-j)]
  exact closed (by omega)

theorem noTriple {j : ℕ} (lo : 3≤n) (hi : j<44) (first : 1 < Return.floor k j) :
    piece k n j 0 ≤ 0 := by
  rw [piece,Return.OrbitBill.three]
  exact Return.unused k j lo hi (span_le j) (by unfold span;omega) first

theorem settle (e : ℕ) (p : ℕ → Fin 9 → ℚ) (gap : ℕ → ℚ)
    (cover : ∀ j,26≤j → j<44 → ∀ m,piece k (e+1) j m ≤ p j m)
    (openGap : ∀ j,26≤j → j<34 → occurrenceCost (partialAt j 11) k (e+1) ≤ gap j)
    (total : endpointWeight k e * lastPart (fun j => (∑ m,p j m) + if j<34 then gap j else 0) ≤
      (allocation k.val (e+1)).late/(2:ℚ)^20) : EndpointQuote k e := by
  refine payLate k e _ ?_ total
  intro j lo hi
  rw [partition]
  refine add_le_add (sum_le_sum fun m _ => cover _ lo hi m) ?_
  split
  · exact openGap j lo (by omega)
  exact le_rfl

#print axioms settle
end Forest.Physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

