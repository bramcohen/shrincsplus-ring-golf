import Uniform2754ChainWarmProofTrace
import Uniform2754ChainWarmProofRound
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward

def initialMark (l : ℕ) : Marked := ⟨⟨l,0,0,0⟩,0,0,0⟩

def seedMass (u q l : ℕ) := q.choose l * (u-1)^(q-l)

def seedTable (u q scale : ℕ) (K : PolicyRow) : SumAt Row := fun c =>
  ∑ l ∈ range (q+1), if l = 0 then 0 else
    if K 7 (initialMark l) then (seedMass u q l:ℚ) / u^q * c (.inl (initialMark l))
    else (up (seedMass u q l) (u^q) scale:ℚ) / scale * c (.inr l)

theorem seedRound {u q scale : ℕ} (K : PolicyRow) (hu : 0 < u) (hs : 0 < scale) :
    Below q (seed u q K) (seedTable u q scale K) := by
  intro c nn
  unfold seed rootMix seedTable
  rw [Finset.sum_div]
  apply sum_le_sum
  intro l hl
  by_cases z : l = 0
  · simp [z]
  simp only [if_neg z]
  change (q.choose l : ℚ) * (((u-1 : ℕ):ℚ)^(q-l) * c (chooseRow K 7 (initialMark l))) / (u:ℚ)^q ≤ _
  rw [←mul_assoc,←Nat.cast_pow,←Nat.cast_mul,←Nat.cast_pow]
  change ((seedMass u q l:ℚ) * c (chooseRow K 7 (initialMark l))) / ((u^q:ℕ):ℚ) ≤ _
  rw [mul_div_right_comm]
  unfold chooseRow
  split
  · simp only [Nat.cast_pow,le_refl]
  exact mul_le_mul_of_nonneg_right (upTight _ (by positivity) hs).1 (nn (.inr l) trivial)

#print axioms seedRound

theorem Below.plus {q : ℕ} {a b c d : SumAt Row} (x : Below q a b) (y : Below q c d) :
    Below q (a+c) (b+d) :=
  fun g nn => add_le_add (x g nn) (y g nn)

theorem Below.trans {q : ℕ} {a b c : SumAt Row} (x : Below q a b) (y : Below q b c) :
    Below q a c :=
  fun g nn => (x g nn).trans (y g nn)

theorem parallel {u k q p : ℕ} {A : PairCharges} {K : PolicyRow}
    {a b c d : SumAt Row}
    (x : Below q (push u k q A K p a) b)
    (y : Below q (push u k q A K p c) d) :
    Below q (push u k q A K p (a+c)) (b+d) := x.plus y

#print axioms parallel
