import Uniform2754ChainPrefixProofOpenOwnerBound
import Uniform2754ChainPrefixProofOpenReturns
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


namespace SheetMass
variable {S : Finset Spot}

variable {X : Type} [DecidableEq X]



variable {j : ℕ} {xs : Demand n} {H : Family n}
theorem prefixVisible (v : LateCount.Full.Population k n j x) (a : Fin n) :
    Exposed k (j+1) (v.H a) := by
  rcases mem_union.mp (v.all a) with h|h
  · rcases mem_union.mp h with m|m
    · exact (v.stable a m).later (v.valid a m).2.1
    rw [v.untouched a m]
    intro t _ w y d hy
    unfold Event.owner at *
    simpa only [Wide.owner] using hy
  exact v.stay a h

theorem exposeLast (l : j < 34) (early : ∀ z ∈ xs, z.i<11)
    (vis : ∀ a, Exposed k (j+1) (H a)) (a : Fin n) :
    Exposed k (j+1+(latest xs a).i) (markedHistory H xs k r j a) := by
  refine ((vis a).later (Nat.le_add_right _ _)).both ?_
  intro v hv m x z h b hb e
  have u : a∈names xs := (nameMembership xs a).mpr (e ▸ owns hb)
  have t := (latestSpec xs u).2.2 b hb e
  have hi := early b hb
  unfold matchesAt
  rw [Wide.start k x v z (by omega) (by omega)]
  exact h b hb e

def markRate (z : Cover.Mark (Fin n)) : ℚ := 1/2^(11-z.i)
theorem priorRate (f : FrameOf) (g : ℤ) (l : j < 34) (early : ∀ z ∈ xs, z.i<11)
    (vis : ∀ a, Exposed k (j+1) (H a)) (a : Fin n) (ha : a∈names xs)
    (z : Spot) (hz : j+12+z.1≤46) :
    rateTest f k (j+12) g (markedHistory H xs k r j) a z (markRate (latest xs a)) := by
  have hi := early _ (latestSpec xs ha).1
  have h := exposedRate (f:=f) (g:=g) (t:=j+12) (z:=z)
    (exposeLast (r:=r) l early vis a) (by omega) hz
  refine le_trans h (mul_le_mul_of_nonneg_left ?_ (probNN _))
  unfold markRate
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (by omega))

#print axioms priorRate
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
