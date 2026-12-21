import Uniform2754OrderedRollingQuote
import Uniform2754OrderedAssignedPrice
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

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies}
    {x : Fin n → Seed} {b : Bonus n}

namespace Offers
open Reentry.Partial.Ordered
variable {D E : Finset Seed} {P : ℚ} {start lag date rad time : ℕ}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Paired.Forest

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.Survival
variable {A : Finset (Core k)} {j i : ℕ}

variable {G d : ℕ}




open Reentry.Uniform2754.HighSource.Rolling


open Colors CarrierPaid CarrierRolled CarrierAccept


namespace Terms

def Good (L : Terms n) := ∀ i l,0 ≤ L.charge i l

theorem markerNN (i s j δ : ℕ) (l : Lane) : 0 ≤ laneFee i s j δ l := by
  unfold laneFee firstFee feeAt Reentry.Partial.Ordered.reuse
  split_ifs <;> positivity

theorem portionNN (h i : ℕ) (l : Lane) : 0 ≤ portionFee h i l := by
  unfold portionFee
  split
  · exact zero_le_one
  unfold usedRate
  split <;> norm_num

theorem statusNN (j lag r : ℕ) (st : Status) (l : Lane) :
    0 ≤ (statusChoice j lag st).charge r l := by
  cases st with
  | centered => exact portionNN _ _ _
  | pending => change 0 ≤ usedRate (1/2048) l;unfold usedRate;split <;> norm_num
  | released a i rad paid =>
    change 0 ≤ usedRate (releaseRate lag (j+1+lag) (4*a+i+1) rad) l
    unfold usedRate releaseRate
    split <;> positivity

theorem assignedGood {shape : List Tile} (f : Fin shape.length ↪ Fin n)
    (st : Fin n → Status) (j lag : ℕ) (r : Fin n → ℕ) :
    (fees (assigned f st j lag) r).Good := by
  intro b l
  change 0 ≤ (assigned f st j lag b).charge (r b) l
  unfold assigned
  cases role f b with
  | none => exact statusNN j lag (r b) (st b) l
  | some i => exact markerNN j (j+1+lag) (shape.get i).1 (if (shape.get i).2=0 then 9 else 10) l

variable {L : Terms n} (a : Fin n) (i s j : ℕ)

theorem Good.retire (ok : L.Good) : (L.retired a i s j).Good := by
  intro b l
  change 0 ≤ L.markedFees a i s j b l
  unfold markedFees
  split
  · exact markerNN _ _ _ _ _
  exact ok b l

theorem Good.extend (ok : L.Good) (test : Bool → Prop) (fee : Lane → ℚ)
    (nn : ∀ l,0 ≤ fee l) (e : Option (Fin n) ≃ Fin (n+1)) :
    (L.extended a i s j test fee e).Good := by
  intro b l
  change 0 ≤ (e.symm b).elim fee (L.retired a i s (j+1)).charge l
  cases e.symm b with
  | none => exact nn l
  | some u => exact ok.retire a i s (j+1) u l
#print axioms assignedGood
#print axioms Good.extend
end Terms
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
