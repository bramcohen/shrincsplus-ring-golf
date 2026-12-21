import Uniform2754OrderedRunCost
import Uniform2754OrderedRowPermutation
import Uniform2754OrderedSameSlots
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

namespace CensusSum
open SameSlots
variable {shape : List Tile} (f h : Fin shape.length ↪ Fin n)
    (same : univ.image f = univ.image h) (last : Fin shape.length)
    (st : Fin n → Status) (j lag : ℕ)

include same in
theorem sameChoice (b : Fin n) :
    assigned h st j lag (SameSlots.move f h b) = assigned f st j lag b := by
  by_cases hit : b∈univ.image f
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hit
    rw [SameSlots.atSlot,assigned,assigned,roleImage,roleImage]
    rfl
  have no (m : Fin shape.length ↪ Fin n) (outside : b∉univ.image m) :
      role m b=none :=
    dif_neg fun ⟨i,hi⟩ => outside (mem_image.mpr ⟨i,mem_univ _,hi⟩)
  rw [SameSlots.offSlot f h hit,assigned,assigned,no f hit,no h (by rwa [←same])]

include same in
theorem sameRun (g : ℕ) (T : Table) :
    run n (combined (assigned f st j lag) (f last) j s g) T =
    run n (combined (assigned h st j lag) (h last) j s g) T := by
  conv_rhs => rw [←permute (SameSlots.exchange f h same)]
  congr 1
  funext b l
  have eq : SameSlots.move f h b = h last ↔ b=f last := by
    rw [←SameSlots.atSlot f h last]
    exact (SameSlots.exchange f h same).injective.eq_iff
  simp only [Function.comp_apply,combined,average,markedRow,SameSlots.exchange,Equiv.coe_fn_mk,
    sameChoice f h same st j lag,eq]

#print axioms sameRun
end CensusSum
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
