import Uniform2754OrderedSparseSupply
import Uniform2754OrderedRateBook
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

namespace Coins.Account.SlotPrice
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {n : ℕ}


open Colors CarrierFinite

open Rolling CarrierAccept
variable {s r : ℕ} {a : Fin 4}
variable {g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census}
    {σ : CarrierAccept.Shape} {t : Colors.Strip}

variable {R A D : Finset (Fin n)} {k b l h j fuel : ℕ} {P : Policy}

open CarrierSupply

open Coins.Account.Offers CarrierPaid

def rankIndex (d : ℕ) : Fin 11 := ⟨min (d/4) 10,by omega⟩

def physical (n g q f : ℕ) (M : Policies) (d : ℕ) :=
  sparse (rates g q f d M (rankIndex d)) n

theorem physicalOK (n g q f : ℕ) (M : Policies) (h4 : s%4=0) (hs : s≤36)
    (m : d∈datesFrom s) :
    Supplies (n:=n) g q f d M (physical n g q f M d) := by
  obtain ⟨_,low,part⟩ := datesFromMem h4 hs m
  have eq : 4*(rankIndex d).val=d := by change 4*min (d/4) 10=d;omega
  exact sparseSupplies _ (bind _ eq _ (rowsCover n g q f d M))

def physicalBook (n g q f : ℕ) (M : Policies) (hq : n≤q) (v : Wave.valid q f)
    (h4 : s%4=0) (hs : s≤36) : Book n s :=
  Book.ofSupply (physical n g q f M) hq v
    (fun _ m => physicalOK n g q f M h4 hs m)

#print axioms physicalBook
end Coins.Account.SlotPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
