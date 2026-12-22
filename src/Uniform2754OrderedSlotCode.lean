import Uniform2754OrderedAdmission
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

structure Code where
  layout : List Hybrid.Sketch
  groups : List Group

def Code.word (c : Code) : SlotWord := (c.layout,c.groups.flatMap Group.sizes)

def Code.value (c : Code) (s : ℕ) (m : CarrierFinite.Mask) :=
  admissions s m c.layout * (c.groups.map Group.price).prod

def code (g d : ℕ) (b : Bin n) : Code :=
  ⟨b.Y.row.map sketch,(b.Y.sheet g d).map (summarizeStamp b.M)⟩

theorem codeWord (b : Bin n) :
    (code g d b).word = slots (slotKey (stripOf g d z b)) := by
  change (b.Y.row.map sketch,((b.Y.sheet g d).map (summarizeStamp b.M)).flatMap Group.sizes) =
    (b.Y.row.map sketch,stType (splitMarks b.M (b.Y.sheet g d)))
  rw [sizesEq]

theorem codePrice {b : Bin n} (av : b.available g q f d M z) :
    slotFee (slotKey (stripOf g d z b)) = (code g d b).value d b.Y.mask := by
  change b.Y.marks g d b.M / (perm (stType (splitMarks b.M (b.Y.sheet g d))):ℚ) =
    admissions d b.Y.mask (b.Y.row.map sketch) *
    (((b.Y.sheet g d).map (summarizeStamp b.M)).map Group.price).prod
  rw [marks_eq av,mul_div_assoc,priceEq,admissionsEq]

#print axioms codePrice
end Coins.Account.SlotPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
