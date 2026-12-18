import Alias29CostTight
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 65000
-- Candidate literals only. The changed values still require recurrence certificates.
def earlyLiteral (k i : ℕ) : ℕ × ℕ :=
  match k,i with
  | 0,16 => (297079842421892157237381704789079192213737890,143898792450566852671326162957932994899284765)
  | 0,17 => (7691718138667150050936626922466781819855915949,3935320997691391950059137393202380380646931574)
  | 1,16 => (8546140991107371276117956783132073992430394874046,3820108662950238355334640601520685649361852262139)
  | 1,17 => (441119898650152398807651885794637924644231469661791,208682307327778691742915151779043277378757558811584)
  | 2,16 => (286656345982393742489685386212945097655536870949214740,120389976731723655905796139430682366365426659562634786)
  | 2,17 => (29544752943566450815610886412308801510648610055048804371,13177509177772523896966625011461989371055405605665311713)
  | _,_ => literal k i
def earlyPrice (m : Bool) : Rates := fun k i =>
  let x := earlyLiteral k.val i.val
  Load.unitCap k * (dyad (if m then x.1 else x.2) / (Event.width k:ℚ)^(i.val+1))

theorem earlyMean : tableCost (earlyPrice true) ≤ tableCost (literalPrice true) := by
  decide +kernel
theorem earlyGain : 409/10^6 ≤ tableCost (literalPrice false) - tableCost (earlyPrice false) := by
  decide +kernel
theorem frozenRoom :
    (151/138 : ℚ) * (tableCost (earlyPrice false)*10^6 + 1 + 2/10^10)
    + 2706 + 3631 + 1676 + 86 + 184 + 99998/10^10 + 47 ≤ 22400 := by
  decide +kernel
#print axioms earlyGain
#print axioms frozenRoom
end
end Short2755.Primary.RootGame.Alias29.Reentry
