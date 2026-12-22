import Uniform2754CompleteSideNum
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
namespace Coins.Account.CarrierFinite
open Colors Rolling CarrierSupply CarrierAccept PhysicalRanks Wide.Repair.Hybrid
variable {n g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census} {σ : CarrierAccept.Shape}

def runMenu : Bool → Bool → List Run
  | true, true => [.initial 4]
  | true, false => [.initial 0,.initial 1,.initial 2,.initial 3]
  | false, true => [.joins 0 4,.joins 1 4,.joins 2 4,.joins 3 4]
  | false, false =>
    [.visit 0,.visit 1,.visit 2,.visit 3,.send 0,.send 1,.send 2,.send 3,
     .joins 0 1,.joins 0 2,.joins 0 3,.joins 1 2,.joins 1 3,.joins 2 3]

theorem menuNodup : ∀ c b, (runMenu c b).Nodup := by decide +kernel

def validRun : Run → Bool
  | .dark => true
  | .initial j => decide (j ≤ 4)
  | .joins i j => decide (i < j ∧ j ≤ 4)
  | .visit i | .send i => decide (i < 4)

def allRuns : Finset Run :=
  ((range 5).image Run.initial ∪ (range 4).image Run.visit ∪
      (range 4).image Run.send ∪ ((range 4) ×ˢ (range 5)).image (fun x => Run.joins x.1 x.2)).filter
    (fun r => validRun r = true)

theorem allRuns_eq : allRuns = runList4 := by
  ext r
  rw [allRuns,runList4,mem_filter,mem_filter]
  cases r <;> simp [Run.valid,validRun]

theorem menu_eq (c b : Bool) : (runMenu c b).toFinset =
    (choicesFor c).filter (fun r => (r.atSlot 3).live = b) := by
  rw [choicesFor,←allRuns_eq]
  cases c <;> cases b <;> decide +kernel

#print axioms menu_eq

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
