import Alias29External
namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
variable {K Msg D : Type} [Fintype K] [Fintype Msg] [DecidableEq Msg]
    (ν : Law K) (g : K → Game D) (adv : K → Adv Salt Msg D) (q L : ℕ) (w : Row)
local notation "U" => (fun k => sample (g k) (adv k) q L w)
abbrev Space := Σ k, ((U) k).I
local notation "I" => Space g adv q L w
def law := jointLaw ν (fun k => ((U) k).law)
def counts : FactorialCount (law ν g adv q L w) q :=
  jointLaw.count ν (fun k => ((U) k).law) (fun k =>
    tapeCount (2^26) (g k).acc (g k).dist (g k).oth (adv k) q L w.cap)

def trial : Trial I q where
  tape := {
    toLaw := law ν g adv q L w
    mx := fun i => xrate (g i.1) (adv i.1) q L w i.2
    low := fun i => (rates _ _).1
    hi := fun i => (rates _ _).2.1 }
  light := fun _ => 0
  extra := fun _ => 0
  weak := fun _ => 0
  dead := fun _ => 0
  weakMean := by rw [RootGame.const]; decide +kernel
  deadMean := by rw [RootGame.const]; decide +kernel
  count := (counts ν g adv q L w).terminal
  earlyScore := fun i =>
    let t := ((U) i.1).out i.2
    flag (g i.1) q t.1 t.2.1 t.2.2.core.early.length

local notation "t" => trial ν g adv q L w



end
end Short2755.Primary.RootGame.Alias29.External
