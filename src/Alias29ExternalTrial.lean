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

def bill := (law ν g adv q L w).ev (fun i => onTape (g i.1) (adv i.1) q L w i.2)
local notation "t" => trial ν g adv q L w

theorem pay_trial :
    bill ν g adv q L w ≤ (t).tape.cost q + (t).tape.ev (terminalCost (t).count.n w (t).earlyScore) := by
  unfold Tape.cost
  rw [←RootGame.add]
  apply RootGame.mono
  intro i
  let z := ((U) i.1).out i.2
  have b := rates (g i.1) (z.1++z.2.1)
  exact add_le_add (split_at q b.1 b.2.1) le_rfl

def risk :=
  ∑ k, ENNReal.ofReal (ν.wt k:ℝ) * Pr[detBad (g k).covered | detGame (config (g k)) (adv k) q L]

theorem risk_le : risk ν g adv q L ≤ ENNReal.ofReal (bill ν g adv q L w:ℝ) := by
  rw [bill,law,jointLaw.ev,Law.ev,Rat.cast_sum]
  have nn (k : K) : 0 ≤ ((U) k).law.ev (onTape (g k) (adv k) q L w) := by
    refine sum_nonneg fun i _ => mul_nonneg (((U) k).law.pos i) ?_
    let z := ((U) k).out i
    have b := rates (g k) (z.1++z.2.1)
    have lo := b.1
    have hi := b.2.1
    have p : 0 ≤ floorQ := by decide +kernel
    exact add_nonneg (sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith)))
      (leaveNN _ _ _ _ _ _)
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => Rat.cast_nonneg.mpr (mul_nonneg (ν.pos k) (nn k)))]
  apply sum_le_sum
  intro k _
  rw [Rat.cast_mul,ENNReal.ofReal_mul (Rat.cast_nonneg.mpr (ν.pos k))]
  exact mul_le_mul' le_rfl (pay _ _ _ _ w)
#print axioms pay_trial
#print axioms risk_le
end
end Short2755.Primary.RootGame.Alias29.External
