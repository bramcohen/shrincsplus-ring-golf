import Uniform2754HighSourceFactor
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 25000
variable (k : Fin 3) {n i h : ℕ} (x : Ticket)

def multiplier (i : ℕ) (m : Mode i) : ℚ :=
  if m=some none then 2 else if m=none then 1 else baseFee (i+1) (time m) * priorFee (gap m)

def singleFee (i : ℕ) (m : Mode i) := multiplier i m * (degreeScale k.val (i+1)/2048)

theorem classFee (hn : 0<n) (hi : i<44) (M : Fin n → Mode i) (a : Fin n) :
    (classification k x hn hi M).fee a = singleFee k i (M a) := by
  simp [Incoming.fee,Incoming.rate,baseRate,classification,singleFee,multiplier]

def singleMass (i : ℕ) := ∑ m : Mode i, probability (track k x i m)
def singleMarked (i : ℕ) := ∑ m : Mode i, probability (track k x i m)*singleFee k i m

def onePattern (n i : ℕ) (u : Pattern) :=
  n.descFactorial u.degree * singleMass k x i^(n-u.degree) *
    singleMarked k x i^u.degree * sizeFactor u.route.length * (1/2:ℚ)^u.bits

theorem sumStates (hn : 0<n) (hi : i<44) (hh : h≤11) :
    (∑ M : Fin n → Mode i, (classification k x hn hi M).bill hh) =
      ∑ u ∈ (menu k n i h hh x).image code, onePattern k x n i u := by
  simp only [Incoming.bill,historyProb]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  unfold onePattern singleMass singleMarked
  rw [←mixMoment n u.degree (fun m => probability (track k x i m)) (singleFee k i),sum_mul,sum_mul]
  apply sum_congr rfl
  intro M _
  have z : (classification k x hn hi M).fee = fun a => singleFee k i (M a) :=
    funext (classFee k x hn hi M)
  rw [z]
  ring

def collapsed (n i : ℕ) (hh : h≤11) := Load.unitCap k *
  avg (fun y => ∑ u ∈ (menu k n i h hh y).image code, onePattern k y n i u)

theorem collapseStage (hn : 0<n) (hi : i<44) (hh : h≤11) :
    stage k hn hi hh = collapsed k n i hh := by
  simp only [stage,collapsed,sumStates]

theorem collapsedBound (hn : 0<n) (hi : i<44) (hh : h≤11) (last : i+h≤44) :
    occurrenceCost (whole i h) k n ≤ collapsed k n i hh :=
  (completeStage k hn hi hh last).trans_eq (collapseStage k hn hi hh)
#print axioms collapsedBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
