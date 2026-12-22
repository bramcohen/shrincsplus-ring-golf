"""Restore the scalar schedules, starts and their common proof templates."""
from pathlib import Path
import json,sys
data=json.loads((Path(sys.argv[1])/'schedules.json').read_text())
def lines(name):
    return ''.join(f'  | {k},{q} => {v}\n' for k,q,v in data[name])
Path('Uniform2754PairedLow.lean').write_text('''import Uniform2754PairedLowRows
import Uniform2754Ledger
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open Contacts Finset Batch Paired Paired.RapidRank _root_.Alias29.PairLite
noncomputable section
set_option maxHeartbeats 25000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 65536

def direct (k q : ℕ) : ℕ :=
  match k,q with
'''+lines('direct')+'''  | _,_ => Capped.proposed k q
theorem directPrice :
    2671387044/10^6 ≤ Ledger2754.charge (smallBill (LowRow.quoted direct)) ∧
    Ledger2754.charge (smallBill (LowRow.quoted direct)) ≤ 2671387045/10^6 := by
  decide +kernel
theorem directBound (h : LowRow.Certified direct) :
    Ledger2754.charge (smallBill pairedRate) ≤ 2671387045/10^6 :=
  (Ledger2754.mono (LowRow.charge h)).trans directPrice.2

def opening (k q : ℕ) : ℕ :=
  match k,q with
'''+lines('opening')+'''  | _,_ => direct k q
theorem openingPrice :
    2631650551/10^6 ≤ Ledger2754.charge (smallBill (LowRow.quoted opening)) ∧
    Ledger2754.charge (smallBill (LowRow.quoted opening)) ≤ 2631650552/10^6 := by
  decide +kernel
theorem openingBound (h : LowRow.Certified opening) :
    Ledger2754.charge (smallBill pairedRate) ≤ 2631650552/10^6 :=
  (Ledger2754.mono (LowRow.charge h)).trans openingPrice.2

def cohort (k q : ℕ) : ℕ :=
  match k,q with
'''+lines('cohort')+'''  | _,_ => direct k q
theorem cohortPrice :
    2511269516/10^6 ≤ Ledger2754.charge (smallBill (LowRow.quoted cohort)) ∧
    Ledger2754.charge (smallBill (LowRow.quoted cohort)) ≤ 2511269517/10^6 := by
  decide +kernel
theorem cohortBound (h : LowRow.Certified cohort) :
    Ledger2754.charge (smallBill pairedRate) ≤ 2511269517/10^6 :=
  (Ledger2754.mono (LowRow.charge h)).trans cohortPrice.2

def target (k q : ℕ) : ℕ :=
  match k,q with
'''+lines('target')+'''  | _,_ => direct k q
theorem targetPrice :
    2509917902/10^6 ≤ Ledger2754.charge (smallBill (LowRow.quoted target)) ∧
    Ledger2754.charge (smallBill (LowRow.quoted target)) ≤ 2509917903/10^6 := by
  decide +kernel
theorem targetBound (h : LowRow.Certified target) :
    Ledger2754.charge (smallBill pairedRate) ≤ 2509917903/10^6 :=
  (Ledger2754.mono (LowRow.charge h)).trans targetPrice.2

def allRows (k q : ℕ) : ℕ :=
  match k,q with
'''+lines('allRows')+'''  | _,_ => direct k q
theorem allRowsPrice :
    2507992338/10^6 ≤ Ledger2754.charge (smallBill (LowRow.quoted allRows)) ∧
    Ledger2754.charge (smallBill (LowRow.quoted allRows)) ≤ 2507992339/10^6 := by
  decide +kernel
theorem allRowsBound (h : LowRow.Certified allRows) :
    Ledger2754.charge (smallBill pairedRate) ≤ 2507992339/10^6 :=
  (Ledger2754.mono (LowRow.charge h)).trans allRowsPrice.2
theorem targetFits (h : LowRow.Certified target) :
    Ledger2754.charge (smallBill pairedRate) ≤ 2510 := by
  linarith only [targetBound h]
theorem directFits (h : LowRow.Certified direct) :
    Ledger2754.charge (smallBill pairedRate) ≤ 2672 := by
  linarith only [directBound h]
#print axioms targetFits
#print axioms directFits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
''')
Path('Uniform2754PairedLowRaisedPrice.lean').write_text('''import Uniform2754PairedLowOpeningEq
import Uniform2754PairedLowMono
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open Contacts Batch Paired _root_.Alias29.PairLite Tape.P1
noncomputable section
set_option maxHeartbeats 25000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 65536

def raised (k q : ℕ) : ℕ :=
  match k,q with
'''+lines('raised')+'''  | _,_ => direct k q
theorem raisedPrice :
    2786815190/10^6 ≤ Ledger2754.charge (smallBill (LowRow.quoted raised)) ∧
    Ledger2754.charge (smallBill (LowRow.quoted raised)) ≤ 2786815191/10^6 := by decide +kernel

def ReplayBound (q : ℕ) := ∃ (D : ℕ) (C : Tape.Rates) (K : Program),
  Below (play K q D 9) C ∧ ∀ k : Fin 3,
    Tape.P1.opening (Event.width k) q D C ≤ raised k.val q * (Event.width k)^q
theorem replayBound {q : ℕ} (h : ReplayBound q) : ReplayAt raised q := by
  obtain ⟨D,C,K,le,p⟩ := h
  refine ⟨D,_,K,rfl,fun k => le_trans ?_ (p k)⟩
  simp only [Tape.P1.opening,jointEq,joinedStepEq]
  exact startMono (stepMono (stepMono le _ _ _ _) _ _ _ _) _ _
def RaisedChecks := ∀ q, 7≤q → q≤28 → ReplayBound q
theorem payRaised (h : RaisedChecks) :
    Ledger2754.charge (smallBill pairedRate) ≤ 2786815191/10^6 :=
  (Ledger2754.mono (LowRow.charge (combine (conclude (fun q a b => replayBound (h q a b))) (by decide +kernel)))).trans raisedPrice.2

theorem raisedWithin300 (h : RaisedChecks) :
    Ledger2754.charge (smallBill pairedRate) - 2510 ≤ 300 := by
  linarith only [payRaised h]
#print axioms raisedPrice
#print axioms payRaised
#print axioms raisedWithin300
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
''')
Path('Uniform2754PairedLowStarts.lean').write_text('''import Uniform2754PairedLowFirst
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open Contacts Batch Paired
noncomputable section
set_option maxHeartbeats 24000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 65536

def startsAt (k q : ℕ) : List ℕ :=
  match k,q with
'''+lines('startsAt')+'''  | _,_ => []

theorem startsFit : ∀ (k : Fin 3) (i : Fin 28),
    PairedHigh.initial (Event.width k) (i.val+1) (startsAt k.val (i.val+1)) ≤
      direct k.val (i.val+1) * (Event.width k)^(i.val+1) := by decide +kernel

def Continuations := ∀ (k : Fin 3) (i : Fin 28), LowRow.Needs k (i.val+1) →
  Covers k (i.val+1) (startsAt k.val (i.val+1))
theorem certified (h : Continuations) : LowRow.Certified direct :=
  extend fun k i b => viaFirst (h k i b) (startsFit k i)
theorem directCost (h : Continuations) :
    Ledger2754.charge (smallBill pairedRate) ≤ 2672 := directFits (certified h)

def Extras := ∀ (k : Fin 3) (i : Fin 28), target k.val (i.val+1) ≠ direct k.val (i.val+1) →
    LowRow.Upper k (i.val+1) (target k.val (i.val+1))
theorem targetCost (h : Continuations) (a : Extras) :
    Ledger2754.charge (smallBill pairedRate) ≤ 2510 :=
  targetFits (replace (certified h) a)
#print axioms startsFit
#print axioms directCost
#print axioms targetCost
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
''')
