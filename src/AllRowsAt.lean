import AllRows
namespace Short2755.Primary.RootGame.AllRows
open Windows RateAudit FitsCert Distinct ShrincsGolfCandidate.CodeW Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open Offer (Frozen)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 9000
set_option exponentiation.threshold 5000
variable {K : Type} [Fintype K]

/-! UNTESTED. The draws, states and outcome of `AllRows` with the fuel `m` explicit: each request reads `m` digests
and runs `takeOne` at the same fuel. At `m = 2^26` everything is the existing definition. -/

/-- UNTESTED. Draws at fuel `m`. -/
abbrev DrawsAt (m : ℕ) (w : Row) := Fin (2^40+w.cap) → Fin m → Digest
/-- UNTESTED. States at fuel `m`. -/
abbrev StateAt (K : Type) (m : ℕ) (w : Row) := K × DrawsAt m w

/-- UNTESTED. Outcome at fuel `m`. -/
def outcomeAt (F : K → Frozen) (w : Row) (m : ℕ) (s : StateAt K m w) : Option (Sample P) :=
  takeBatch (takeOne (F s.1) m {}) (2^40+w.cap) (fun _ => 0) default s.2

/-- UNTESTED. Success event at fuel `m`. -/
def eventAt (F : K → Frozen) (w : Row) (m : ℕ) (s : StateAt K m w) := pay (fun _ => 1) (outcomeAt F w m s)

/-- UNTESTED. Readout at fuel `m`. -/
def readoutAt (F : K → Frozen) (w : Row) (m : ℕ) (s : StateAt K m w) : K × Sample P :=
  (s.1,(outcomeAt F w m s).getD (record (fun _ => 0) default))

theorem drawsAt_26 (w : Row) : DrawsAt (2^26) w = Draws w := rfl
theorem outcomeAt_26 (F : K → Frozen) (w : Row) : outcomeAt F w (2^26) = outcome F w := rfl
theorem eventAt_26 (F : K → Frozen) (w : Row) : eventAt F w (2^26) = event F w := rfl
theorem readoutAt_26 (F : K → Frozen) (w : Row) : readoutAt F w (2^26) = readout F w := rfl

#print axioms outcomeAt_26
#print axioms eventAt_26
#print axioms readoutAt_26
end
end Short2755.Primary.RootGame.AllRows
