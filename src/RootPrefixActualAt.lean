import RootPrefixActual
namespace Short2755.Primary.RootGame.CellChoice.Build
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInactive (both pooled)
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
open _root_.Short2755.Primary.Grid.Join.Measure
open AllRows Trio.Track.Both Trio.Track
open Alt131.Bucket Distinct ShrincsGolfCandidate.CodeW Placement.Decode
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Adv)
open Counter92 (shared sharedCount sharedScan observe goodDigest goodGives Salt)
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000

variable {K Msg : Type} [Fintype K] [Fintype Msg] [DecidableEq Msg]
    (ν : Law K) (a : K → Bad) (F : K → Frozen) (o : ∀ k, Ordinary (F k) (a k))
    (w : Row) (q : ℕ) (oth : K → ProbComp Bool) (adv : K → Adv Salt Msg Digest)

local notation "A" => (fun k => Counter92.oracleAcc (F k))
local notation "D" => (fun k => goodDigest (F k) (o k))
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Xk)
open scoped Classical
local notation "κ" => Counter92.key ν a F o w

/-! UNTESTED. `flag` and `flagged` with the tape length `T` as a parameter instead of `2^26`: the index type is
the joint index of `Counter92.tapeSample T`, and `Counter92.markedMean` is applied at the same `T`. At
`T = 2^26` these are `flag` and `flagged`. -/

/-- UNTESTED. Joint index at tape length `T`. -/
abbrev IndexAt (T : ℕ) := Σ k, (Counter92.tapeSample T (Counter92.oracleAcc (F k))
    (goodDigest (F k) (o k)) (oth k) (adv k) q (2^40) w.cap).I

/-- UNTESTED. Omitted-prefix flag at tape length `T`. -/
def flagAt (T : ℕ) (i : IndexAt a F o w q oth adv T) (j : ℕ) : Prop :=
  Xk (Counter92.physical (Counter92.decode (F i.1)))
    (((Counter92.tapeSample T ((A) i.1) ((D) i.1) (oth i.1) (adv i.1) q (2^40) w.cap).out i.2).1.take q)
    ((Counter92.tapeSample T ((A) i.1) ((D) i.1) (oth i.1) (adv i.1) q (2^40) w.cap).out i.2).2.1 j

omit [Fintype Msg] in
/-- UNTESTED. Marked-prefix mean at tape length `T`. -/
theorem flaggedAt (T : ℕ) (m : ℕ) (hm : m ≤ w.cap) :
    (shared ν a F o w T q A D oth adv).ev (PrefixMean.marks (flagAt a F o w q oth adv T) m) ≤
      m * (κ).ev (fun k => PrefixMean.average (a k) (min q (2^40)+w.cap)) := by
  rw [Counter92.shared,jointLaw.ev,←RootGame.mul]
  apply RootGame.mono
  intro k
  exact Counter92.markedMean (a k) T ((A) k) ((D) k) (oth k) (adv k) q (2^40)
    w.cap (Counter92.decode (F k)) (goodGives (F k) (o k)) hm

#print axioms flaggedAt
end
end Short2755.Primary.RootGame.CellChoice.Build
