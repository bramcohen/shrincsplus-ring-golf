import RootMainDetached
namespace Short2755.Primary.RootGame.Counter92
open Windows RateAudit FitsCert Distinct ShrincsGolfCandidate.CodeW Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open Offer (Frozen)
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000
/-! UNTESTED. `rawOn` and `rawBound` with the tape length `T` of `params` and `tapeSample` as a parameter.
`rawCost` and `rawPos` do not depend on `T` and are reused; the proof of `rawBound` uses only the generic
`perTape`, `detGame_eq_blind` and `fresh`. No machine image is involved. At `T = 2^26` these are the originals. -/

variable {Msg : Type} [DecidableEq Msg] (F : Frozen) {a : Bad} (o : Ordinary F a)
    (oth : ProbComp Bool) (adv : Adv Salt Msg Digest) (q L N : ℕ) (T : ℕ)
local notation "A" => oracleAcc F
local notation "D" => goodDigest F o
local notation "R" => params T A D oth
local notation "U" => tapeSample T A D oth adv q L N

/-- UNTESTED. `rawOn` at tape length `T`. -/
def rawOnT (i : (U).I) :=
  rawCost F (a:=a) q N ((U).out i).1 ((U).out i).2.1 ((U).out i).2.2.core.early.length

/-- UNTESTED. `rawBound` at tape length `T`. -/
theorem rawBoundT (hc : expectedValue oth (fun b => ind (b = true)) ≤ ENNReal.ofReal (Alt131.c:ℝ)) :
    Pr[detBad (physical (decode F)) | detGame R adv q L] ≤
      ENNReal.ofReal ((U).law.ev (rawOnT F o oth adv q L N T) : ℝ) := by
  have eq := (U).lift (fun t => rawCost F (a:=a) q N t.1 t.2.1 t.2.2.core.early.length)
    (fun _ => rawPos _ _ _ _ _ _)
  refine le_trans ?_ eq.ge
  rw [probEvent_eq_ev_ind,ev_congr_S (detGame_eq_blind R adv q L N)]
  simp only [blind,expectedValue_bind,expectedValue_pure]
  apply expectedValue_mono_of_support
  intro b hb
  apply expectedValue_mono_of_support
  intro e he
  have p := rateBounds F a (b++e)
  exact perTape R (physical (decode F)) (physicalMono (decode F)) q L N adv b e
    (sampleList_length_of_mem _ _ _ hb) (sampleList_length_of_mem _ _ _ he)
    (rateAt F a (b++e)) p.1 p.2
    (hc.trans (ENNReal.ofReal_le_ofReal ((Rat.cast_le (K:=ℝ)).mpr (le_max_left _ _))))
    ((fresh F o oth _).trans
      (ENNReal.ofReal_le_ofReal ((Rat.cast_le (K:=ℝ)).mpr (le_max_right _ _))))
#print axioms rawBoundT

/-- UNTESTED. Compatibility at `T = 2^26`. -/
theorem rawOnT_26 : rawOnT F o oth adv q L N (2^26) = rawOn F o oth adv q L N := rfl
end
end Short2755.Primary.RootGame.Counter92
