import ReaderLinkProgram2752
import ReaderFocusedFoot2752
import ReaderInstalledKey2752

/-! ReaderLinkSetup2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
open ShrincsGolf Finset
open Uniform2754.Menu (Answer)
open Short2755.Windows (floorQ)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000

variable {N : ℕ}

open OracleComp
open _root_.Alias29.Contest (extend)
open _root_.Alias29.U2752.Coupled (Cells)
open _root_.Uniform2752.Reader.Program (queryList queryList_cons)
open _root_.Uniform2752.Reader.PM (Tab)
namespace Exposure
variable {D : Finset Query} {β B : Type}
open _root_.Uniform2752.Reader.FocusedFoot (queryList_and_eval_eq)
open CappedWriter (programs)
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000

variable [Fintype B] (p : B → OracleComp HashSpec β)

def extent (D : Finset Query) :=
  (univ : Finset (B × Tab D)).sup fun z =>
    (queryList (extend D ∅ z.2) (p z.1)).length

def setupScan (D : Finset Query) (b : B) :=
  programScan D (extent p D) (p b)

theorem used_iff (b : B) (f : Tab D) (q : Query) :
    q ∈ used (setupScan p D b) f ↔ q ∈ D ∧ q ∈ queryList (extend D ∅ f) (p b) := by
  apply program_used
  exact Finset.le_sup (f := fun z : B × Tab D =>
    (queryList (extend D ∅ z.2) (p z.1)).length) (mem_univ (b,f))

theorem setup_eq (b : B) (f : Tab D) :
    let m := (frame (setupScan p D) b f).2.2
    queryList (extend D ∅ f) (p b) = queryList (extend D ∅ m) (p b) ∧
    evalWithAnswerFn (extend D ∅ f) (p b) = evalWithAnswerFn (extend D ∅ m) (p b) := by
  intro m
  apply queryList_and_eval_eq
  intro q hit
  by_cases h : q ∈ D
  · have usedQ := (used_iff p b f q).mpr ⟨h,hit⟩
    have keep : q ∉ hidden D (used (setupScan p D b) f) :=
      fun e => (mem_filter.mp e).2.1 usedQ
    have same : m ⟨q,h⟩ = f ⟨q,h⟩ := if_neg keep
    simp only [extend,dif_pos h,same]
  · simp only [extend,dif_neg h]

def keyScan (sk : B → SecretKey) (D : Finset Query) :=
  setupScan (fun b => programs .keygen (sk b)) D

theorem key_eq (sk : B → SecretKey) (b : B) (f : Tab D) :
    actualKey (sk b) (extend D ∅ f) =
      actualKey (sk b) (extend D ∅ (frame (keyScan sk D) b f).2.2) :=
  congrArg (fun o : Option PublicKey => o.getD 0) (setup_eq (fun t => programs .keygen (sk t)) b f).2

#print axioms used_iff
#print axioms setup_eq
#print axioms key_eq
end Exposure
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
