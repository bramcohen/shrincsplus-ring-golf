import Uniform2752NonceStages
import SignLogA5Actual2752
import SignLogIndexedDriver2752

/-! Common root, salt and upward digest reads. See NonceRun2752.md. -/
namespace Uniform2752.Reader.PM
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest (extend)
open Alias29.U2752.LogCap (answer saltAt tailEntry)
open Alias29.U2752.Top (root scanFull)
open Alias29.U2752.SignerLog.Scan.TargetStages (visit)
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ringQuery)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000
variable {D : Finset Query} {B : Type} {p : P} {f g : Tab D}
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel (Atom)
open Uniform2752.GiveUp.Phys.LogCapTail (seed_row word_scan)
open Uniform2752.KeyTreeSep (qall_root_layer footprint_of_qall)
open Uniform2752.Asked (calls_subset_footprint eval_on_calls)
open Alias29.Contest.SaltWire (seed index stream block)
open ShrincsGolfCandidate.S2795.Wire (query_word)
attribute [local irreducible] Alias29.U2754.Images.Bank.book

def CutCell (p : P) (z : Zeros p) (q : Query) :=
  ∃ j, ringQuery (packets p z j) = q

def Fibre.zeros (r : Fibre B p f g) := r.deep r.b (mask f)

variable (r : Fibre B p f g)
include r

theorem Fibre.off {q : Query} (out : ¬ CutCell p r.zeros q) :
    extend D ∅ f q = extend D ∅ g q := by
  by_cases mem : q ∈ D
  · have eq := outside r.hb p r.deep r.same ⟨q,mem⟩ (by
      rintro ⟨j,e⟩
      exact out ⟨j,congrArg Subtype.val e⟩)
    simp only [extend,dif_pos mem,eq]
  · simp only [extend,dif_neg mem]

theorem Fibre.top (sk : SecretKey) :
    evalWithAnswerFn (extend D ∅ f) (root scanFull sk) =
      evalWithAnswerFn (extend D ∅ g) (root scanFull sk) := by
  apply eval_on_calls
  intro q read
  apply r.off
  rintro ⟨j,rfl⟩
  have key := footprint_of_qall _ _ (qall_root_layer scanFull sk word_scan) _
    (calls_subset_footprint _ _ _ read)
  let a := Atom.ring 1 (siteIndex p j.1) 7 j.2 (r.zeros j.1).1 (r.zeros j.1).2
  exact (a.fields p).not_key key.1 key.2

theorem Fibre.seedEq (s : MachineState) :
    extend D ∅ f (seed s) = extend D ∅ g (seed s) := by
  apply r.off
  rintro ⟨j,e⟩
  have row := packetRow p r.zeros j
  rw [e,seed_row] at row
  cases row

theorem Fibre.saltEq (s : MachineState) (i : ℕ) :
    saltAt s (extend D ∅ f) i = saltAt s (extend D ∅ g) i := by
  rw [saltAt,saltAt,Loop.baseOf,Loop.baseOf,r.seedEq]

theorem Fibre.answerEq (s : MachineState) (i : ℕ) :
    answer s (extend D ∅ f) i = answer s (extend D ∅ g) i := by
  unfold answer index
  rw [r.seedEq]
  apply r.off
  rintro ⟨j,e⟩
  let a := Atom.ring 1 (siteIndex p j.1) 7 j.2 (r.zeros j.1).1 (r.zeros j.1).2
  apply (a.fields p).unframed
  change (ShrincsGolfCandidate.S2795.Wire.unpackWord (ringQuery (packets p r.zeros j)).2 0).toNat = 3
  rw [e]
  simp only [stream,block,query_word 1 (by decide) _ (show 0 < 8 * 1 by decide)]
  rfl

#print axioms Fibre.off
#print axioms Fibre.top
#print axioms Fibre.seedEq
#print axioms Fibre.saltEq
#print axioms Fibre.answerEq
end
end Uniform2752.Reader.PM
