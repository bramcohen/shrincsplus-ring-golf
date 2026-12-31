import SignLogIndexedBootProof2752
import SignLogCapEntry2752
import Top2752Narrow
import SignLogStartupRoot2752

/-! See docs/reduction/SignLogIndexedBootProof2752.md, Connecting the successful return. -/
namespace Alias29.U2752.LogCap.BootProof
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.Top (root scanFull)
open Signer.Scan (chosenPair)
open Signer.TopTokens (mark)
open SignerLog (image)
open SignerLog.Scan.CapBootRange (either)
open SignerLog.Scan.TargetStages (root_common)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
open Uniform2752.Asked (calls calls_subset_footprint)
open Uniform2752.KeyTreeSep (footprint_of_qall)
set_option autoImplicit false

theorem packed_of_top_back {sk : SecretKey} {m : Message} {h : Hash}
    {p : Node × Node} {w tree : MachineState}
    (back : TopBack (tailEntry sk m) w (mark p) tree)
    (success : tree.getReg .x10 ≠ 0 → chosenPair tree = p ∧
      evalWithAnswerFn h (root scanFull sk) = some p ∧ BootSpan (tailEntry sk m) tree) :
    PackedTopBack (tailEntry sk m) w (mark p) tree := by
  refine ⟨back,fun hit => ?_⟩
  obtain ⟨same,pair,span⟩ := success hit
  obtain ⟨l,r⟩ := Top.root_small h sk pair
  unfold PackedChoice
  rw [same]
  exact ⟨span.pads,Top.quotient_lt l,Top.quotient_lt r⟩

/-- Supply the two projections of the same priced path. The tree named by
the top postcondition can be existential before the hit is known. -/
theorem Returned.of_top_back {sk : SecretKey} {m : Message} {h : Hash}
    {p : Node × Node} {w tree : MachineState} {n : ℕ}
    (back : TopBack (tailEntry sk m) w (mark p) tree)
    (hit : tree.getReg .x10 ≠ 0) (pair : chosenPair tree = p)
    (span : BootSpan (tailEntry sk m) tree)
    (price : n ≤ 4416094483)
    (path : Prefix image h either (Signer.Entry.treeState (tailEntry sk m)) tree n)
    (trace : TracePrefix h either (Signer.Entry.treeState (tailEntry sk m)) tree n
      (calls h (root scanFull sk))) :
    Returned sk m h p tree := by
  obtain ⟨_,chosen,log,words⟩ := back.hit hit
  refine ⟨back.pc,hit,chosen,pair,log,words,span,
    n,calls h (root scanFull sk),price,path,trace,?_⟩
  intro q hq
  have allowed {α : Type} {t : OracleComp HashSpec α} {A : Query → Prop}
      (ok : Uniform2752.KeyTreeSep.QAll A t) (mem : q ∈ calls h t) : A q :=
    footprint_of_qall A t ok q (calls_subset_footprint h t q mem)
  exact allowed (root_common sk) hq

#print axioms packed_of_top_back
#print axioms Returned.of_top_back
end Alias29.U2752.LogCap.BootProof
