import SignLogIndexedBootProof2752
import SignLogCapEntry2752
import SignLogStartupRoot2752
import HT3CallerSpanLow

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

/-- Supply the two projections of the same priced path. The tree named by
the top postcondition can be existential before the hit is known. -/
theorem Returned.of_top_back {sk : SecretKey} {m : Message} {h : Hash}
    {p : Node × Node} {w tree : MachineState} {n : ℕ}
    (back : TopBack (tailEntry sk m) w (mark p) tree)
    (hit : tree.getReg .x10 ≠ 0) (pair : chosenPair tree = p)
    (frame : HT3.Launch.CallerFrame (tailEntry sk m) tree)
    (price : n ≤ 4416094483)
    (path : Prefix image h either (Signer.Entry.treeState (tailEntry sk m)) tree n)
    (trace : TracePrefix h either (Signer.Entry.treeState (tailEntry sk m)) tree n
      (calls h (root scanFull sk))) :
    Returned sk m h p tree := by
  obtain ⟨_,chosen,log,words⟩ := back.hit hit
  refine ⟨back.pc,hit,chosen,pair,log,words,frame.span_low,
    n,calls h (root scanFull sk),price,path,trace,?_⟩
  intro q hq
  exact footprint_of_qall _ _ (root_common sk) q (calls_subset_footprint h _ _ hq)

#print axioms Returned.of_top_back
end Alias29.U2752.LogCap.BootProof
