import ReaderPhysicalReturn2752

/-! Entry 58 (census 9.4.3): comparing physical snapshots through mixed model suffixes.
See docs/reduction/MixedControl2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open ShrincsGolf RiscvZkvm.Rv64
open Short2755.Primary.RootGame.FitsCert (P)
open _root_.Alias29.U2752.Signer.Scan.Reveal.Opening (Row)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (Issue)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid Reached typedOnCommon)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live (ownerHalf)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (Hot addrOf halfSlot)
open _root_.Alias29.U2752.SignerLog (image)
open Issue (Prefix TracePrefix ownerStop)
open Issue.Opening (Typed)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

theorem Ready2752.MixedControls.checked
    {p : P} {a b : Reading p}
    {i j start : MachineState} {n m : ℕ} {H G : Hash} {xs ys : List Query}
    (left : a.2.2.Realized a.1 a.2.1) (right : b.2.2.Realized b.1 b.2.1)
    (l : a.2.2.Returns i) (r : b.2.2.Returns j)
    (ti : Typed i) (tj : Typed j)
    (u : Prefix image H ownerStop start i n)
    (v : Prefix image G ownerStop start j m)
    (tu : TracePrefix H ownerStop start i n xs)
    (tv : TracePrefix G ownerStop start j m ys)
    (agree : ∀ q ∈ xs, q ∈ ys → H q = G q) :
    n = m ∧ Vectors.SameControl a b := by
  obtain ⟨hi, hn⟩ := typedOnCommon u v tu tv ti tj agree
  subst j
  exact ⟨hn, Vectors.controlOfReturn left right l r⟩

#print axioms Ready2752.MixedControls.checked
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
