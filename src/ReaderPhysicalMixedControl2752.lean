import ReaderPhysicalReturn2752

/-! See MixedControl2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open ShrincsGolf RiscvZkvm.Rv64
open Short2755.Primary.RootGame.FitsCert (P)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (Issue)
open _root_.Alias29.U2752.SignerLog (image)
open Issue (Prefix TracePrefix ownerStop)
open Issue.Opening (Typed)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (typedOnCommon typedUnique)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

theorem Vectors.controlMixed {p : P} {a b : Reading p}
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
  obtain ⟨same,len⟩ := typedOnCommon u v tu tv ti tj agree
  subst j
  exact ⟨len,Vectors.controlOfReturn left right l r⟩

theorem Vectors.controlInstalled {p : P} {a b : Reading p}
    {i j start : MachineState} {n m : ℕ} {H : Hash}
    (left : a.2.2.Realized a.1 a.2.1) (right : b.2.2.Realized b.1 b.2.1)
    (l : a.2.2.Returns i) (r : b.2.2.Returns j)
    (ti : Typed i) (tj : Typed j)
    (u : Prefix image H ownerStop start i n)
    (v : Prefix image H ownerStop start j m) :
    n = m ∧ Vectors.SameControl a b := by
  obtain ⟨same,len⟩ := typedUnique u v ti tj
  subst j
  exact ⟨len,Vectors.controlOfReturn left right l r⟩

#print axioms Vectors.controlMixed
#print axioms Vectors.controlInstalled
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
