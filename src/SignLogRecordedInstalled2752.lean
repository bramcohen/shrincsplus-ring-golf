import SignLogRecordedPhysical2752
import SignLogRecordedDeterminism2752

/-! See SignLogRecordedDeterminism2752.md. -/
noncomputable section
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000

open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.U2752.SignerLog.CapIssue.Recorded
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (visit)
open _root_.Alias29.U2752.Signer.TopTokens (mark)
open _root_.Alias29.U2752.Top (root scanFull)
open Uniform2752.Digest (Place)
open Uniform2752.PhysSelect (excluded)
open _root_.Alias29.U2752.LogCap (tailEntry)
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig Starts DigTab)
open Uniform2752.Loop (History)

variable {sk : SecretKey} {m : Message} {h : Hash} {roots : Node × Node}
    {i j : Nat} {fs : History Place} {p : Place} {K : Place → Bool}
    {D : Dig} {r : Starts} {H : DigTab}

theorem InstalledPrefix.ofWon (top : evalWithAnswerFn h (root scanFull sk) = some roots)
    (win : _root_.Alias29.U2752.SignerLog.CapIssue.Recorded.Won (tailEntry sk m) h (mark roots) (visit sk m) i j fs p)
    (on : K p = true)
    (safe : (∀ q, K q = true → ¬ excluded fs q) ∨
      LocalSuccess sk m (tailEntry sk m) h (mark roots) i K)
    (cells : Agrees (tailEntry sk m) h (mark roots) m i K D r H) :
    InstalledPrefix sk m h D r H := by
  intro pair rootEq u k gs q _ tr sel yes
  obtain rfl := Option.some.inj (top.symm.trans rootEq)
  have other : _root_.Alias29.U2752.SignerLog.CapIssue.Recorded.Won (tailEntry sk m) h (mark roots) (visit sk m) u k gs q :=
    ⟨tr,sel,yes⟩
  obtain ⟨rfl,rfl,rfl,rfl⟩ := win.unique other
  exact ⟨K,on,safe,cells⟩

#print axioms InstalledPrefix.ofWon
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
end
