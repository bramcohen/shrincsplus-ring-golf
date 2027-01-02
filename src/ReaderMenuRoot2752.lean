import ReaderMenuLabels2752
import SignLogRetainedOwnerBands2752

/-! See ReaderMenuRoot2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Verifier.Reference.Selected (payloadAt)
open Uniform2752.Digest (Accepted)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000

def rootLabel (x : Alias29.U2752.Verifier.Unary.Node) : Alias29.U2752.Verifier.RingSibling.Label := ⟨x.lo,x.mid,x.high⟩

theorem rootField {x : Alias29.U2752.Verifier.Unary.Node} (ok : Alias29.U2752.Verifier.RootWords.Fits x) :
    Alias29.U2752.Verifier.RingSibling.ofField (Alias29.U2752.Verifier.RootWords.encode x ok).val = rootLabel x :=
  congrArg rootLabel (Alias29.U2752.Verifier.RootWords.to_words ok)

private theorem twoBits (x y : Fin 2) :
    ((BitVec.ofNat 64 x.val <<< (40 : ℕ)) ||| (BitVec.ofNat 64 y.val <<< (41 : ℕ)) ||| 1280) =
    (((BitVec.ofNat 64 y.val <<< (1 : ℕ)) ||| BitVec.ofNat 64 x.val) <<< (40 : ℕ) ||| 1280) := by
  revert x y
  decide +kernel

theorem rootTagEq {x y : Alias29.U2752.Verifier.Unary.Node} (left : Alias29.U2752.Verifier.RootWords.Fits x) (right : Alias29.U2752.Verifier.RootWords.Fits y) :
    ((x.high <<< (40 : ℕ)) ||| (y.high <<< (41 : ℕ)) ||| 1280) =
      Alias29.U2752.Verifier.OwnerRoot.header (rootLabel x) (rootLabel y) := by
  have e := twoBits ⟨x.high.toNat,left⟩ ⟨y.high.toNat,right⟩
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq] at e
  exact e

theorem rootPacket {a : Accepted} {s : MachineState} {g : Stores.Cached.Args} {l r : Word}
    (pos : s.getMem 4320 = BitVec.ofNat 64 (Alias29.U2752.Verifier.OwnerRoot.location a).val)
    (own : g.owner = BitVec.ofNat 64 (Alias29.U2752.Verifier.OwnerRoot.site a).val)
    {p : Alias29.U2752.Verifier.Unary.Node × Alias29.U2752.Verifier.Unary.Node} (pair : p = (tipNode s l,tipNode s r))
    (ok : Alias29.U2752.Verifier.RootWords.Fits p.1 ∧ Alias29.U2752.Verifier.RootWords.Fits p.2) :
    Stores.Cached.query s g l r = Alias29.U2752.Verifier.OwnerRoot.request (payloadAt a p ok) := by
  subst p
  unfold Alias29.U2752.Verifier.OwnerRoot.request
  dsimp only [payloadAt]
  rw [rootField,rootField]
  apply blockEq
  intro i hi
  interval_cases i
  · exact rootTagEq ok.1 ok.2
  · change s.getMem 4320 ||| (g.owner <<< (48 : ℕ)) =
      BitVec.ofNat 64 ((Alias29.U2752.Verifier.OwnerRoot.location a).val + (Alias29.U2752.Verifier.OwnerRoot.site a).val * 2^48)
    rw [pos,own]
    exact bv_or_shift_eq_add (Alias29.U2752.Verifier.OwnerRoot.location a).isLt (by decide) (by omega)
  all_goals rfl

#print axioms twoBits
#print axioms rootField
#print axioms rootTagEq
#print axioms rootPacket
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
end
