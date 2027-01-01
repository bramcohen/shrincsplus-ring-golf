import SignLogCapBridge2752
import SignLogProducerJoin2752

/-! Introduction from one physical path. See SignLogCapBridge2752. -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Contest
open Alias29.U2752.Signer.Scan.PathWire.Selected (Offer Opp Tail)
open Alias29.U2752.Signer.Scan.PathWire (observed)
open Alias29.U2752.Verifier.Reference.Selected (Joined producer_of_fields)
open Alias29.U2752.Verifier.Descriptors (profileIndex)
open Uniform2752.Digest (Accepted)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open Alias29.Images.Startup (Node)
open Keygen.RootPackets (Pair)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

theorem selected_of_joined {z s y : MachineState} {h : Hash} {m : Message}
    {pk : PublicKey} {n r : ℕ} {a : Accepted} {o : Opp}
    {P : Fin 4 → Pair} {D : (l : Fin 4) → Uniform2752.CountScreen.Draw.Entry l.val}
    {T E : Fin 4 → Node} {B : Fin 4 → ℕ} {X Z V : Node}
    (g : Offer s y (profileIndex a) r h (salt z h n))
    (reply : h (msg (salt z h n).val m) = a.val)
    (unique : ∀ path, Tail (profileIndex a) r (observed (profileIndex a) r s) y path →
      path = o.fields (profileIndex a))
    (f : Joined h a (g.ok.head.attach (o.fields (profileIndex a))) pk o P D X Z T E B V) :
    SelectedAt z h m pk n y :=
  ⟨a,s,r,g,reply,producer_of_fields (a := a) g o unique ⟨P,D,f.cuts rfl⟩⟩

#print axioms selected_of_joined
end Alias29.U2752.SignerLog.CapIssue
