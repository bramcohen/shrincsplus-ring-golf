import SignLogCapMomentAtomPacketInverse2752
import SignLogUpperQueries2752

/-! Recover atom labels for the three typed physical upper hash reads. -/
namespace Alias29.U2752.LogHeap.Logical.Upper
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery packWords packWords_toNat)
open Signer.Scan.Attached (Layer)
open LowerFrames (w count choose)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows (upperDigits)
open Uniform2752.GiveUp.LogRows.Orders
open Uniform2752.GiveUp.LogRows.Orders.UpperModel (Atom)
open Alias29.Shortage (Ans)
open Alias29.U2752.LogCap.Price (atomPacketIndex atomPacketIndex_at)
open Signer.Scan.Attached.Route.LowerCall.Tip (query)
set_option autoImplicit false

variable {l : Layer} {I : Inputs} {H : Heap} {p : Place} {s : MachineState}

theorem first_atomPacketIndex (u : Loaded l I p) (a : TipAt l I H s) :
    atomPacketIndex l I p (TopHash.packet (tipWordsH l I H)) =
      some (.first (leaf a) (nonce a)) := by
  rw [first_query u a]
  exact atomPacketIndex_at l I p (.first (leaf a) (nonce a))

theorem second_atomPacketIndex (u : Loaded l I p) (a : TipAt l I H s) (v : Ans) :
    atomPacketIndex l I p (query (tipHeaderH l I H) I.tree v) =
      some (.again (leaf a) (nonce a) v) := by
  rw [second_query u a v]
  exact atomPacketIndex_at l I p (.again (leaf a) (nonce a) v)

theorem pair_atomPacketIndex (u : Loaded l I p) (H : Heap) (i j d : ℕ)
    (hd : d < height l) (internal : H.active < count l / 2)
    (lo : 2^d ≤ H.active) (hi : H.active < 2^(d+1))
    (h : Fin 10) (f : Fin 1024) (eh : h.val = height l-1-d)
    (ef : f.val = H.active-2^d) (x y : Label)
    (ex : value (H.leftRec i) = x.val) (ey : value (H.rightRec j) = y.val) :
    atomPacketIndex l I p (pairQuery l I H i j) = some (.merge h f x y) := by
  rw [pair_query u H i j d hd internal lo hi h f eh ef x y ex ey]
  exact atomPacketIndex_at l I p (.merge h f x y)

#print axioms first_atomPacketIndex
#print axioms second_atomPacketIndex
#print axioms pair_atomPacketIndex
end Alias29.U2752.LogHeap.Logical.Upper
