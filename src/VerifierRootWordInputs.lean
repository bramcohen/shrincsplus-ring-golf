import VerifierRootWordBounds
import VerifierRootWordPacket

/-! Build the owner-root input from the accepted digest, decoded
signature and fixed answer function. The machine supplies the two
children in the order computed at the end of row zero. -/
namespace Alias29.U2752.Verifier.RootWords
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Accepted)
open Unary (Node)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

open RingWalk (AtOwner labels)
attribute [local irreducible] labels RingWalk.descend

def payload (a : Accepted) (w : Wire.Sig2752 (Descriptors.profileIndex a)) (h : Hash) : Payload :=
  ⟨OwnerRoot.location a,OwnerRoot.site a,
    encode (labels a w h).1 (labels_fit a w h).1,
    encode (labels a w h).2 (labels_fit a w h).2⟩

variable {z s t : MachineState} {input : ShrincsGolf.Input size .verify} {a : Accepted}
  {w : Wire.Sig2752 (Descriptors.profileIndex a)} {h : Hash}

theorem route (p : AtOwner z s input a w h) : OwnerRoot.Route s a := by
  obtain ⟨u,v,post,keep⟩ := p.metadata
  exact (OwnerRoot.Route.of_unpack post).keep fun q lo hi => keep q (by omega) (by omega)

private theorem recover {y : RingSibling.Label} {x : Node} (e : RingWalk.label y = x)
    (ok : Fits x) : y = RingSibling.ofField (encode x ok).val :=
  congrArg (fun v : Node => RingSibling.Label.mk v.lo v.mid v.high) (e.trans (to_words ok).symm)

theorem matches_root (p : AtOwner z s input a w h) :
    OwnerRoot.Matches s (payload a w h) := by
  have x : RingWalk.label (RingSibling.node s) = (labels a w h).1 := congrArg Prod.fst p.pair
  have y : RingWalk.label (RingSibling.peer s) = (labels a w h).2 := congrArg Prod.snd p.pair
  exact (route p).packet _ _ (recover x (labels_fit a w h).1) (recover y (labels_fit a w h).2)

/-- At the actual ECALL, both the serialized packet and each of
the eight input words match the typed root. -/
theorem prepare (p : AtOwner z s input a w h) :
    let r := payload a w h
    ∃ t, Steps image s 29 29 t ∧ OwnerRoot.Request s t ∧
      hashInput t = OwnerRoot.request r ∧ (hashInput t).2.toNat = r.packet ∧
      ∀ j, j < 8 → t.getMem (4096 + BitVec.ofNat 64 (8*j)) = word r j := by
  obtain ⟨t,steps,c⟩ := OwnerRoot.prepare p.pc
  have m := matches_root p
  have eq := c.typed m
  exact ⟨t,steps,c,eq,(congrArg (fun q : Query => q.2.toNat) eq).trans (packet_value _),
    memory c m⟩

end Alias29.U2752.Verifier.RootWords
