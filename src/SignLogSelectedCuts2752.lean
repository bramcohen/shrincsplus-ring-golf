import SignLogSelectedWitness2752
import VerifierTyped2752

/-! The four named cuts of SignLogSelectedWitness2752. All cuts refer to
one physical return and one path. This module ends at the five arguments
of CapIssue.selected_result, so it does not import the cap search. -/
namespace Alias29.U2752.Verifier.Reference.Selected
open ShrincsGolf OracleComp ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Alias29.U2752.Signer.Scan.PathWire.Selected (Offer TypedAt Tail witness)
open Uniform2752.Digest (Accepted)
open Keygen.RootPackets (Pair)
open Descriptors (profileIndex)
open FirstPlain (bits)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

variable {h : Hash} {m : Message} {pk : PublicKey} {a : Accepted}
    {w : Wire.Sig2752 (profileIndex a)} {s y : MachineState} {r : Nat} {sa : Salt}

structure Cuts (h : Hash) (a : Accepted) (w : Wire.Sig2752 (profileIndex a))
    (pk : PublicKey) (P : Fin 4 → Pair)
    (D : (l : Fin 4) → Uniform2752.CountScreen.Draw.Entry l.val) : Prop where
  owner : LoadedPath.labels a w h = P 0
  pass : ∀ l, screen w l (bits h a l (P l)) = some (D l)
  edge : ∀ i : Fin 3,
    let c := children h a w i.castSucc (D i.castSucc)
    (PathFull.lower h w i c.lf c.tree c.leaf c.sibling).value = some (P i.succ)
  root :
    let c := children h a w 3 (D 3)
    (PathFull.top h w c.lf c.tree c.leaf c.sibling
      (Uniform2752.Digest.layout a).2 pk).value = some pk

variable {P : Fin 4 → Pair} {D : (l : Fin 4) → Uniform2752.CountScreen.Draw.Entry l.val}

theorem advance (f : Cuts h a w pk P D) (i : Fin 3) (next : Pair → Option PublicKey) :
    lower h a w i next (P i.castSucc) = next (P i.succ) := by
  unfold lower dispatch
  rw [f.pass i.castSucc]
  let c := children h a w i.castSucc (D i.castSucc)
  change (PathFull.lower h w i c.lf c.tree c.leaf c.sibling).value.bind next = _
  have edge : (PathFull.lower h w i c.lf c.tree c.leaf c.sibling).value = some (P i.succ) :=
    f.edge i
  rw [edge, Option.bind_some]

private theorem dispatch_pass (l : Fin 4) (p : Pair)
    (v : Uniform2752.CountScreen.Draw.Entry l.val) (next : Children → Option PublicKey)
    (ok : screen w l (bits h a l p) = some v) :
    dispatch h a w l p next = next (children h a w l v) := by
  unfold dispatch
  rw [ok]

#print axioms dispatch_pass

private theorem compose_cuts
    (step : Fin 3 → (Pair → Option PublicKey) → Pair → Option PublicKey)
    (final : Pair → Option PublicKey) (start : Pair)
    (owner : start = P 0)
    (edge : ∀ i : Fin 3, ∀ next, step i next (P i.castSucc) = next (P i.succ))
    (done : final (P 3) = some pk) :
    step 0 (step 1 (step 2 final)) start = some pk := by
  rw [owner]
  have two := (edge 2 final).trans done
  have one := (edge 1 (step 2 final)).trans two
  exact (edge 0 (step 1 (step 2 final))).trans one

#print axioms compose_cuts

theorem accepted (f : Cuts h a w pk P D) : candidate h a w pk = some pk := by
  refine compose_cuts (lower h a w) (last h a w pk) (LoadedPath.labels a w h)
    f.owner (advance f) ?_
  unfold last
  exact (dispatch_pass 3 (P 3) (D 3) (fun c =>
    (PathFull.top h w c.lf c.tree c.leaf c.sibling (Uniform2752.Digest.layout a).2 pk).value)
    (f.pass 3)).trans f.root

theorem verified (f : Cuts h a w pk P D) (reply : h (msg w.salt.val m) = a.val) :
    (evalWithAnswerFn h (images2752.run .verify (m,pk,Wire.pack w))).output = some () :=
  ((Decoded.result ⟨a,w,reply⟩ pk).1).mpr (accepted f)

/-- Only tails actually stored by this callback need a producer certificate. -/
def Producer (f : Offer s y (profileIndex a) r h sa) (pk : PublicKey) : Prop :=
  ∀ path : Signer.Scan.OwnerCodec.Path (profileIndex a),
    Tail (profileIndex a) r (Signer.Scan.PathWire.observed (profileIndex a) r s) y path →
      ∃ P D, Cuts h a (f.ok.head.attach path) pk P D

theorem selected (f : Offer s y (profileIndex a) r h sa)
    (reply : h (msg sa.val m) = a.val) (prod : Producer (a := a) f pk) :
    ∃ w : Wire.Sig2752 (profileIndex a),
      TypedAt y (profileIndex a) w ∧
      y.getMem 0x70000 = BitVec.ofNat 64 sa.val ∧
      y.getMem 0x70008 = BitVec.ofNat 64 (sa.val / 2^64) ∧
      y.getMem 0x70010 = 0 ∧
      (evalWithAnswerFn h (images2752.run .verify (m,pk,Wire.pack w))).output = some () := by
  obtain ⟨path,typed,sw,salt,tail⟩ := witness f
  obtain ⟨p,d,cuts⟩ := prod path tail
  refine ⟨_,typed,sw.lo,sw.hi,sw.pad,verified cuts ?_⟩
  change h (msg f.ok.head.salt.val m) = a.val
  rw [salt,reply]

#print axioms advance
#print axioms accepted
#print axioms verified
#print axioms selected
end Alias29.U2752.Verifier.Reference.Selected
