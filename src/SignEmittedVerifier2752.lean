import SignEmittedSalt2752
import VerifierTyped2752

/-! Read a successful owner emission through the actual verifier.
The saved salt words at the selected scan and at the winning call
must agree. No parser or profile agreement is assumed. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.Records
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Contest
open Uniform2752
open Uniform2752.Digest (Accepted Place Mark)
open PathWire (profile)
open Verifier.Reference (Decoded candidate)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 850000
attribute [local irreducible] SaltWire.index SaltWire.hide msg

variable {s d old v entry : MachineState} {p : Place} {a : BitVec 256} {h : Hash}
  {f : Records p a old d s} {sig : Wire.Sig2752 (profile p)} {c n k : Nat}
  {m : Message} {mark : Mark} {history : Loop.History Place}

private theorem chosen (pick : Digest.select mark history a = some p) :
    ∃ z : Accepted, z.val = a ∧ (Uniform2752.Digest.layout z).1.1 = p ∧
      (Uniform2752.Digest.layout z).2 = mark (Uniform2752.Digest.layout z).1 := by
  have somePick : Digest.pick mark a = some p := by
    unfold Digest.select at pick
    cases e : Digest.pick mark a with
    | none => rw [e] at pick; contradiction
    | some x =>
      rw [e] at pick
      dsimp only at pick
      split at pick
      · contradiction
      · exact pick
  unfold Digest.pick at somePick
  split at somePick
  · rename_i g
    dsimp only at somePick
    split at somePick
    · rename_i token
      exact ⟨⟨a,g⟩,rfl,Option.some.inj somePick,token⟩
    · contradiction
  · contradiction

theorem profile_eq (z : Accepted) :
    profile (Uniform2752.Digest.layout z).1.1 = Verifier.Descriptors.profileIndex z := rfl

theorem Emitted.typed (out : f.Emitted h sig v c)
    (hit : AttachedEntry entry h old d n k a p)
    (lo : s.getMem 0x70000 = d.getMem 0x70000)
    (hi : s.getMem 0x70008 = d.getMem 0x70008)
    (loaded : Loop.Loaded entry m) (hn : n < 2^25)
    (answer : h (SaltWire.index entry h (2^25 - (n+1))) = a)
    (pick : Digest.select mark history a = some p) :
    ∃ z : Decoded h m, z.encode = readBuffer v 80 2752 ∧
      z.digest.val = a ∧ (Uniform2752.Digest.layout z.digest).1.1 = p ∧
      (Uniform2752.Digest.layout z.digest).2 = mark (Uniform2752.Digest.layout z.digest).1 ∧
      Wire.fields z.fields = f.emittedFields h := by
  obtain ⟨b,reply,pos,token⟩ := chosen pick
  have eq : h (msg sig.salt.val m) = b.val := by
    rw [out.scan_nonce hit lo hi,Loop.nonce_index loaded (by decide) h n hn,answer,reply]
  subst p
  exact ⟨⟨b,sig,eq⟩,out.data.symm,reply,rfl,token,out.fields⟩

/-- The two actual runs. The only key comparison left is the
candidate computed from this scan answer and these 180 fields. -/
theorem Emitted.round_trip (out : f.Emitted h sig v c)
    (hit : AttachedEntry entry h old d n k a p)
    (lo : s.getMem 0x70000 = d.getMem 0x70000)
    (hi : s.getMem 0x70008 = d.getMem 0x70008)
    (loaded : Loop.Loaded entry m) (hn : n < 2^25)
    (answer : h (SaltWire.index entry h (2^25 - (n+1))) = a)
    (pick : Digest.select mark history a = some p) :
    c ≤ 97339 ∧ (∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+97339) s) =
      ⟨.success,v,c,1⟩) ∧
    ∃ z : Decoded h m, z.digest.val = a ∧ Wire.fields z.fields = f.emittedFields h ∧
      ∀ pk : PublicKey,
        let r := evalWithAnswerFn h (images2752.run .verify (m,pk,readBuffer v 80 2752))
        (r.output = some () ↔ candidate h z.digest z.fields pk = some pk) ∧
        (r.output = none ↔ candidate h z.digest z.fields pk ≠ some pk) ∧
        (r.output = some () → r.compressions = 2257) := by
  obtain ⟨z,data,ans,_,_,fields⟩ := out.typed hit lo hi loaded hn answer pick
  refine ⟨out.uniform.1,out.uniform.2,z,ans,fields,fun pk => ?_⟩
  have r := z.result pk
  rw [data] at r
  exact r

#print axioms profile_eq
#print axioms Emitted.typed
#print axioms Emitted.round_trip
end Alias29.U2752.Signer.Scan.Attached.Route.Records
