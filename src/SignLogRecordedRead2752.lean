import SignLogRecordedPhysical2752

/-! See SignLogRecordedRead2752.md. -/
noncomputable section
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000

open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open _root_.Alias29.Contest (machinePrograms)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.U2752.Verifier.Reference (Decoded)
open _root_.Alias29.U2752.Verifier.Descriptors (profileIndex)
open _root_.Alias29.U2752.SignerLog (sub)
open _root_.Alias29.U2752.Signer.IssueWire (wire)
open _root_.Alias29.U2754.Digest (Answer)
open _root_.Alias29.U2754.DigestP (Point)
open Short2755.Primary.RootGame.Alias29.Event (Literals)
open Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P (StepsAt)
open _root_.Alias29.U2752.SignerLog.CapIssue (Arrived TypedSig)
open _root_.Alias29.U2752.Signer.Scan.PathWire.Selected (witness)
open _root_.Alias29.U2752.LogCap (tailEntry)
open _root_.Alias29.U2752.Wire (Sig2752 pack unpack unpack_pack pack_salt)
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig Starts DigTab chosen)

variable {sk : SecretKey} {m : Message} {h : Hash} {buf : Bytes 2752} {d : Decoded h m}
    {P : Point} {xs : List Answer} {y : Answer} {S : StepsAt P xs y}
    {D : Dig} {r : Starts} {H : DigTab}

def ReadLiterals (d : Decoded h m) (S : StepsAt P xs y) (buf : Bytes 2752) : Prop :=
  ∃ w : Sig2752 (profileIndex d.digest),
    unpack (profileIndex d.digest) buf = some w ∧ Literals S d.fields w

private theorem atBytes {u : MachineState} {k : Fin 4} {w : Sig2752 k}
    (out : evalWithAnswerFn h (machinePrograms sub .sign (sk,m)) = some buf)
    (arr : Arrived (tailEntry sk m) h u) (ty : TypedSig u k w) : buf = pack w := by
  have eq := ty.output (pg := machinePrograms sub) (sk := sk) (m := m) (h := h)
    arr rfl (by rw [out] <;> rfl)
  exact Option.some.inj (out.symm.trans eq)

theorem Physical.readLiterals (phys : Physical sk d S (some buf))
    (out : evalWithAnswerFn h (machinePrograms sub .sign (sk,m)) = some buf) :
    wire.salt buf = saltOf d ∧ ReadLiterals d S buf := by
  obtain ⟨_,s,u,row,arr,f,cmp⟩ := phys
  obtain ⟨path,typed,_,salt,tail⟩ := witness f
  have ty : TypedSig u (profileIndex d.digest) (f.ok.head.attach path) := typed
  have eq := atBytes out arr ty
  refine ⟨?_,_,?_,cmp path tail⟩
  · rw [eq]
    apply ZMod.val_injective
    exact (pack_salt (f.ok.head.attach path)).trans salt
  · rw [eq,unpack_pack]

theorem ReadLiterals.offers (read : ReadLiterals d S buf)
    (out : evalWithAnswerFn h (machinePrograms sub .sign (sk,m)) = some buf)
    (roots : Node × Node) : OfferLiterals sk roots d S := by
  obtain ⟨w,decode,cmp⟩ := read
  intro s u row f arr _ path tail
  obtain ⟨actual,typed,_,_,stored⟩ := witness f
  have same : path = actual := by
    funext j
    exact Fin.ext ((tail j).symm.trans (stored j))
  subst path
  have ty : TypedSig u (profileIndex d.digest) (f.ok.head.attach actual) := typed
  rw [atBytes out arr ty,unpack_pack] at decode
  obtain rfl := Option.some.inj decode
  exact cmp

theorem physical_iff_read
    (out : evalWithAnswerFn h (machinePrograms sub .sign (sk,m)) = some buf) :
    Physical sk d S (some buf) ↔ wire.salt buf = saltOf d ∧ ReadLiterals d S buf := by
  refine ⟨fun phys => phys.readLiterals out,?_⟩
  rintro ⟨salt,read⟩
  exact physicalOfSalt out salt (fun roots _ => read.offers out roots)

theorem ReadLiterals.physical (read : ReadLiterals d S buf)
    (out : evalWithAnswerFn h (machinePrograms sub .sign (sk,m)) = some buf)
    (atD : chosen D r H m = some (saltOf d)) (installed : InstalledPrefix sk m h D r H) :
    Physical sk d S (some buf) :=
  physicalOfResult out atD installed (fun roots _ => read.offers out roots)

#print axioms ReadLiterals

#print axioms atBytes
#print axioms Physical.readLiterals
#print axioms ReadLiterals.offers
#print axioms physical_iff_read
#print axioms ReadLiterals.physical
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
end
