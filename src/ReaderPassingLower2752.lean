import ReaderPassingLoad2752
import ReaderPassingRing2752

/-! Exact prefix through PC 7260 for a typed submission. See ReaderPassingQueries2752. -/
namespace Alias29.U2752.Verifier.Unpack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Accepted good)
open OracleComp
attribute [local irreducible] Forward.item Forward.serial
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

def initialCalls (a : Accepted) (v : Nat) (h : Hash) :=
  initialQuery a v :: Unary.ordinaryCalls h (tag a) (lane a 0) (Forward.value a 46 + 12)
    (Unary.decode (h (initialQuery a v)) (if Forward.value a 46 = 22 then 135 else 131))

variable {z y : MachineState} {input : ShrincsGolf.Input size .verify} {a : Accepted}
  {w : Wire.Sig2752 (Descriptors.profileIndex a)}

theorem RingEntry.guard_calls (r : RingEntry z y input a w) (p : Forward.Inputs y a) (h : Hash) :
    Unary.guardCalls h y = initialCalls a w.guard.val h := by
  have ser : Forward.serial y = lane a 0 := by
    rw [lane,← p.serial_nat,BitVec.ofNat_toNat]; rfl
  have d : Unary.digit y = Forward.value a 46 := p.digits 46 (by decide)
  have rad : y.getByte 5166 = 22 ↔ Forward.value a 46 = 22 := by
    rw [← d]
    exact ⟨fun e => congrArg BitVec.toNat e,fun e => BitVec.eq_of_toNat_eq e⟩
  rw [Unary.guardCalls,r.header,ser,d,r.query p]
  simp only [Forward.firstRadix,rad,initialCalls]

#print axioms RingEntry.guard_calls
end Alias29.U2752.Verifier.Unpack
namespace Alias29.U2752.Verifier.RingWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Accepted good)
open Forward (value rowCap slot)
open Unary (Node)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1100000
attribute [local irreducible] Forward.item Forward.serial

attribute [local irreducible] Unpack.guardResult descend
open Unpack (AtSibling)

variable {z s t : MachineState} {input : ShrincsGolf.Input size .verify} {a : Accepted}
  {w : Wire.Sig2752 (Descriptors.profileIndex a)} {h : Hash}
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open Uniform2752.Reader.Program (queryList queryList_pure queryList_bind)
open Alias29.Contest (machinePrograms)

theorem to_owner_calls (p : AtSibling z s input a w h) :
    ∃ t, AtOwner z t input a w h ∧ PrefixCalls h image s t
      (rowCalls h a (fields a w) 45 (Unpack.guardResult a w.guard.val h)) := by
  have start := ready p
  obtain ⟨t,run,k,next,ports,order⟩ := row_calls start (by decide) h
  have same (q : Word) (hi : 4192 ≤ q.toNat) : t.getMem q = s.getMem q :=
    k.mem q (.inr (.inr (.inr hi)))
  refine ⟨t,⟨next.pc,next,ports,order,start.toKnown.keep k,
    p.records.keep (fun q lo _ => same q (by omega)),
    VerifyDigest.retain p.inputs (fun q _ hi => k.mem q (.inl (by omega))),
    p.bank.keep ?_,?_,?_⟩,run⟩
  · intro q lo _
    exact same q (by unfold RankFront.start at lo; omega)
  · intro q lo
    exact (same q (by unfold base at lo; omega)).trans (p.data q lo)
  · obtain ⟨u,v,post,keep⟩ := p.metadata
    exact ⟨u,v,post,fun q lo hi => (same q lo).trans (keep q lo hi)⟩

def lowerCalls {m : Message} (d : Reference.Decoded h m) :=
  msg d.fields.salt.val m ::
    (Unpack.initialCalls d.digest d.fields.guard.val h ++
      rowCalls h d.digest (fields d.digest d.fields) 45
        (Unpack.guardResult d.digest d.fields.guard.val h))

theorem through_owner {m : Message} (d : Reference.Decoded h m) (pk : PublicKey) :
    let inp : ShrincsGolf.Input size .verify := (m,pk,d.encode)
    ∃ t, AtOwner (initialState images2752 .verify inp) t inp d.digest d.fields h ∧
      PrefixCalls h image (initialState images2752 .verify inp) t (lowerCalls d) := by
  intro inp
  obtain ⟨y,r,load⟩ := Unpack.ring_calls Keygen.Image2752.image SignerLog.image inp h
    d.digest (d.answer pk) d.fields (Wire.unpack_pack d.fields)
  have f := r.forward (Forward.Caps.initial Keygen.Image2752.image SignerLog.image inp)
  have digit : Unary.digit y = value d.digest 46 := f.digits 46 (by decide)
  obtain ⟨u,v,g,done,keep,first⟩ := Unary.guard_calls r.pc (digit.trans_le f.last.2.1) h
  obtain ⟨t,out,rows⟩ := to_owner_calls (r.next f g done keep)
  rw [r.guard_calls f] at first
  have eq : digestRequest inp = msg d.fields.salt.val m := by
    change msg (SaltReader.salt (Wire.pack d.fields) 0 64 64 28) m = _
    rw [Locate.salt_pack_cast]
  rw [eq] at load
  exact ⟨t,out,load.trans (first.trans rows)⟩

theorem lower_prefix {m : Message} (d : Reference.Decoded h m) (pk : PublicKey) :
    ∃ qs, queryList h (machinePrograms images2752 .verify (m,pk,d.encode)) =
      lowerCalls d ++ qs := by
  obtain ⟨t,_,i,hi⟩ := through_owner d pk
  refine ⟨queryList h (Riscv.execute image CYCLE_LIMIT t),?_⟩
  let packed : ShrincsGolf.Input size .verify := (m,pk,d.encode)
  change queryList h (machinePrograms images2752 .verify packed) = _
  unfold machinePrograms
  rw [map_calls]
  simp only [Submission.run,queryList_bind,queryList_pure,List.append_nil]
  rw [← calls_stable h _ _ i (images2752_verify_finished h packed)]
  exact hi CYCLE_LIMIT

#print axioms to_owner_calls
#print axioms through_owner
#print axioms lower_prefix
end Alias29.U2752.Verifier.RingWalk
