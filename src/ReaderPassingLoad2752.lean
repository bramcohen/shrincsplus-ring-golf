import ReaderPassingStart2752

/-! Carry the one message occurrence through both ordinary unpack loops.
See ReaderPassingQueries2752. -/
namespace Alias29.U2752.Verifier
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Accepted good)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
open Alias29.Images.Fields (Outside)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

def digestRequest (input : ShrincsGolf.Input size .verify) :=
  msg (SaltReader.salt input.2.2 0 64 64 28) input.1

namespace RingDigits
open Alias29.Images.Fields

theorem unpack_calls (kg sg : Image) (input : ShrincsGolf.Input size .verify) (h : Hash)
    (g : good (Locate.answer h input)) :
    let a : Accepted := ⟨Locate.answer h input, g⟩
    let z := initialState (submission kg sg image) .verify input
    ∃ s t, Locate.Frame z a.val s ∧ AtUnpack s t a ∧
      readInputs .verify t = input ∧ RankFront.Loaded t ∧
      PrefixCalls h image z t [digestRequest input] := by
  obtain ⟨v,out,pc,pre,run⟩ := Locate.Passing.parsed_calls kg sg input h
  obtain ⟨s,st,loc,_,mem⟩ := Locate.advance pc out g
  have frame := pre.keep mem
  have inp := frame.inputs (loaded .verify input valid.1).inputs
  have bank := frame.tables (Alias29.U2752.Verifier.tables kg sg input)
  obtain ⟨t,post⟩ := execute loc frame.digest (fromLoader frame)
  refine ⟨s,t,frame,post,VerifyDigest.retain inp ?_,bank.keep ?_,
    run.trans ((steps_calls h st).trans (steps_calls h post.run))⟩
  · intro p _ hi
    exact post.keep _ (by unfold Outside; omega)
  · intro p lo _
    unfold RankFront.start at lo
    exact post.keep _ (by unfold Outside; omega)

#print axioms unpack_calls
end RingDigits

namespace FixedLoop
theorem load_calls (kg sg : Image) (input : ShrincsGolf.Input size .verify) (h : Hash)
    (g : good (Locate.answer h input)) :
    let a : Accepted := ⟨Locate.answer h input, g⟩
    let z := initialState (submission kg sg image) .verify input
    ∃ u s t m, RingDigits.AtUnpack u s a ∧ Done s t input m ∧
      RankFront.Loaded t ∧ (∀ p : Word, base ≤ p.toNat → t.getMem p = z.getMem p) ∧
      PrefixCalls h image z t [digestRequest input] := by
  obtain ⟨u,s,frame,entry,live,bank,run⟩ := RingDigits.unpack_calls kg sg input h g
  let z := initialState (submission kg sg image) .verify input
  have data (p : Word) (high : base ≤ p.toNat) : s.getMem p = z.getMem p := by
    unfold base at high
    exact (entry.keep p (by unfold Outside; omega)).trans
      (frame.mem p (by omega) (by intro e; subst p; revert high; decide)
        (by intro e; subst p; revert high; decide))
  obtain ⟨t,m,j,c,steps,out,count,price⟩ :=
    fromUnpack entry.address live (Descriptors.of_loader data)
  refine ⟨u,s,t,m,entry,out,bank.keep ?_,?_,run.trans (steps_calls h steps)⟩
  · intro p lo _
    unfold RankFront.start at lo
    exact out.frame p (by omega) (by omega)
  · intro p hi
    have high := hi
    unfold base at high
    exact (out.frame p (by omega) (by omega)).trans (data p hi)

#print axioms load_calls
end FixedLoop

theorem Unpack.ring_calls (kg sg : Image) (input : ShrincsGolf.Input size .verify) (h : Hash)
    (a : Accepted) (ha : Locate.answer h input = a.val)
    (w : Wire.Sig2752 (Descriptors.profileIndex a)) (ok : Wire.unpack _ input.2.2 = some w) :
    let z := initialState (submission kg sg image) .verify input
    ∃ y, Unpack.RingEntry z y input a w ∧ PrefixCalls h image z y [digestRequest input] := by
  have g : good (Locate.answer h input) := ha.symm ▸ a.property
  have same : (⟨Locate.answer h input,g⟩ : Accepted) = a := Subtype.ext ha
  have load := FixedLoop.load_calls kg sg input h g
  dsimp only at load
  rw [same] at load
  obtain ⟨u,s,t,m,e,d,bank,data,run⟩ := load
  have entry := (Unpack.ready e d).1
  obtain ⟨y,loop,result⟩ := entry.advance (by rw [ok]; simp)
  exact ⟨y,Unpack.retain e d bank data result ok,run.trans (steps_calls h loop)⟩

#print axioms Unpack.ring_calls
end Alias29.U2752.Verifier
