import VerifierRingStores
import VerifierRingDigits

/-! Loaded execution of the verifier through the ring digit stores.
The first instruction of the signature unpacker is at PC 5856. -/
namespace Alias29.U2752.Verifier.RingDigits
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Fields
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 1600000
open Uniform2752.Digest (Accepted good)
open OracleComp

variable {z s t : MachineState} {a : Accepted}

/-- Postcondition of the 282 instructions starting at PC 4728. -/
structure AtUnpack (s t : MachineState) (a : Accepted) : Prop extends Path s t 282 396 where
  next : CodeAt image t.pc unpack
  buffer : t.mem = output s.mem a
  digest : readBuffer t 4160 32 = a.val
  token : (t.getMem 4384).toNat = (Uniform2752.Digest.layout a).2.val
  profile : t.getMem 4392 = BitVec.ofNat 64 (Locate.profileOf a)

theorem AtUnpack.address (post : AtUnpack s t a) : t.pc = 5856 := post.pc

theorem AtUnpack.byte (post : AtUnpack s t a) (j : ℕ) (hj : j < 47) :
    (t.getByte (BitVec.ofNat 64 (5120+j))).toNat =
      digit (Alphabet.decode (rankOf a)) j :=
  readDigit (m := metadata s.mem a) post.buffer j hj

private theorem keepLow (p : Word) (low : p.toNat < 5120)
    (m : Mem) (k u j : ℕ) (hk : k < 12) : write m k u j p = m p := by
  have ne : p ≠ BitVec.ofNat 64 (5120+8*(k/2)) := by
    intro e
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at low
    omega
  exact if_neg ne

/-- The digit writes leave the packed coordinates, four component
words and three route words accessible to the rest of the verifier. -/
theorem AtUnpack.header (post : AtUnpack s t a) (p : Word) (low : p.toNat < 5120) :
    t.getMem p = metadata s.mem a p := by
  rw [MachineState.getMem, post.buffer]
  simp (disch := decide) only [output, serialize, keepLow p low]

private theorem unpackAt : CodeAt image 5856#64 unpack := by
  apply CodeAt.of_append (pre := entry ++ position ++ ringDigits)
    (post := ring ++ owner ++ layers ++ top ++ compareKey)
  · simp only [image, code, List.append_assoc]
  · decide +kernel
  · decide +kernel

theorem execute (loc : Locate.Located a s) (d : readBuffer s 4160 32 = a.val) (tab : Tables s) :
    ∃ t, AtUnpack s t a := by
  obtain ⟨t, p, out⟩ := run loc d tab
  refine ⟨t, p, ?_, out, ?_, ?_, ?_⟩
  · rw [p.pc]
    exact unpackAt
  · apply (Pack.read_iff t 4160 4 a.val (by decide) (by decide)).mpr
    intro i hi
    have lo : (Pack.addr 4160 i).toNat < 4320 := by
      rw [Pack.addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [p.keep _ (by unfold Outside; omega)]
    exact (Pack.read_iff s 4160 4 a.val (by decide) (by decide)).mp d i hi
  · rw [p.keep _ (by unfold Outside; decide), loc.mark]
    exact loc.token
  · exact (p.keep _ (by unfold Outside; decide)).trans loc.profile

/-- Any verification input that passes the initial digest test reaches
the unpacker. The only HASH so far is the original tag-3 message query. -/
theorem fromInput (kg sg : Image) (input : ShrincsGolf.Input size .verify) (h : Hash)
    (g : good (Locate.answer h input)) :
    let a : Accepted := ⟨Locate.answer h input, g⟩
    let z := initialState (submission kg sg image) .verify input
    let k := Locate.count (Locate.indexOf a.val)
    ∃ s t, Locate.Located a s ∧ Locate.Frame z a.val s ∧ AtUnpack s t a ∧
      readInputs .verify t = input ∧ RankFront.Loaded t ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + (350+k)) z) =
        (evalWithAnswerFn h (Riscv.execute image fuel t)).charge (638+k) 1 := by
  obtain ⟨s, loc, frame, inp, bank, start⟩ := Locate.accepted kg sg input h g
  obtain ⟨t, post⟩ := execute loc frame.digest (fromLoader frame)
  refine ⟨s, t, loc, frame, post, VerifyDigest.retain inp ?_, bank.keep ?_, ?_⟩
  · intro p _ hi
    exact post.keep _ (by unfold Outside; omega)
  · intro p lo _
    unfold RankFront.start at lo
    exact post.keep _ (by unfold Outside; omega)
  · intro fuel
    have e := start (fuel+282)
    rw [post.run.execute, evalWithAnswerFn_map, charge_charge] at e
    let k := Locate.count (Locate.indexOf (Locate.answer h input))
    rw [show fuel + 282 + (68+k) = fuel + (350+k) by omega,
      show 215 + (k+27) + 396 = 638+k by omega] at e
    exact e

end Alias29.U2752.Verifier.RingDigits
