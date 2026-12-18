import Alias29ReadWords
namespace Alias29.Images
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxHeartbeats 300000
set_option maxRecDepth 3200
theorem word16 (s : MachineState) (a : Nat) (v : BitVec 16) (hal : a%2=0)
    (hb : a+2 < 2^64) (h : ∀ j < 2, s.getByte (BitVec.ofNat 64 (a+j)) = v.extractLsb' (8*j) 8) :
    s.getHalfword (BitVec.ofNat 64 a) = v := by
  let b := alignToDword (BitVec.ofNat 64 a)
  have ha : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have he : b.toNat = a-a%8 := by rw [alignToDword_toNat,ha]
  have h8 : b.toNat%8 = 0 := by rw [he];omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hj : i/8 < 2 := by omega
  have e := h (i/8) hj
  have g := getByte_aligned_eq s b h8 0 (a%8+i/8) (by omega) (by rw [he];omega)
  rw [show b.toNat + (8*0+(a%8+i/8)) = a+i/8 by rw [he];omega,
      show BitVec.ofNat 64 (8*0) = 0#64 from rfl, BitVec.add_zero] at g
  have eq := congrArg (fun u : Byte => u.getLsbD (i%8)) (g.symm.trans e)
  have hh : i%8 < 8 := Nat.mod_lt _ (by decide)
  simp only [extractByte_getLsbD,BitVec.getLsbD_extractLsb',hh,decide_true,Bool.true_and] at eq
  rw [show 8*(i/8)+i%8 = i by omega] at eq
  unfold MachineState.getHalfword extractHalfword
  simp only [BitVec.truncate_eq_setWidth,BitVec.getLsbD_setWidth,hi,decide_true,Bool.true_and,
    BitVec.getLsbD_ushiftRight,byteOffset_eq,ha]
  rw [show a%8 /2*16+i=(a%8+i/8)*8+i%8 by omega]
  exact eq

theorem verifyLength : verifyData.length = 16384 := by
  simp only [verifyData,common,alphabet,ro,List.length_append,List.length_replicate,unpack_len]

theorem initialVerify (msg : Message) (pk : PublicKey) (sig : Bytes 2755) :
    At (initialState candidate .verify (msg,pk,sig)) 16760832 verifyData := by
  have hb : 16760832 + verifyData.length + 8 < 2^64 := by rw [verifyLength];decide
  have hc : 16760832 + verifyData.length < 2^64 := by omega
  have h := At.loaded initialMachine 16760832 verifyData (by decide) hb
  have hm := h.writeLow hc 48 32 msg (by decide)
  have hp := hm.writeLow hc 32 16 pk (by decide)
  have hs := hp.writeLow hc 80 2755 sig (by decide)
  have db : dataBase (candidate.image .verify) = 16760832 := Verify.facts.2
  unfold initialState
  simp only [db]
  exact hs

theorem alphabetSign {s : MachineState} (h : At s 16736256 signData) : At s 16760832 alphabet := by
  have e := At.right (l := lut ++ List.replicate 3516 0#8) (r := common) h.left.left.left
  simp only [lut,List.length_append,List.length_replicate,List.length_ofFn] at e
  exact e.left

theorem alphabetVerify {s : MachineState} (h : At s 16760832 verifyData) : At s 16760832 alphabet :=
  h.left.left.left

theorem roVerify {s : MachineState} (h : At s 16760832 verifyData) : At s 16775792 ro := by
  have e := At.right (l := common ++ List.replicate 4736 0#8) (r := ro) h
  simp only [common,alphabet,List.length_append,List.length_replicate,unpack_len] at e
  exact e

theorem packedByte (a i j : Nat) (hj : j < 2) :
    BitVec.ofNat 8 (a >>> (8*(2*i+j))) =
      (BitVec.ofNat 16 (Alias29.Alphabet.word a i)).extractLsb' (8*j) 8 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,BitVec.extractLsb'_toNat,BitVec.toNat_ofNat,
      Alias29.Alphabet.word,Nat.mod_mod, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      show 8*(2*i+j) = 16*i+8*j by omega,pow_add,← Nat.div_div_eq_div_mul]
  generalize a/2^(16*i)=q
  rcases show j=0 ∨ j=1 by omega with rfl|rfl <;> omega

theorem packedHalf {s : MachineState} {a b n : Nat} (h : At s b (unpack 8 (2*n) a))
    (hal : b % 2 = 0) (hb : b+2*n < 2^64) (i : Nat) (hi : i < n) :
    s.getHalfword (BitVec.ofNat 64 (b+2*i)) = BitVec.ofNat 16 (Alias29.Alphabet.word a i) := by
  refine word16 _ _ _ (by omega) (by omega) ?_
  intro j hj
  rw [Nat.add_assoc,h _ (by rw [unpack_len];omega)]
  simp only [unpack,List.getElem_ofFn]
  exact packedByte a i j hj
#print axioms initialVerify
#print axioms packedHalf
end Alias29.Images
