import Alias29Load
import Alias29Images
namespace Alias29.Images
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxHeartbeats 250000
set_option maxRecDepth 3200

def At (s : MachineState) (base : Nat) (xs : List Byte) :=
  ∀ j : Nat, ∀ h : j < xs.length, s.getByte (BitVec.ofNat 64 (base+j)) = xs[j]

theorem At.left {s : MachineState} {b : Nat} {l r : List Byte} (h : At s b (l++r)) :
    At s b l := by
  intro i hi
  have hi' : i < (l++r).length := by rw [List.length_append];omega
  rw [h i hi',List.getElem_append_left hi]

theorem At.right {s : MachineState} {b : Nat} {l r : List Byte} (h : At s b (l++r)) :
    At s (b+l.length) r := by
  intro i hi
  have hi' : l.length+i < (l++r).length := by rw [List.length_append];omega
  rw [Nat.add_assoc,h _ hi', List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]

theorem At.loaded (s : MachineState) (base : Nat) (xs : List Byte) (hal : base%8 = 0)
    (hb : base + xs.length + 8 < 2^64) :
    At (s.writeBytesAsWords (BitVec.ofNat 64 base) xs) base xs := by
  intro i hi
  have e : (BitVec.ofNat 64 base).toNat = base := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have e' : BitVec.ofNat 64 (base+i) = BitVec.ofNat 64 base + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [e']
  exact getByte_writeBytesAsWords_eq _ _ _ (by rw [e,hal]) (by rw [e];exact hb) i hi

theorem At.writeLow {s : MachineState} {b : Nat} {xs : List Byte} (h : At s b xs)
    (hb : b+xs.length < 2^64) (a n : Nat) (v : Bytes n) (hv : a+n+8 ≤ b) :
    At (s.writeBytesAsWords (BitVec.ofNat 64 a) (bytes v)) b xs := by
  intro i hi
  have hm : (s.writeBytesAsWords (BitVec.ofNat 64 a) (bytes v)).getMem
      (alignToDword (BitVec.ofNat 64 (b+i))) = s.getMem (alignToDword (BitVec.ofNat 64 (b+i))) := by
    apply getMem_writeBytesAsWords_ne
    intro k hk he
    simp only [bytes,List.length_map,List.length_range] at hk
    have q := congrArg BitVec.toNat he
    rw [alignToDword_toNat, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show b+i < 2^64 by omega),Nat.mod_eq_of_lt (show a < 2^64 by omega),
      Nat.mod_eq_of_lt (show 8*k < 2^64 by omega),Nat.mod_eq_of_lt (show a+8*k < 2^64 by omega)] at q
    omega
  rw [←h i hi]
  unfold MachineState.getByte
  rw [hm]

theorem signLength : signData.length = 40960 := by
  simp only [signData,lut,common,alphabet,ms,ro,List.length_append,List.length_replicate,
      List.length_ofFn,unpack_len]

theorem initialSign (sk : SecretKey) (msg : Message) :
    At (initialState candidate .sign (sk,msg)) 16736256 signData := by
  have hb : 16736256 + signData.length + 8 < 2^64 := by rw [signLength];decide
  have hc : 16736256 + signData.length < 2^64 := by omega
  have h := At.loaded initialMachine 16736256 signData (by decide) hb
  have hs := h.writeLow hc 0 32 sk (by decide)
  have hm := hs.writeLow hc 48 32 msg (by decide)
  have db : dataBase (candidate.image .sign) = 16736256 := Sign.facts.2
  unfold initialState
  simp only [db]
  exact hm

theorem lutAt {s : MachineState} (h : At s 16736256 signData) : At s 16736256 lut :=
  h.left.left.left.left.left

theorem roAt {s : MachineState} (h : At s 16736256 signData) : At s 16775792 ro := by
  have e := At.right (l := lut ++ List.replicate 3516 0#8 ++ common ++ ms ++ List.replicate 256 0#8) (r := ro) h
  simp only [lut,common,alphabet,ms,List.length_append,List.length_replicate,List.length_ofFn,unpack_len] at e
  exact e
#print axioms initialSign
end Alias29.Images
