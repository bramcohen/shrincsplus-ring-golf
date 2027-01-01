import SignHT3Path
import SignLowerPath
import SignLookupTable

/-! The seven halfword tables used by path() in the signing image. -/
namespace Alias29.U2752.Signer.Scan.PathData
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

/-- In memory order, including the special zero at the top of HT3. -/
def row : Nat → List Nat
  | 0 => [124,512,512,128,128,32,16,16]
  | 1 => [78,512,512,256,131,32,17,16,1]
  | 2 => [90,512,512,128,120,32,32,8]
  | 3 => [0,256,128,56,32,16,16,1]
  | 4 => [128,512,512,256]
  | 5 => [128,512,512,16,256]
  | 6 => [128,512,512,16,16,256]
  | _ => []

def val (k i : Nat) := (row k)[i]?.getD 0
def addr (k i : Nat) := 0xffb300 + 32*k + 2*i
def Table (s : MachineState) := ∀ k, k < 7 → ∀ i, i < (row k).length →
  s.getHalfword (HT3.word (addr k i)) = BitVec.ofNat 16 (val k i)

private theorem width (k : Nat) (hk : k < 7) : (row k).length ≤ 9 := by
  interval_cases k <;> decide

private theorem half (s : MachineState) (a : Nat) (v : BitVec 16) (hal : a%2=0)
    (hb : a+2 < 2^64) (h : ∀ j < 2, s.getByte (BitVec.ofNat 64 (a+j)) = v.extractLsb' (8*j) 8) :
    s.getHalfword (BitVec.ofNat 64 a) = v := by
  let b := alignToDword (BitVec.ofNat 64 a)
  have ha : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have he : b.toNat = a-a%8 := by rw [alignToDword_toNat,ha]
  have h8 : b.toNat%8 = 0 := by rw [he];omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have e := h (i/8) (by omega)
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

private theorem check (xs : List Nat) (hb : 83 < xs.length)
    (ok : ∀ k : Fin 7, ∀ i : Fin 9, i.val < (row k.val).length → ∀ j : Fin 2,
      BitVec.ofNat 8 (xs[83] >>> (8*(32*k.val+2*i.val+j.val))) =
        (BitVec.ofNat 16 (val k.val i.val)).extractLsb' (8*j.val) 8)
    (k i j : Nat) (hk : k < 7) (hi : i < (row k).length) (hj : j < 2) :
    (xs.flatMap dataBlock)[0x5300 + 32*k+2*i+j]? =
      some ((BitVec.ofNat 16 (val k i)).extractLsb' (8*j) 8) := by
  have lim := width k hk
  rw [show 0x5300 + 32*k+2*i+j = 256*83+(32*k+2*i+j) by omega,
    dataBlock_get xs _ _ hb (by omega)]
  exact congrArg some (ok ⟨k,hk⟩ ⟨i,by omega⟩ hi ⟨j,hj⟩)

theorem bytes (k i j : Nat) (hk : k < 7) (hi : i < (row k).length) (hj : j < 2) :
    image.data[0x5300 + 32*k+2*i+j]? =
      some ((BitVec.ofNat 16 (val k i)).extractLsb' (8*j) 8) := by
  refine check _ ?_ ?_ k i j hk hi hj
  · decide
  · decide +kernel

theorem loaded (input : ShrincsGolf.Input legacy2752.sizes .sign) :
    Table (initialState legacy2752 .sign input) := by
  intro k hk i hi
  have lim := width k hk
  refine half _ _ _ (by unfold addr; omega) (by unfold addr; omega) ?_
  intro j hj
  have ix : 0x5300+32*k+2*i+j < image.data.length := by rw [data_length];omega
  have b := bytes k i j hk hi hj
  rw [List.getElem?_eq_getElem ix,Option.some.injEq] at b
  rw [show addr k i + j = 0xff6000+(0x5300+32*k+2*i+j) by unfold addr;omega, initial_data input _ ix,b]

theorem Table.transfer {s t : MachineState} (h : Table s)
    (keep : ∀ a : Word, 0xffb300 ≤ a.toNat → a.toNat < 0xffb3d0 → t.getMem a = s.getMem a) :
    Table t := by
  intro k hk i hi
  have lim := width k hk
  have len : k = 6 → i < 6 := by
    rintro rfl; exact hi
  have eq := h k hk i hi
  unfold MachineState.getHalfword at eq ⊢
  rw [keep]
  · exact eq
  all_goals
    rw [alignToDword_toNat,HT3.word,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show addr k i < 2^64 by unfold addr;omega)]
    unfold addr
    omega

theorem from_keeps (input : ShrincsGolf.Input legacy2752.sizes .sign) {s : MachineState}
    (keep : Stores.Keeps (initialState legacy2752 .sign input) s) : Table s :=
  (loaded input).transfer fun a lo _ => keep a (.inr (.inr (by omega)))

theorem Table.top {s : MachineState} (t : Table s) : HT3.Table s := by
  intro i hi
  have get := t 3 (by decide) (i+1) (by change i+1 < 8; omega)
  unfold HT3.modAt HT3.tab
  rw [show 0xffb362 + 2*i = addr 3 (i+1) by unfold addr; omega, get]
  interval_cases i <;> decide

theorem Table.lower {s : MachineState} (t : Table s) (l : Lower.Layer) :
    Lower.Table l s := by
  intro i hi
  let k := Lower.byLayer l 2 1 0
  have len : (row k).length = Lower.byLayer l 8 9 8 := by cases l <;> rfl
  have get := t k (by unfold k; cases l <;> decide) i (by rw [len]; exact hi)
  have addr_eq : Lower.modBase l + 2*i = addr k i := by cases l <;> rfl
  unfold Lower.modAt Lower.tab
  rw [addr_eq,get]
  unfold k
  cases l <;> simp only [Lower.byLayer] at hi <;> interval_cases i <;> decide

#print axioms Table.top
#print axioms Table.lower
#print axioms loaded
end Alias29.U2752.Signer.Scan.PathData
