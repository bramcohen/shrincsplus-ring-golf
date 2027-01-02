import SignLogHeadSites2752
import SignStoreOwnerTree
import SignOwnerInventory
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Append (one)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {s : MachineState} {d : Height}

def commitWords : List (BitVec 32) := [0x02040813,0x01022223,0xe00380e3]

def committed (d : Height) (s : MachineState) :=
  (((s.setReg .x16 (s.getReg .x8+32)).setWord32 (s.getReg .x4+4)
    ((s.getReg .x8+32).truncate 32))).setPC (d.seek+72)

theorem commit_at (d : Height) : CodeAt SignerLog.image (d.seek+576) commitWords := by
  cases d <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem commit_step {im : Image} (site : CodeAt im (d.seek+576) commitWords)
    (pc : s.pc = d.seek+576) (valid : accessValid (s.getReg .x4+4) 4 = true)
    (paid : s.getReg .x7 = 0) : Steps im s 3 3 (committed d s) := by
  let a := (s.setReg .x16 (s.getReg .x8+32)).setPC (d.seek+576+4)
  have add : Steps im s 1 1 a := by
    refine one (m := .alu .x16 .add (.reg .x8) (.imm 32))
      (CodeAt.fetch_at site 0 _ rfl s (pc.trans (BitVec.add_zero _).symm)) rfl rfl ?_
    rw [Micro.exec,pc]
    rfl
  let b := (a.setWord32 (s.getReg .x4+4) ((s.getReg .x8+32).truncate 32)).setPC (d.seek+576+8)
  have store : Steps im a 1 1 b := by
    refine one (m := .store .w .x4 .x16 4) (CodeAt.fetch_at site 1 _ rfl a rfl) rfl rfl ?_
    rw [Micro.exec,StoreKind.width,show a.getReg .x4 = s.getReg .x4 from rfl,if_pos valid]
    cases d <;> rfl
  have branch : Steps im b 1 1 (committed d s) := by
    refine one (m := .branch .eq .x7 .x0 0xfffffffffffffe00)
      (CodeAt.fetch_at site 2 _ rfl b rfl) rfl rfl ?_
    change some (b.setPC (if s.getReg .x7 == 0#64 then b.pc+0xfffffffffffffe00 else b.pc+4)) = _
    have take : (s.getReg .x7 == 0#64) = true := by rw [paid]; rfl
    have dest : b.pc + 0xfffffffffffffe00 = d.seek+72 := by
      change d.seek+576+8+0xfffffffffffffe00 = d.seek+72
      cases d <;> decide
    rw [if_pos take,dest]
    rfl
  exact (add.trans store).trans branch
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Heap (Bounds Update endAt limitAt)
open Lazy (frame_nat record)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {s t : MachineState} {d : Height} {j n : Nat} {w : BitVec 32}

theorem write_end (hi : j < 128) (mem : t.mem = (s.setWord32 (framePtr j+4) w).mem)
    (value : w.toNat = endAt s j + 32) : Update s t j 1 := by
  have loc := frame_nat hi
  have off : (4 : Word).toNat = 4 := rfl
  have address : (framePtr j+4).toNat = (framePtr j).toNat+4 := by
    rw [BitVec.toNat_add_of_lt (by omega),off]
  have base : alignToDword (framePtr j+4) = framePtr j := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,address]
    omega
  have half : byteOffset (framePtr j+4) / 4 = 1 := by
    rw [byteOffset_eq,address]
    omega
  have read (a : Word) : t.getMem a = (s.setWord32 (framePtr j+4) w).getMem a :=
    congrFun mem a
  refine ⟨hi,?_,?_,?_⟩
  · rw [TopSeek.first,TopSeek.first,read,WordMem.setWord32_eq,base,half,
      MachineState.getMem_setMem_eq,(WordMem.extractWord32_replaceWord32_other _ _).2]
  · have last : t.getWord32 (framePtr j+4) = w := by
      have eq : t.getWord32 (framePtr j+4) =
          (s.setWord32 (framePtr j+4) w).getWord32 (framePtr j+4) := by
        rw [WordMem.getWord32_eq,WordMem.getWord32_eq,read]
      exact eq.trans (WordMem.getWord32_setWord32_same _ _ _)
    rw [endAt,TopSeek.word_eq_getWord32 (Lazy.frame_span hi).1,
      show BitVec.ofNat 64 4 = (4 : Word) from rfl,last,BitVec.zeroExtend,
      BitVec.toNat_setWidth_of_le (by decide),value,Nat.mul_one]
  · intro a _ _ ne _
    rw [read,WordMem.setWord32_eq,base]
    exact MachineState.getMem_setMem_ne ne

theorem committed_update (b : Bounds d s j n) (hi : j < 128)
    (node : s.getReg .x4 = framePtr j) (next : s.getReg .x8 = record s j n)
    (room : endAt s j < limitAt s j) : Update s (committed d s) j 1 := by
  have addr : (s.getReg .x8).toNat = endAt s j := by
    rw [next]
    exact ((b.records le_rfl).addr le_rfl).trans b.count
  have small := (b.room room).trans b.high
  have off : (32 : Word).toNat = 32 := rfl
  apply write_end (w := (s.getReg .x8+32).truncate 32) hi
  · rw [← node]
    rfl
  · rw [BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,BitVec.toNat_add_of_lt (by omega),
      addr,off,Nat.mod_eq_of_lt (by omega)]
end
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
