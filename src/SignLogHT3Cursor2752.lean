import HT3ResumeKeygen2752

/-! See docs/reduction/SignLogHT3Cursor2752.md. -/
namespace Alias29.U2752.HT3.CursorCost
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (read w small read_congr)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

def addr (kid i : Nat) := if TopSeek.side (w i) = 0 then kid+64 else kid

def start (kid i : Nat) (s : MachineState) := read s (addr kid i)

def reserve (base ptr : Nat) := if ptr = 0 then 0 else (base-ptr)/8

def credit (kid i cur : Nat) (s : MachineState) := reserve (start kid i s) cur

variable {s t : MachineState} {kid i ptr base j : Nat}

theorem addr_eq (kid i : Nat) :
    w kid + (TopSeek.offset (w i) ^^^ 64) = w (addr kid i) := by
  have low : (w i &&& (1 : Word)) =
      BitVec.setWidth 64 (BitVec.ofBool ((w i).getLsbD 0)) :=
    BitVec.and_one_eq_setWidth_ofBool_getLsbD
  unfold addr TopSeek.offset TopSeek.side
  rw [low]
  cases (w i).getLsbD 0
  · exact bv_ofNat_add kid 64
  · exact BitVec.add_zero _

theorem first (p : Nat) (hi : p+4 ≤ 2^24) (al : p%8=0) :
    (TopSeek.first s (w p)).toNat = read s p := by
  have lt : read s p < 2^32 := (s.getWord32 _).isLt
  rw [TopSeek.first_eq,Loop.field s p al (by omega) 0,Nat.add_zero,bv_ofNat_toNat_of_lt (by omega)]

theorem selected (baseEq : TopSeek.field s 16 = w kid) (ix : TopSeek.field s 24 = w i)
    (al : kid%8=0) (hi : kid+68 ≤ 2^24) :
    (TopSeek.first s (TopSeek.other s)).toNat = start kid i s := by
  rw [TopSeek.other,baseEq,ix,addr_eq]
  exact first _ (by unfold addr; split <;> omega) (by unfold addr; split <;> omega)

theorem moved (mem : t.mem = s.mem) (kid i : Nat) : start kid i t = start kid i s :=
  read_congr mem _

theorem bounded (left : read s kid ≤ 2^24) (right : read s (kid+64) ≤ 2^24) :
    credit kid i ptr s ≤ 2097152 := by
  unfold credit reserve start addr
  split_ifs <;> omega

theorem clip (ix : s.getReg .x13 = w i) (lt : i < 2984)
    (bit : s.getReg .x14 = 0 ∨ s.getReg .x14 = 1) :
    (TopSeek.clipped s).toNat ≤ (TopSeek.startAt s .x8).toNat + 32*1492 := by
  have dist : (TopSeek.displacement s).toNat = i/2*32 := by
    rw [TopSeek.displacement,ix,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,
      small (by omega),Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
  have side : (s.getReg .x14 <<< (5 : Nat)).toNat ≤ 32 := by
    rcases bit with h|h <;> rw [h] <;> decide
  have bound : (TopSeek.limit s).toNat ≤ (TopSeek.startAt s .x8).toNat + 32*1492 := by
    rw [TopSeek.limit,BitVec.toNat_add,BitVec.toNat_add]
    exact (Nat.mod_le _ _).trans (Nat.add_le_add_right (Nat.mod_le _ _) _ |>.trans (by omega))
  unfold TopSeek.clipped
  split
  · rename_i a
    simp [TopSeek.within,BitVec.ult] at a
    omega
  · exact bound

theorem hit (lt : ptr + 32*j < base + 32*1492) :
    4*j + 9 + reserve base (ptr + 32*j + 32) ≤ 6000 + (base-ptr)/8 := by
  unfold reserve
  split <;> omega

theorem miss (le : j = 0 ∨ ptr + 32*j ≤ base + 32*1492 + 31) :
    4*j + 5 ≤ 6000 + (base-ptr)/8 := by omega

open TopCombine (loc)

inductive Scan (b : Word) (s : MachineState) : MachineState → Nat → Prop
  | exhausted {t : MachineState} {j : Nat} (here : t.pc = loc b 141)
      (e : TopSeek.Write s t (TopSeek.incWord s))
      (bound : j = 0 ∨ (s.getReg .x16).toNat + 32*j ≤ (s.getReg .x22).toNat + 31) :
      Scan b s t (4*j+5)
  | found {t : MachineState} {i : Nat} (here : t.pc = TopSeek.loc (loc b 141) 99)
      (e : TopSeek.Write s t (replaceWord32 (s.getMem (TopSeek.stateAddr s)) 1
        ((TopSeek.slot s i + 32).truncate 32)))
      (x : t.getReg .x17 = if s.getReg .x14 != 0 then TopSeek.slot s i else s.getReg .x20)
      (y : t.getReg .x18 = if s.getReg .x14 != 0 then s.getReg .x20 else TopSeek.slot s i)
      (bound : (s.getReg .x16).toNat + 32*i < (s.getReg .x22).toNat)
      (fit : (s.getReg .x16).toNat + 32*i + 32 ≤ 2^24) : Scan b s t (4*i+9)

theorem scan {im : Image} {b : Word} (code : Matched.Blocks im b)
    (pc : s.pc = TopSeek.loc (loc b 141) 39) (span : TopSeek.Span (s.getReg .x4) 64)
    (ptr : (s.getReg .x16).toNat % 8 = 0 ∧ (s.getReg .x16).toNat ≤ 2^24)
    (stop : (s.getReg .x22).toNat + 32 ≤ 2^24 ∨
      ((s.getReg .x22).toNat ≤ 2^24 ∧
        (s.getReg .x22).toNat % 32 = (s.getReg .x16).toNat % 32)) :
    ∃ t k, Steps im s k k t ∧ Scan b s t k := by
  let k := ((s.getReg .x22).toNat + 31 - (s.getReg .x16).toNat)/32
  have addr (i : Nat) (hi : i ≤ k) : (TopSeek.slot s i).toNat = (s.getReg .x16).toNat + 32*i := by
    unfold k at hi
    rw [TopSeek.slot,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 32*i < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  have present (i : Nat) (hi : i < k) : TopSeek.Present s i := by
    simp only [TopSeek.Present,BitVec.ult,decide_eq_true_eq,TopSeek.Span,MEMORY_BYTES,addr i hi.le]
    unfold k at hi
    omega
  by_cases hit : ∃ i < k, s.getReg .x21 = TopSeek.label s (TopSeek.slot s i)
  · let i := Nat.find hit
    obtain ⟨hi,eq⟩ := Nat.find_spec hit
    have prev : TopSeek.Skipped s i := fun j hj =>
      ⟨present j (lt_trans hj hi),fun e => Nat.find_min hit hj ⟨lt_trans hj hi,e⟩⟩
    obtain ⟨t,run,here,e,x,y⟩ := TopSeek.found code.scan pc span prev (present i hi) eq
    unfold k at hi
    exact ⟨t,_,run,.found here e x y (by omega) (by omega)⟩
  · have prev : TopSeek.Skipped s k := fun i hi => ⟨present i hi,fun e => hit ⟨i,hi,e⟩⟩
    have done : (TopSeek.slot s k).ult (s.getReg .x22) = false := by
      simp only [BitVec.ult,addr k le_rfl,decide_eq_false_iff_not]
      unfold k
      omega
    obtain ⟨t,run,here,e,_⟩ := TopSeek.exhausted_range code.scan pc span prev done
    exact ⟨t,_,run,.exhausted here e (by unfold k; omega)⟩

#print axioms selected
#print axioms clip
#print axioms hit
#print axioms miss
#print axioms scan
end Alias29.U2752.HT3.CursorCost
