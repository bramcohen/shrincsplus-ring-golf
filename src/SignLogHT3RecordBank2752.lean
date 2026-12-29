import SignLogHT3RecordLinks2752
import SignLogHT3Cursor2752
import HT3WorkspaceFrame

/-! See docs/reduction/SignLogHT3RecordBank2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Walk.Bank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3
open TopBatch (Items read w small survivors)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

def atFrame (j : Nat) := 0x92000 + 64*j

def lower (j : Nat) :=
  if j ≤ 2 then 0xc0000 else if j = 3 then 0x13e438 else
  if j = 4 then 0x1bc870 else if j = 5 then 0x1d6c10 else 0x1ef860

def upper (j : Nat) := if j < 6 then lower (j+1) else 2^24

theorem separated {i j : Nat} (hi : i ≤ 5) (lt : i < j) : upper i ≤ lower j := by
  unfold upper lower
  split_ifs <;> omega

theorem limits (j : Nat) : 0xc0000 ≤ lower j ∧ upper j ≤ 2^24 := by
  unfold upper lower
  split_ifs <;> omega

def ReadyArray (s : MachineState) (j : Nat) :=
  ∀ d n, read s (atFrame j+48) = d → read s (atFrame j+52) = d+4*n →
    lower j ≤ d → d%4 = 0 → d+4*n ≤ 2^24 → ArrayIn s j d n

def Grid (s : MachineState) (j : Nat) :=
  let c := read s (atFrame j+28)
  c = 0 ∨ ∃ i, c = CursorCost.start (atFrame (2*j)) (read s (atFrame j+24)) s + 32*i

structure Live (entry s : MachineState) (q : Nat) : Prop where
  caller : Launch.CallerFrame entry s
  stack : s.getReg .x2 = 0x18d0
  area : ∀ j, 2 ≤ j → j < 824 → lower j ≤ listStart s j ∧
    listStart s j % 8 = 0 ∧ listEnd s j ≤ upper j
  links : Records s
  array : ∀ j, q < j → j ≤ 11 → ReadyArray s j
  complete : ∀ j, q < j → j ≤ 9 → read s (atFrame j+44) ≤ listEnd s j
  grid : ∀ j, 2 ≤ j → j ≤ q → j ≤ 4 → Grid s j

variable {s t entry : MachineState} {j q : Nat}

theorem Live.lists (v : Live entry s q) : Lists s := by
  intro i lo hi
  obtain ⟨a,b,c⟩ := v.area i lo hi
  obtain ⟨x,y⟩ := limits i
  exact ⟨by omega,b,c.trans y⟩

theorem start_read (s : MachineState) (hj : j < 824) :
    listStart s j = read s (atFrame j) := by
  have e := Loop.field s (atFrame j) (by unfold atFrame; omega) (by unfold atFrame; omega) 0
  rw [← TopSeek.first_eq,Nat.add_zero] at e
  have lt : read s (atFrame j) < 2^32 := (s.getWord32 _).isLt
  have lo : listStart s j < 2^32 := (extractWord32 _ _).isLt
  have h := congrArg BitVec.toNat e
  change ((extractWord32 (s.getMem (frame j)) 0).zeroExtend 64).toNat = _ at h
  rw [BitVec.zeroExtend,BitVec.toNat_setWidth,bv_ofNat_toNat_of_lt (by omega)] at h
  exact (Nat.mod_eq_of_lt (show listStart s j < 2^64 by omega)).symm.trans h

theorem end_read (s : MachineState) (hj : j < 824) :
    listEnd s j = read s (atFrame j+4) := by
  have e := Loop.field s (atFrame j) (by unfold atFrame; omega) (by unfold atFrame; omega) 4
  rw [TopSeek.word,show alignToDword (BitVec.ofNat 64 4) = 0#64 by decide,BitVec.add_zero] at e
  have lt : read s (atFrame j+4) < 2^32 := (s.getWord32 _).isLt
  have lo : listEnd s j < 2^32 := (extractWord32 _ _).isLt
  have h := congrArg BitVec.toNat e
  rw [BitVec.zeroExtend,BitVec.toNat_setWidth,bv_ofNat_toNat_of_lt (by omega)] at h
  exact (Nat.mod_eq_of_lt (show listEnd s j < 2^64 by omega)).symm.trans h

structure Growth (s t : MachineState) (j : Nat) : Prop where
  start : ∀ i, 2 ≤ i → i < 824 → listStart t i = listStart s i
  other : ∀ i, 2 ≤ i → i < 824 → i ≠ j → listEnd t i = listEnd s i
  grows : listEnd s j ≤ listEnd t j
  bound : listEnd t j ≤ upper j
  keep : ∀ p : Word, 0xc0000 ≤ p.toNat →
    (p.toNat < lower j ∨ upper j ≤ p.toNat) → t.getMem p = s.getMem p

theorem Growth.extend (g : Growth s t j) {i : Nat} (lo : 2 ≤ i) (hi : i < 824)
    (p : Word) (x : InList s i p) : InList t i p := by
  have le : listEnd s i ≤ listEnd t i := by
    by_cases eq : i = j
    · subst i; exact g.grows
    exact (g.other i lo hi eq).ge
  obtain ⟨k,eq,room⟩ := x
  exact ⟨k,by rw [g.start i lo hi,eq],by rw [g.start i lo hi]; exact room.trans le⟩

theorem Growth.records (g : Growth s t j) (v : Live entry s q)
    (hi : j ≤ 5) (new : Links t j) : Records t := by
  intro i lo bound p hp b hb
  by_cases eq : i = j
  · subst i; exact new p hp b hb
  have high : i < 824 := by omega
  have old : InList s i p := by
    unfold InList at hp
    rw [g.start i lo high,g.other i lo high eq] at hp
    exact hp
  have keep : t.getMem (p+16) = s.getMem (p+16) := by
    obtain ⟨k,pos,room⟩ := old
    obtain ⟨a,_,c⟩ := v.area i lo high
    obtain ⟨x,y⟩ := limits i
    have off : (p+16).toNat = p.toNat+16 := by
      rw [BitVec.toNat_add,show (16 : Word).toNat = 16 from rfl,Nat.mod_eq_of_lt (by omega)]
    apply g.keep _ (by omega)
    rcases lt_or_gt_of_ne eq with h|h
    · have := separated (by omega : i ≤ 5) h; omega
    · have := separated hi h; omega
  rw [keep]
  exact g.extend (by omega) (by omega) _ (v.links i lo bound p old b hb)

#print axioms start_read
#print axioms end_read
#print axioms Growth.extend
#print axioms Growth.records
end Alias29.U2752.SignerLog.HT3Walk.Bank
