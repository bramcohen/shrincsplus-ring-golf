import Alias29Reloc
import Alias29StartBase

/-! See docs/reduction/SignLogHeadClear2752.md. -/
namespace Alias29.U2752.LogHeads
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1600000

def code : List (BitVec 32) :=
  [0x00000d13,0x01036403,0x00846483,0x04846403,0x04000693,
   0x0004b023,0x00043023,0x00848493,0x00840413,0xfff68693,0xfe0696e3,0x00008067]

def slot (p : Word) (i : Nat) := p + BitVec.ofNat 64 (8*i)
def Valid (p : Word) := ∀ i : Nat, i < 64 → accessValid (slot p i) 8 = true
def changed : List Reg := [.x8,.x9,.x13,.x26]

variable {s t u : MachineState} {im : Image} {p q : Word} {i : Nat}

theorem valid (align : p.toNat % 8 = 0) (room : p.toNat + 512 ≤ MEMORY_BYTES) : Valid p := by
  intro i hi
  have num : (slot p i).toNat = p.toNat + 8*i := by
    unfold MEMORY_BYTES at room
    rw [slot,BitVec.toNat_add,bv_ofNat_toNat_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  apply accessValid_of_nat <;> rw [num] <;> omega

structure Cleared (p q : Word) (i : Nat) (s t : MachineState) : Prop where
  zero : ∀ j, j < i → ∀ a, a = slot p j ∨ a = slot q j → t.getMem a = 0
  other : ∀ a, (∀ j, j < i → a ≠ slot p j ∧ a ≠ slot q j) → t.getMem a = s.getMem a

structure At (p q : Word) (i : Nat) (s : MachineState) : Prop where
  pc : s.pc = if i < 64 then 0x3bfc else 0x3c14
  left : s.getReg .x9 = slot p i
  right : s.getReg .x8 = slot q i
  counter : s.getReg .x13 = BitVec.ofNat 64 (64-i)

private def turn : Result :=
  (symRun {} ((code.drop 5).take 6) 0x3bfc 6).get (by decide +kernel)

private theorem turn_ok :
    symRun {} ((code.drop 5).take 6) 0x3bfc 6 = some turn := (Option.some_get _).symm

private theorem advance (p : Word) (i : Nat) : slot p i + 8 = slot p (i+1) := by
  rw [slot,slot,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl

private theorem branch_ne (s : MachineState) (x y : E) (a b : Word) :
    (E.ite .ne x y (.c a) (.c b)).eval s = if x.eval s = y.eval s then b else a := by
  by_cases h : x.eval s = y.eval s <;> simp [E.eval,CmpOp.eval,h]

private theorem oneTurn (atCode : CodeAt im 0x3be8 code) (v : Valid p) (w : Valid q)
    (cur : At p q i s) (hi : i < 64) :
    ∃ t, Steps im s 6 6 t ∧ At p q (i+1) t ∧ RegsPreserved changed s t ∧
      t.getReg .x26 = s.getReg .x26 ∧
      ∀ a, t.getMem a = if a = slot q i then 0 else if a = slot p i then 0 else s.getMem a := by
  have ok : turn.obligs s := by
    change accessValid (s.getReg .x8 + 0#64) 8 = true ∧ accessValid (s.getReg .x9 + 0#64) 8 = true
    rw [BitVec.add_zero,BitVec.add_zero,cur.left,cur.right]
    exact ⟨w i hi,v i hi⟩
  have dec : s.getReg .x13 + 18446744073709551615#64 = BitVec.ofNat 64 (64-(i+1)) := by
    rw [cur.counter,show 64-i = 64-(i+1)+1 by omega,BitVec.ofNat_add,BitVec.add_assoc]
    exact BitVec.add_zero _
  have small : BitVec.ofNat 64 (64-(i+1)) = 0 ↔ 64 ≤ i+1 := by
    rw [BitVec.toNat_eq,bv_ofNat_toNat_of_lt (by omega),show (0:Word).toNat = 0 from rfl]
    omega
  have run : Steps im s 6 6 (turn.toState s) :=
    symRun_sound turn_ok (CodeAt.sub atCode 5 6 (by decide)) s (cur.pc.trans (if_pos hi)) ok
  refine ⟨_,run,⟨?_,?_,?_,dec⟩,SymState.regsPreserved (st := turn.st) rfl s _,rfl,?_⟩
  · change turn.pc.eval s = _
    rw [show turn.pc = .ite .ne (.bin .add (.reg .x13) (.c 0xffffffffffffffff#64))
      (.c 0) (.c 0x3bfc) (.c 0x3c14) from rfl,branch_ne]
    change (if s.getReg .x13 + 18446744073709551615#64 = 0 then (0x3c14:Word) else 0x3bfc) = _
    simp only [dec,small]
    split <;> split <;> first | rfl | omega
  · change s.getReg .x9 + 8 = _
    rw [cur.left,advance]
  · change s.getReg .x8 + 8 = _
    rw [cur.right,advance]
  · intro a
    change (if a = s.getReg .x8 + 0#64 then (0:Word) else
      if a = s.getReg .x9 + 0#64 then 0 else s.getMem a) = _
    rw [BitVec.add_zero,BitVec.add_zero,cur.left,cur.right]

theorem loop (atCode : CodeAt im 0x3be8 code) (v : Valid p) (w : Valid q)
    (start : At p q 0 s) (hi : i ≤ 64) :
    ∃ t, Steps im s (6*i) (6*i) t ∧ At p q i t ∧ Cleared p q i s t ∧
      RegsPreserved changed s t ∧ t.getReg .x26 = s.getReg .x26 := by
  induction i with
  | zero =>
    exact ⟨s,.refl _,start,⟨fun j hj => by omega,fun _ _ => rfl⟩,RegsPreserved.refl _ _,rfl⟩
  | succ i ih =>
    obtain ⟨t,pre,cur,old,keep,flag⟩ := ih (by omega)
    obtain ⟨u,run,last,regs,eq,mem⟩ := oneTurn atCode v w cur hi
    rw [Nat.mul_succ]
    refine ⟨u,pre.trans run,last,⟨?_,?_⟩,fun r hr => (regs r hr).trans (keep r hr),eq.trans flag⟩
    · intro j hj a ha
      rw [mem]
      split_ifs with hq hp
      · rfl
      · rfl
      · refine old.zero j ?_ a ha
        by_contra h
        have same : j = i := by omega
        subst j
        exact ha.elim hp hq
    · intro a away
      obtain ⟨hp,hq⟩ := away i (by omega)
      rw [mem,if_neg hq,if_neg hp]
      exact old.other _ fun j hj => away j (by omega)

end Alias29.U2752.LogHeads
