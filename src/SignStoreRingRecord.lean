import SignStoreRingMeta

/-! A complete metadata record, using the packed format of
Alias29RingStore. The degree and cap loads can be unaligned. -/
namespace Alias29.U2752.Signer.Scan.Stores.RingMeta
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

def slot (i : Nat) : Word := BitVec.ofNat 64 (5184 + 8*i)
def capAt (i : Nat) : Word := BitVec.ofNat 64 (0xfffd38 + i)
def digitAt (i : Nat) : Word := BitVec.ofNat 64 (5120 + i)

def fields (old x y b : Word) :=
  replaceByte (replaceHalfword (replaceHalfword old 0 (x.truncate 16)) 1 (y.truncate 16)) 4 (b.truncate 8)

def packed (old x y b : Word) (c d : BitVec 8) :=
  replaceByte (replaceByte (fields old x y b) 5 c) 6 d

structure Cursor (s : MachineState) (i : Nat) : Prop where
  addr : s.getReg .x8 = slot i
  index : s.getReg .x9 = BitVec.ofNat 64 i
  port : s.getReg .x10 = 4096#64
  table : s.getReg .x24 = 0xfffd38#64
  limit : s.getReg .x25 = 46#64

variable {s t : MachineState} {i j : Nat}

theorem slot_nat (hi : i < 46) : (slot i).toNat = 5184 + 8*i := by
  rw [slot,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

private theorem aligned (hi : i < 46) : (slot i).toNat % 8 = 0 := by
  rw [slot_nat hi]; omega

private theorem valid (hi : i < 46) (a : Word) (w : Nat) (h : a.toNat < 8)
    (hw : w = 1 ∨ w = 2 ∧ a.toNat%2 = 0) : accessValid (slot i + a) w = true := by
  apply accessValid_of_nat <;> rw [BitVec.toNat_add, slot_nat hi, Nat.mod_eq_of_lt
    (show 5184 + 8*i + a.toNat < 2^64 by omega)]
  · unfold MEMORY_BYTES; omega
  · rcases hw with rfl|⟨rfl,_⟩ <;> omega

theorem disjoint (hi : i < 46) (hj : j < 46) (x : Word) (f : x = capAt i ∨ x = digitAt i) :
    alignToDword x ≠ slot j := by
  intro he
  have hh := congrArg BitVec.toNat he
  rw [alignToDword_toNat,slot_nat hj] at hh
  rcases f with rfl|rfl <;> simp only [digitAt,capAt,BitVec.toNat_ofNat] at hh
  · rw [Nat.mod_eq_of_lt (show 16776504+i < 2^64 by omega)] at hh; omega
  · rw [Nat.mod_eq_of_lt (show 5120+i < 2^64 by omega)] at hh; omega

private theorem cut8 (b : BitVec 8) : (b.zeroExtend 64).truncate 8 = b := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem store_at {im : Image} (block : CodeAt im 0x69cc code)
    (hi : i < 46) (r : Cursor s i) (hp : s.pc = pc 28) :
    ∃ t, Steps im s 12 12 t ∧ t.pc = (if i+1 < 46 then pc 19 else pc 40) ∧
      Cursor t (i+1) ∧ RegsPreserved [.x8,.x9,.x27] s t ∧
      ∀ a, t.getMem a = if a = slot i then packed (s.getMem a) (s.getReg .x6)
          (s.getReg .x27) (s.getReg .x26) (s.getByte (capAt i)) (s.getByte (digitAt i))
        else s.getMem a := by
  obtain ⟨a,b,c,d,e⟩ := r
  have h := run_at block 28 4 shPair (by decide) s hp (by
    simp only [Result.obligs,shPair.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,a,aligned hi,true_and]
    repeat' first | constructor | exact valid hi _ _ (by decide) (by decide))
  let u := shPair.res.toState s
  have cap : u.getReg .x27 = capAt i := by
    change s.getReg .x24 + s.getReg .x9 = _
    rw [d,b,capAt,BitVec.ofNat_add]
  have j := readCap_at block u rfl (by
    rw [cap,add_zero]
    apply accessValid_of_nat <;> simp only [capAt,BitVec.toNat_ofNat,MEMORY_BYTES] <;> omega)
  have k := run_at block 33 2 sbCap (by decide) _ (show (read u 0).pc = pc 33 from rfl) (by
    have eq : (read u 0).getReg .x8 = slot i := a
    simp only [Result.obligs,sbCap.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,eq,aligned hi,true_and]
    exact valid hi _ _ (by decide) (by decide))
  let v := sbCap.res.toState (read u 0)
  have digit : v.getReg .x27 + 1024 = digitAt i := by
    change s.getReg .x10 + s.getReg .x9 + 1024 = _
    rw [b,c,add_right_comm,digitAt,BitVec.ofNat_add]
    rfl
  have l := readDigit_at block v rfl (by
    rw [digit]
    apply accessValid_of_nat <;> simp only [digitAt,BitVec.toNat_ofNat,MEMORY_BYTES] <;> omega)
  have m := run_at block 36 4 sbDigit (by decide) _ (show (read v 1024).pc = pc 36 from rfl) (by
    have eq : (read v 1024).getReg .x8 = slot i := a
    simp only [Result.obligs,sbDigit.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,eq,aligned hi,true_and]
    exact valid hi _ _ (by decide) (by decide))
  refine ⟨_,(((h.trans j).trans k).trans l).trans m,?_,?_,?_,?_⟩
  · change (if (s.getReg .x9+1#64).ult (s.getReg .x25) then pc 19 else pc 40) = _
    simp only [b,e,BitVec.ult,decide_eq_true_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
    split <;> split <;> first | rfl | omega
  · refine ⟨?_,?_,c,d,e⟩
    · change s.getReg .x8 + 8#64 = _
      rw [a,slot,slot,show 5184+8*(i+1) = 5184+8*i+8 by omega,BitVec.ofNat_add (x:=5184+8*i)]
    · change s.getReg .x9 + 1#64 = _
      rw [b,BitVec.ofNat_add]
  · intro r hr
    cases r <;> first | rfl | exact False.elim (hr (by decide))
  · have left (z) : u.getMem z = if z = slot i then fields (s.getMem z) (s.getReg .x6)
        (s.getReg .x27) (s.getReg .x26) else s.getMem z := by
      change (if z = s.getReg .x8 + 0#64 then fields (s.getMem (s.getReg .x8)) (s.getReg .x6)
        (s.getReg .x27) (s.getReg .x26) else s.getMem z) = _
      rw [a,BitVec.add_zero]
      split
      · next he => rw [he]
      · rfl
    have capByte : (read u 0).getReg .x27 = (s.getByte (capAt i)).zeroExtend 64 := by
      change (u.getByte (u.getReg .x27 + 0)).zeroExtend 64 = _
      rw [cap,add_zero,MachineState.getByte,left,if_neg (disjoint hi hi _ (.inl rfl))]; rfl
    have mid (z) : v.getMem z = if z = slot i then replaceByte (u.getMem z) 5 (s.getByte (capAt i))
        else u.getMem z := by
      change (if z = s.getReg .x8 + 0#64 then replaceByte (u.getMem (s.getReg .x8))
        5 (((read u 0).getReg .x27).truncate 8) else u.getMem z) = _
      rw [a,BitVec.add_zero,capByte,cut8]
      split
      · next he => rw [he]
      · rfl
    have digitByte : (read v 1024).getReg .x27 = (s.getByte (digitAt i)).zeroExtend 64 := by
      change (v.getByte (v.getReg .x27 + 1024)).zeroExtend 64 = _
      rw [digit,MachineState.getByte,mid,if_neg (disjoint hi hi _ (.inr rfl)),
        left,if_neg (disjoint hi hi _ (.inr rfl))]; rfl
    intro z
    change (if z = s.getReg .x8 + 0#64 then replaceByte (v.getMem (s.getReg .x8)) 6
      (((read v 1024).getReg .x27).truncate 8) else v.getMem z) = _
    rw [a,BitVec.add_zero,digitByte,cut8]
    split
    · next he => rw [he,mid,if_pos rfl,left,if_pos rfl]; rfl
    · next he => rw [mid,if_neg he,left,if_neg he]

theorem store (hi : i < 46) (r : Cursor s i) (hp : s.pc = pc 28) :
    ∃ t, Steps image s 12 12 t ∧ t.pc = (if i+1 < 46 then pc 19 else pc 40) ∧
      Cursor t (i+1) ∧ RegsPreserved [.x8,.x9,.x27] s t ∧
      ∀ a, t.getMem a = if a = slot i then packed (s.getMem a) (s.getReg .x6)
          (s.getReg .x27) (s.getReg .x26) (s.getByte (capAt i)) (s.getByte (digitAt i))
        else s.getMem a :=
  store_at code_at hi r hp

#print axioms store
end Alias29.U2752.Signer.Scan.Stores.RingMeta
