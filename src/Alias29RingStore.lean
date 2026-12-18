import Alias29RingTurn
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxHeartbeats 380000
set_option maxRecDepth 4200

def addr (i : Nat) : Word := BitVec.ofNat 64 (5184+8*i)
def capAt (i : Nat) : Word := BitVec.ofNat 64 (0xfffd38+i)
def digitAt (i : Nat) : Word := BitVec.ofNat 64 (5120+i)
def mix (old x y b : Word) :=
  replaceByte (replaceHalfword (replaceHalfword old 0 (x.truncate 16)) 1 (y.truncate 16)) 4 (b.truncate 8)
def packed (old x y b : Word) (c d : BitVec 8) := replaceByte (replaceByte (mix old x y b) 5 c) 6 d
def ready (s : MachineState) (i : Nat) := s.getReg .x8 = addr i ∧ s.getReg .x9 = BitVec.ofNat 64 i ∧
    s.getReg .x10 = 4096#64 ∧ s.getReg .x24 = 0xfffd38#64 ∧ s.getReg .x25 = 46#64
theorem aligned (i : Nat) (hi : i < 46) : (addr i).toNat % 8 = 0 := by
  rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 5184+8*i < 2^64 by omega)];omega
theorem valid (i : Nat) (hi : i < 46) (a : Word) (w : Nat) (h : a.toNat < 8)
    (hw : w = 1 ∨ w = 2 ∧ a.toNat%2 = 0) : accessValid (addr i + a) w = true := by
  apply accessValid_of_nat <;> rw [addr,BitVec.toNat_add,BitVec.toNat_ofNat]
  · unfold MEMORY_BYTES;omega
  · rcases hw with rfl|⟨rfl,_⟩ <;> omega

theorem diff {i : Nat} (hi : i < 46) (x : Word) (f : x = capAt i ∨ x = digitAt i) :
    alignToDword x ≠ addr i := by
  intro he
  have hh := congrArg BitVec.toNat he
  rw [alignToDword_toNat,addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 5184+8*i < 2^64 by omega)] at hh
  rcases f with rfl|rfl <;> simp only [digitAt,capAt,BitVec.toNat_ofNat] at hh
  · rw [Nat.mod_eq_of_lt (show 16776504+i < 2^64 by omega)] at hh;omega
  · rw [Nat.mod_eq_of_lt (show 5120+i < 2^64 by omega)] at hh;omega

theorem cut8 (b : BitVec 8) : (b.zeroExtend 64).truncate 8 = b := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]
theorem store {i : Nat} (s : MachineState) (hi : i < 46) (r : ready s i) (hp : s.pc = pc 43) :
    ∃ t, Steps Sign.image s 12 12 t ∧ t.pc = (if i+1 < 46 then pc 34 else pc 55) ∧
      ready t (i+1) ∧ RegsPreserved [.x8,.x9,.x27] s t ∧
      ∀ a, t.getMem a = if a = addr i then packed (s.getMem a) (s.getReg .x6)
          (s.getReg .x27) (s.getReg .x26) (s.getByte (capAt i)) (s.getByte (digitAt i))
        else s.getMem a := by
  obtain ⟨a,b,c,d,e⟩ := r
  have h := run 43 4 save (by decide) s hp (by
    simp only [Result.obligs,save.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,a,aligned i hi,true_and]
    repeat' first | constructor | exact valid i hi _ _ (by decide) (by decide))
  let u := save.res.toState s
  have p : u.getReg .x27 = capAt i := by
    change s.getReg .x24 + s.getReg .x9 = _
    rw [d,b,capAt,BitVec.ofNat_add]
  have j := readC u rfl (by rw [p,add_zero];apply accessValid_of_nat <;> simp only [capAt,BitVec.toNat_ofNat,MEMORY_BYTES] <;> omega)
  have k := run 48 2 saveC (by decide) _ (show (read u 0).pc = pc 48 from rfl) (by
    have eq : (read u 0).getReg .x8 = addr i := a
    simp only [Result.obligs,saveC.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,eq,aligned i hi,true_and]
    exact valid i hi _ _ (by decide) (by decide))
  let v := saveC.res.toState (read u 0)
  have q : v.getReg .x27 + 1024 = digitAt i := by
    change s.getReg .x10 + s.getReg .x9 + 1024 = _
    rw [b,c,add_right_comm,digitAt,BitVec.ofNat_add]
    rfl
  have l := readD v rfl (by rw [q];apply accessValid_of_nat <;> simp only [digitAt,BitVec.toNat_ofNat,MEMORY_BYTES] <;> omega)
  have m := run 51 4 saveD (by decide) _ (show (read v 1024).pc = pc 51 from rfl) (by
    have eq : (read v 1024).getReg .x8 = addr i := a
    simp only [Result.obligs,saveD.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,eq,aligned i hi,true_and]
    exact valid i hi _ _ (by decide) (by decide))
  refine ⟨_,(((h.trans j).trans k).trans l).trans m,?_,?_,?_,?_⟩
  · change (if (s.getReg .x9+1#64).ult (s.getReg .x25) then pc 34 else pc 55) = _
    simp only [b,e,BitVec.ult,decide_eq_true_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
    split <;> split <;> first | rfl | omega
  · refine ⟨?_,?_,c,d,e⟩
    · change s.getReg .x8 + 8#64 = _
      rw [a,addr,addr,show 5184+8*(i+1) = 5184+8*i+8 by omega,BitVec.ofNat_add (x:=5184+8*i)]
    · change s.getReg .x9 + 1#64 = _
      rw [b,BitVec.ofNat_add]
  · intro r hr
    cases r <;> first | rfl | exact False.elim (hr (by decide))
  · have w (z) : u.getMem z = if z = addr i then mix (s.getMem z) (s.getReg .x6) (s.getReg .x27) (s.getReg .x26) else s.getMem z := by
      change (if z = s.getReg .x8 + 0#64 then mix (s.getMem (s.getReg .x8)) (s.getReg .x6) (s.getReg .x27) (s.getReg .x26) else s.getMem z) = _
      rw [a,BitVec.add_zero]
      split
      · next he => rw [he]
      · rfl
    have l1 : (read u 0).getReg .x27 = (s.getByte (capAt i)).zeroExtend 64 := by
      change (u.getByte (u.getReg .x27 + 0)).zeroExtend 64 = _
      rw [p,add_zero,MachineState.getByte,w,if_neg (diff hi _ (Or.inl rfl))];rfl
    have w' (z) : v.getMem z = if z = addr i then replaceByte (u.getMem z) 5 (s.getByte (capAt i)) else u.getMem z := by
      change (if z = s.getReg .x8 + 0#64 then replaceByte (u.getMem (s.getReg .x8)) 5 (((read u 0).getReg .x27).truncate 8) else u.getMem z) = _
      rw [a,BitVec.add_zero,l1,cut8]
      split
      · next he => rw [he]
      · rfl
    have l2 : (read v 1024).getReg .x27 = (s.getByte (digitAt i)).zeroExtend 64 := by
      change (v.getByte (v.getReg .x27 + 1024)).zeroExtend 64 = _
      rw [q,MachineState.getByte,w',if_neg (diff hi _ (Or.inr rfl)),w,if_neg (diff hi _ (Or.inr rfl))];rfl
    intro z
    change (if z = s.getReg .x8 + 0#64 then replaceByte (v.getMem (s.getReg .x8)) 6 (((read v 1024).getReg .x27).truncate 8) else v.getMem z) = _
    rw [a,BitVec.add_zero,l2,cut8]
    split
    · next he => rw [he,w',if_pos rfl,w,if_pos rfl];rfl
    · next he => rw [w',if_neg he,w,if_neg he]
#print axioms store
end Alias29.Images.Ring
