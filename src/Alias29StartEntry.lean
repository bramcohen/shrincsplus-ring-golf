import Alias29StartReady
namespace Alias29.Images.Startup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 4400
set_option maxHeartbeats 130000

theorem untouched (s : MachineState) (base : Nat) (bs : List Byte) (a : Word)
    (hb : base+bs.length < 2^64) (hx : a.toNat < base ∨ base+bs.length ≤ a.toNat) :
    (s.writeBytesAsWords (BitVec.ofNat 64 base) bs).getMem a = s.getMem a := by
  apply getMem_writeBytesAsWords_ne
  intro k hk he
  have q := congrArg BitVec.toNat he
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show base < 2^64 by omega),
    Nat.mod_eq_of_lt (show 8*k < 2^64 by omega),Nat.mod_eq_of_lt (show base+8*k < 2^64 by omega)] at q
  omega

theorem zeroRange (sk : SecretKey) (msg : Message) (a : Word)
    (hl : 80 ≤ a.toNat) (hh : a.toNat < 16736256) :
    (initialState candidate .sign (sk,msg)).getMem a = 0 := by
  have db : dataBase (candidate.image .sign) = 16736256 := Sign.facts.2
  unfold initialState
  simp only [db]
  change (((initialMachine.writeBytesAsWords (BitVec.ofNat 64 16736256) signData).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).getMem a = 0
  have ms : (bytes msg).length = 32 := by simp [bytes]
  have ks : (bytes sk).length = 32 := by simp [bytes]
  rw [untouched _ 48 _ _ (by rw [ms];decide) (by rw [ms];omega),
      untouched _ 0 _ _ (by rw [ks];decide) (by rw [ks];omega),
      untouched _ 16736256 _ _ (by rw [signLength];decide) (.inl hh)]
  rfl

structure TreeCall (s t : MachineState) : Prop where
  pc : t.pc = Sign.PC_CODE_ht_tree
  ret : t.getReg .x1 = 4136#64
  sp : t.getReg .x2 = s.getReg .x2
  layer : t.getReg .x10 = 3
  index : t.getReg .x11 = 0
  heap : t.getReg .x12 = 327680
  left : t.getReg .x13 = -1
  right : t.getReg .x14 = -1
  metaPtr : t.getReg .x15 = 16776176
  profile : t.getReg .x16 = 16772976
  mem : t.mem = s.mem

theorem entry (s : MachineState) (hp : s.pc = 4096#64) :
    Steps Sign.image s 10 10 (st0 s) ∧ TreeCall s (st0 s) :=
  ⟨run0 s hp True.intro,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem branch (u : MachineState) (hp : u.pc = 4136#64) :
    Steps Sign.image u 1 1 (st10 u) ∧
      (st10 u).pc = (if u.getReg .x10 = 0#64 then 5204#64 else 4140#64) ∧
      (st10 u).mem = u.mem ∧ (st10 u).getReg .x2 = u.getReg .x2 := by
  refine ⟨run10 u hp True.intro,?_,rfl,rfl⟩
  simp only [st10,Result.toState_pc,b10.res,E.eval,CmpOp.eval,beq_iff_eq]

#print axioms zeroRange
#print axioms entry
#print axioms branch
end Alias29.Images.Startup
