import Alias29TreeInput
namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 3800
set_option maxHeartbeats 125000

theorem Static.same {s t : MachineState} {sk : SecretKey} {m p : Nat} (h : Static s sk m p) (e : t.mem = s.mem) :
    Static t sk m p := by
  have eq : ∀ a b, At s a b → At t a b := by
    intro a b hb j hj
    rw [←hb j hj]
    unfold MachineState.getByte MachineState.getMem
    rw [e]
  exact ⟨eq _ _ h.seed, eq _ _ h.metadata,eq _ _ h.masks⟩

theorem above {s : MachineState} {xs : List Byte} (k : At s 0 xs) (bs : List Byte)
    (lk : xs.length = 32) (lm : bs.length = 32) :
    At (s.writeBytesAsWords (BitVec.ofNat 64 48) bs) 0 xs := by
  intro j hj
  rw [←k j hj]
  unfold MachineState.getByte
  rw [Startup.untouched s 48 bs _ (by rw [lm];decide) (Or.inl (by
    rw [alignToDword_toNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega))]

theorem seedLow (s : MachineState) (sk : SecretKey) (msg : Message) :
    At ((s.writeBytesAsWords 0 (bytes sk)).writeBytesAsWords 48 (bytes msg)) 0 (bytes sk) := by
  have lk : (bytes sk).length = 32 := by simp [bytes]
  have lm : (bytes msg).length = 32 := by simp [bytes]
  exact above (At.loaded s 0 (bytes sk) (by decide) (by rw [lk];decide)) (bytes msg) lk lm

theorem signStatic (sk : SecretKey) (msg : Message) :
    Static (initialState candidate .sign (sk,msg)) sk 16776176 16772976 := by
  have h := initialSign sk msg
  refine ⟨?_,signMeta h,signProfile h⟩
  unfold initialState
  exact seedLow (initialMachine.writeBytesAsWords _ _) sk msg

#print axioms signStatic
end Alias29.Images.Tree
