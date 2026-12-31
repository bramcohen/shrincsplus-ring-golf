import Alias29StartBase
import Uniform2752UnrankWords
namespace Alias29.U2752.DigitScan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Rank.WordScan
set_option autoImplicit false
def code : List (BitVec 32) := [
 0x00000913,
 0x00369793,
 0x00f407b3,
 0x02080063,
 0x0126ee63,
 0x0007b883,
 0x01156c63,
 0x41150533,
 0x00190913,
 0xff878793,
 0xff0914e3,
 0x00080913,
 0x412686b3]
def clobber : List Reg := [.x10,.x13,.x15,.x17,.x18]
structure Frame (s u : MachineState) : Prop where
 regs : RegsPreserved clobber s u
 mem : ∀ w, u.getMem w = s.getMem w
def cursor (a : Nat) (v d : W) := BitVec.ofNat 64 a + ((v-d) <<< (3 : Nat))
structure Live (s u : MachineState) (a : Nat) (v d r : W) : Prop extends Frame s u where
 sum : u.getReg .x13 = v
 rank : u.getReg .x10 = r
 digit : u.getReg .x18 = d
 addr : u.getReg .x15 = cursor a v d
structure Output (s u : MachineState) (v : W) (p : W × W) : Prop extends Frame s u where
 pc : u.pc = s.pc + 52#64
 digit : u.getReg .x18 = p.1
 sum : u.getReg .x13 = v - p.1
 rank : u.getReg .x10 = p.2
def Readable (s : MachineState) (a : Nat) (t : Table) : Prop :=
 ∀ i (hi : i < 436), accessValid (BitVec.ofNat 64 (a + 8*i)) 8 = true ∧
   s.getMem (BitVec.ofNat 64 (a + 8*i)) = t[i]
variable {s u : MachineState} {a : Nat} {t : Table} {v d r : W}
theorem readable (aligned : a % 8 = 0) (fits : a + 8*436 ≤ MEMORY_BYTES)
  (word : ∀ i (hi : i < 436), s.getMem (BitVec.ofNat 64 (a + 8*i)) = t[i]) :
  Readable s a t := by
 intro i hi
 refine ⟨accessValid_of_nat _ _ ?_ ?_, word i hi⟩
 all_goals
  unfold MEMORY_BYTES at *
  rw [bv_ofNat_toNat_of_lt (by omega)]
  omega
theorem Live.bucket (l : Live s u a v d r) (row : Readable s a t)
  (small : v.toNat < 436) (le : d ≤ v) :
  accessValid (u.getReg .x15) 8 = true ∧ u.getMem (u.getReg .x15) = branch t v d := by
 have inside : (v-d).toNat < 436 := by rw [BitVec.toNat_sub_of_le le]; omega
 have scale : ((v-d) <<< (3 : Nat)) = BitVec.ofNat 64 (8*(v-d).toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, BitVec.toNat_ofNat]
 rw [l.addr, cursor, scale, ← BitVec.ofNat_add, l.mem, branch, if_pos le, lookup, dif_pos inside]
 exact row _ inside
theorem cursor_step (a : Nat) (v d : W) :
  cursor a v d + 0xfffffffffffffff8#64 = cursor a v (d+1#64) := by
 simp only [cursor, BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 3 = 8#64 from rfl,
  show 0xfffffffffffffff8#64 = -8#64 from rfl]
 ring_nf
 rfl
theorem Frame.extend (f : Frame s u) {st : SymState} {pc : Word}
  (reg : regFilePreserved clobber st.regs = true) (mem : st.mem = []) :
  Frame s (st.toState u pc) := by
 have same : ∀ i ∈ clobber, i ∈ clobber := fun _ h => h
 exact ⟨f.regs.trans (SymState.regsPreserved reg _ _) same same,
  fun i => (SymState.memEq_of_nil mem u pc i).trans (f.mem i)⟩
def hitCost (d : W) := 8 + 7*d.toNat
def cost (v : W) (width : Nat) (d : W) :=
 if d.toNat < width then hitCost d
 else 6 + 7*min width (v.toNat+1) + if v.toNat+1 < width then 1 else 0
theorem cost_le (v : W) (width : Nat) (d : W) (small : width ≤ 54) :
  cost v width d ≤ 384 := by
 unfold cost hitCost
 split_ifs <;> omega
#print axioms Live.bucket
#print axioms cursor_step
#print axioms cost_le
end Alias29.U2752.DigitScan
