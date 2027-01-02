import VerifierPlainCode
import VerifierPlainWords
import VerifierPlainMask

/-! At the loop head, the completed endpoint bank is a dense prefix.
The tree in x14 becomes available at the first mark load. -/
namespace Alias29.U2752.Verifier.Plain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen hiding row
open PairWrite (Ends src high)
open LayerDraw (row partAt)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

def scratch : List Reg :=
  [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x18,.x29,.x30,.x31]
def clobber := [.x1,.x9,.x24,.x25] ++ scratch

structure Live (o u : MachineState) (l : Fin 4) (ys : Ends) (i : Nat) : Prop where
  pc : u.pc = if i < (layer l.val).plain then 8936 else 9212
  ix : u.getReg .x25 = BitVec.ofNat 64 i
  saved : u.getReg .x1 = o.getReg .x23
  selector : u.getReg .x9 = o.getReg .x4 + 192
  treeWord : 0 < i → u.getReg .x14 = o.getReg .x27
  lo : ∀ j < i, u.getMem (src j 0) = (ys j).extractLsb' 0 64
  mid : ∀ j < i, u.getMem (src j 8) = (ys j).extractLsb' 64 64
  mask : ∀ j < i, bit (u.getReg .x24) j = high (ys j)
  small : (u.getReg .x24).toNat < 2^i
  regs : RegsPreserved clobber o u
  mem : ∀ p : Word, p.toNat < 4096 ∨ 4192 ≤ p.toNat →
    p.toNat < 5648 ∨ 5648+16*i ≤ p.toNat → u.getMem p = o.getMem p

variable {s t o u : MachineState} {l : Fin 4} {v : Draw.Entry l.val} {xs ys : Ends} {i : Nat}

theorem setup (d : Input s t o l v xs) (ys : Ends) :
    ∃ u, Steps image o 4 4 u ∧ Live o u l ys 0 := by
  have step := symRun_sound init (partAt 186 4 (by decide)) o d.pc trivial
  have pos : 0 < (layer l.val).plain := lt_of_lt_of_le (by decide) (size l).1
  refine ⟨_,step,⟨?_,rfl,rfl,rfl,fun h => False.elim (by omega),
    fun j hj => False.elim (by omega), fun j hj => False.elim (by omega),
    fun j hj => False.elim (by omega),?_,?_,fun _ _ _ => rfl⟩⟩
  · rw [if_pos pos]; rfl
  · exact (by decide : (0#64).toNat < 2^0)
  · exact SymState.regsPreserved (st := init.res.st) (by decide) o _

theorem Live.read (a : Live o u l ys i) (hi : i ≤ (layer l.val).plain)
    (p : Word) (lo : 8192 ≤ p.toNat) : u.getMem p = o.getMem p := by
  have := (size l).2
  exact a.mem p (by omega) (by omega)

theorem Live.rows (a : Live o u l ys i) (hi : i ≤ (layer l.val).plain)
    (h : LayerDraw.Rows o) : LayerDraw.Rows u := by
  apply h.keep
  intro p lo _
  have low : 8192 ≤ Verifier.rows := by decide
  exact a.read hi p (low.trans lo)

end Alias29.U2752.Verifier.Plain
