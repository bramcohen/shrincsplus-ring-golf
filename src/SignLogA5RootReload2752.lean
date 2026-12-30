import SignLogA5ScanOffer2752
import TopSeekPartner
import TopSeekRows

/-! On a resumed root row, reload the supplier before the indexed scan.
See SignLogA5RootReload2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Reload
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000

variable {d : Height} {s t : MachineState}

private theorem entryCode (d : Height) : CodeAt image (loc d.seek 0) (part 0 1) := by
  cases d <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem joinCode (d : Height) : CodeAt image (loc d.seek 6) (part 6 9) := by
  cases d <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem drawCode (d : Height) : CodeAt image (loc d.seek 24) (part 24 9) := by
  cases d <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem advanceCode (d : Height) : CodeAt image (loc d.seek 51) (part 51 4) := by
  cases d <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

def enter (d : Height) (s : MachineState) := out d.seek 0 rootTest.res s
def join (d : Height) (s : MachineState) := out d.seek 6 children.res (enter d s)
def reload (d : Height) (s : MachineState) := out d.seek 24 starts.res (join d s)
def supply (s : MachineState) := first s (draw s) + ((field s 24 >>> (1 : Nat)) <<< (5 : Nat))

structure Active (d : Height) (s : MachineState) : Prop where
  pc : s.pc = d.seek
  node : s.getReg .x4 = 0x101040
  parent : s.getReg .x6 = 0x101040
  paid : s.getReg .x7 = 0
  live : field s 28 ≠ 0
  supplier : Span (draw s) 64
  opposite : Span (other s) 64

theorem Active.run (a : Active d s) :
    Steps image s 19 19 (reload d s) ∧ (reload d s).pc = d.seek+152 := by
  have pc : s.pc = loc d.seek 0 := by rw [loc,Nat.mul_zero,BitVec.add_zero]; exact a.pc
  have firstRun : Steps image s 1 1 (enter d s) :=
    symRun_reloc rootTest rfl (entryCode d) s pc trivial
  have p : (enter d s).pc = loc d.seek (if root s then 6 else 1) :=
    branch 0x1018 0x1004 rfl (by decide) (by decide)
  rw [if_pos (show root s = true by simp [root,a.node,a.parent])] at p
  have span : Span ((enter d s).getReg .x4) 64 := by
    change Span (s.getReg .x4) 64
    rw [a.node]; unfold Span; decide
  have secondRun : Steps image (enter d s) 9 9 (join d s) :=
    symRun_reloc children rfl (joinCode d) _ p (by
      simp only [Result.obligs,children.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
      exact ⟨span.load 28 (by decide) (by decide),span.load 16 (by decide) (by decide),
        span.1,span.load 24 (by decide) (by decide)⟩)
  have j : (join d s).pc = loc d.seek (if live (enter d s) then 24 else 15) :=
    branch 0x1048 0x1024 rfl (by decide) (by decide)
  have cur : live (enter d s) = true := bne_iff_ne.mpr a.live
  rw [if_pos cur] at j
  have left : Span ((join d s).getReg .x8) 64 := a.opposite
  have right : Span ((join d s).getReg .x9) 64 := a.supplier
  have thirdRun : Steps image (join d s) 9 9 (reload d s) :=
    symRun_reloc starts rfl (drawCode d) _ j (by
      simp only [Result.obligs,starts.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
      exact ⟨left.1,left.load 0 (by decide) (by decide),right.1,right.load 0 (by decide) (by decide)⟩)
  have z : (reload d s).pc = loc d.seek (if (join d s).getReg .x7 == 0 then 38 else 33) :=
    branch 0x1038 0x1024 rfl (by decide) (by decide)
  rw [if_pos (beq_iff_eq.mpr (show (join d s).getReg .x7 = 0 from a.paid))] at z
  exact ⟨(firstRun.trans secondRun).trans thirdRun,z⟩

theorem registers (d : Height) (s : MachineState) :
    (reload d s).getReg .x20 = supply s ∧ (reload d s).getReg .x13 = field s 24 ∧
    (reload d s).getReg .x14 = side (field s 24) ∧ (reload d s).mem = s.mem :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem advance (pc : s.pc = d.seek+204) (node : s.getReg .x4 = 0x101040) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = d.seek ∧ Write s t (incWord s) ∧
      t.getReg .x13 = s.getReg .x13 + 1 := by
  have valid : Span (s.getReg .x4) 64 := by rw [node]; unfold Span; decide
  have run := symRun_reloc increment rfl (advanceCode d) s pc (by
    simp only [Result.obligs,increment.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    exact ⟨valid.load 28 (by decide) (by decide),valid.1,valid.load 24 (by decide) (by decide)⟩)
  have back : (out d.seek 51 increment.res s).pc = loc d.seek 0 := dest (x := 0xf34) rfl (by decide)
  rw [loc,Nat.mul_zero,BitVec.add_zero] at back
  have mem (a : Word) : (out d.seek 51 increment.res s).getMem a =
      if a = stateAddr s then incWord s else s.getMem a := rfl
  refine ⟨_,run,back,⟨SymState.regsPreserved (st := increment.res.st) (by decide) s _,
    rfl,?_,?_⟩,rfl⟩
  · rw [mem,if_pos rfl]
  · intro a ne
    rw [mem,if_neg ne]

#print axioms Active.run
#print axioms registers
#print axioms advance
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Reload
