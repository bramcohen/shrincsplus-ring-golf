import SignLogMenuSeek2752
import SignLogRingTwinClear2752

/-! Track the three copied regions from one specific clear state through
the menu and the tree installer. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height OutsideMenu OutsideTree)
open Stores.Owner.LogRows (Dispatched Beyond dispatch)
open Stores.Menu (AtSeek Parameters)
open Attached.Route (OwnerInputs)
open RowWindow (Charge)
open RingRows.LogCharge (AtClear)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
variable {s t u v : MachineState} {d : Height}

structure KeptCopy (s t : MachineState) : Prop where
  inputs : OwnerInputs s t
  labels : ∀ a : Word, 0x44000 ≤ a.toNat → a.toNat < 0x48000 → t.getMem a = s.getMem a

theorem installed (first : AtSelect d s u) (second : Dispatched d u t) : KeptCopy s t := by
  obtain ⟨w,tree,_,_,_,_,mem⟩ := second.tree
  have keep (x : Word) (ne : x ≠ 0x18f8) (packet : x ≠ 0x2008)
      (region : x.toNat < 0x80000 ∨ 0xff6000 ≤ x.toNat) : t.getMem x = s.getMem x :=
    (tree.frame x ⟨packet,by omega,by omega⟩ (by unfold Beyond;omega)).trans
      ((mem x ne).trans (first.frame _ (by unfold OutsideMenu;omega)))
  constructor
  · intro x hx
    refine keep x ?_ ?_ (by omega)
    · rintro rfl; exact absurd hx (by decide)
    · rintro rfl; exact absurd hx (by decide)
  · intro x lo hi
    refine keep x ?_ ?_ (by omega)
    · rintro rfl; exact absurd lo (by decide)
    · rintro rfl; exact absurd lo (by decide)

theorem after_clear (h : Hash) (a : Parameters s) (r : AtClear d.value.toNat s u) :
    ∃ t, Charge h u t 0 28099 ∧ SearchStart d s t ∧ KeptCopy u t := by
  obtain ⟨v,prep,start⟩ := select_start (d := d) h r
  obtain ⟨t,run,out⟩ := dispatch start.pc start.stack start.depth
  have endpc : t.pc = d.seek := by
    obtain ⟨_,tree,_⟩ := out.tree
    exact tree.seek.pc
  have pre := Issue.OwnerExit.stopped h run (by rw [endpc]; cases d <;> decide)
  have cost : Charge h v t 0 (d.total+390) :=
    ⟨fun post ok => .steps (o := 0) run (.next ok),_,pre,by omega⟩
  exact ⟨t,(prep.trans cost).weaken (by cases d <;> decide),
    search_start a ⟨u,r,start⟩ out,installed start out⟩

#print axioms installed
#print axioms after_clear
end Alias29.U2752.SignerLog.Scan.TargetStages
