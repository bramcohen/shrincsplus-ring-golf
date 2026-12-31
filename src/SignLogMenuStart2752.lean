import SignLogMenuClear2752
import SignLogRingBoth2752
import SignLogOwnerSelectors2752

/-! Continue both ring paths through the flag clear at fixed hash.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place)
open Stores.RingMeta (SameInputs SameRows)
open Stores.Owner (Height OutsideMenu)
open Attached.Route (Ring height OwnerInputs)
open RingRows.LogCharge (AtClear to_clear price_bound)
open RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000
attribute [local irreducible] RingRows.price

structure AtSelect (d : Height) (s t : MachineState) : Prop where
  pc : t.pc = 0x7164
  stack : t.getReg .x2 = 0x18d0
  depth : t.getMem 4376 = d.value
  flags : ∀ j, j < 128*d.count → t.getMem (Stores.Menu.flag j) = 0
  frame : ∀ x, OutsideMenu x → t.getMem x = s.getMem x

variable {s t u v old dec : MachineState} {n k : ℕ} {sa : Salt} {p : Place} {a : BitVec 256}
  {d : Height}

theorem AtSelect.inputs (r : AtSelect d s t) : OwnerInputs s t := by
  intro x hx
  exact r.frame x (by unfold OutsideMenu; omega)

theorem select_start (h : Hash) (r : AtClear d.value.toNat s u) :
    ∃ v, Charge h u v 0 24580 ∧ AtSelect d u v := by
  have lim : d.count ≤ 64 := by cases d <;> decide
  have count : (u.getReg .x26).toNat = d.count := by rw [r.owners]; cases d <;> rfl
  obtain ⟨v,path,pc,stack,mem,flags⟩ :=
    Stores.Owner.LogMenu.clear h r.pc (by cases d <;> decide) lim count
  exact ⟨v,path.weaken (by omega),pc,stack.trans r.state,
    (mem 4376 (by unfold OutsideMenu; decide)).trans (BitVec.eq_of_toNat_eq r.height),flags,mem⟩

def SelectedMenu (d : Height) (s v : MachineState) : Prop :=
  ∃ u, AtClear d.value.toNat s u ∧ AtSelect d u v

theorem physical_menu (ring : Ring retryExtra old dec p n k s) (h : Hash) :
    FixedSegment image h (SelectedMenu (height p) s) s 807293 45051910 := by
  have lo : 4 ≤ (height p).value.toNat := by cases height p <;> decide
  have hi : (height p).value.toNat ≤ 6 := by cases height p <;> decide
  obtain ⟨u,path,done⟩ := to_clear h ring.pc ring.base (congrArg BitVec.toNat ring.height)
    lo hi ring.parameters.caps
  obtain ⟨v,clear,ok⟩ := select_start (d := height p) h done
  exact ((path.trans clear).segment (SelectedMenu (height p) s) ⟨u,done,ok⟩).weaken
    (price_bound lo hi) (by decide)

theorem both_menus (ring : Ring retryExtra old dec p n k s) (primed : Primed p a sa t)
    (eq : SameInputs s t) (base : OfferBase s t) (h : Hash) :
    let d := height p
    let b := RingRows.price d.value.toNat 44
    ∃ u v, Charge h s u b 32877767 ∧ Charge h t v b 32877767 ∧
      SelectedMenu d s u ∧ SelectedMenu d t v ∧ SameRows u v ∧ OfferBase u v := by
  intro d b
  obtain ⟨x,y,left,right,l,r,rows,fields⟩ := both_rings ring primed eq base h
  obtain ⟨u,lu,fu⟩ := select_start (d := d) h l
  obtain ⟨v,rv,fv⟩ := select_start (d := d) h r
  exact ⟨u,v,left.trans lu,right.trans rv,⟨x,l,fu⟩,⟨y,r,fv⟩,
    rows.move fu.inputs fv.inputs,fields.move fu.inputs fv.inputs⟩

#print axioms AtSelect.inputs
#print axioms select_start
#print axioms physical_menu
#print axioms both_menus
end Alias29.U2752.SignerLog.Scan.TargetStages
