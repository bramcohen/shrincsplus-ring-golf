import SignLogCapLowerOrient2752
import SignLogCapLowerTrail2752
import SignLogCapLowerReload2752
import SignRouteOfferLoop

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route (depth)
open Signer.Scan.Attached.Route.LowerCall (Stop Transfer Safe parent)
open Signer.Scan.Stores.UpperOffer (Entry Pair regs)
open Uniform2752.Digest (Place)
open LowerFrames (count)
open LogHeads.Scan (cur Held saved)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {l : Layer} {s t : MachineState} {x y d : Word} {j : ℕ} {p : Place}
    {xs : List Word} {liveSet : Word → Prop}

def order (side x y : Word) := if side = 0 then (x,y) else (y,x)

theorem Room.entry (a : Room l j x) (hi : j < count l) : Entry x := by
  have b := a.bounds hi
  exact ⟨b.1,b.2.trans (by decide),a.align⟩

theorem orient (pc : s.pc = LogHeads.pairPC l) (root : s.getReg .x4 = s.getReg .x6)
    (partner : s.getReg .x16 = y+32) (side : s.getReg .x14 = x) :
    Steps SignerLog.image s 5 5 (Orient.placed l s (order x (s.getReg .x20) y).1
      (order x (s.getReg .x20) y).2) := by
  by_cases zero : x = 0
  · rw [order,if_pos zero]
    exact Orient.left pc root partner (side.trans zero)
  rw [order,if_neg zero]
  exact Orient.right pc root partner (fun e => zero (side.symm.trans e))

structure Delivery (l : Layer) (s t : MachineState) (y : Word) : Prop where
  pc : t.pc = (parent l).base
  ctrl : t.getReg .x3 = 0xb2000
  base : t.getReg .x2 = s.getReg .x2
  root : t.getReg .x4 = 0x92040
  ref : t.getReg .x6 = 0x92040
  mode : t.getReg .x7 = 0
  pair : (t.getReg .x17,t.getReg .x18) = order (s.getReg .x14) (s.getReg .x20) y
  frame : ∀ a : Word, a ≠ 0x92058 → t.getMem a = s.getMem a

theorem Delivery.transfer (a : Delivery l s t y) :
    Transfer s t ∧ t.getMem 0x18f8 = s.getMem 0x18f8 := by
  refine ⟨⟨a.base,a.frame _ (by decide),a.frame _ (by decide),?_⟩,a.frame _ (by decide)⟩
  intro w hw
  apply a.frame
  rintro rfl
  exact absurd hw (by unfold Safe; decide)

theorem Delivery.stop (a : Delivery l s t y) (left : Entry (s.getReg .x20))
    (right : Entry y)
    (trail : Linked p l s (depth p l) (order (s.getReg .x14) (s.getReg .x20) y)) :
    Stop p l t := by
  refine ⟨a.ctrl,.inr a.pc,?_,?_⟩
  · intro _ _
    change Entry (t.getReg .x17,t.getReg .x18).1 ∧ Entry (t.getReg .x17,t.getReg .x18).2
    rw [a.pair,order]
    split
    · exact ⟨left,right⟩
    · exact ⟨right,left⟩
  · intro _ _ _
    rw [← a.pair] at trail
    apply Linked.path
    apply trail.frame
    intro z hz hi
    unfold Signer.Scan.Lower.Cell at hz
    apply a.frame
    intro eq
    have num := congrArg BitVec.toNat eq
    rw [BitVec.toNat_add,show (16 : Word).toNat = 16 by rfl,Nat.mod_eq_of_lt (by omega),
      show (0x92058 : Word).toNat = 0x92058 by rfl] at num
    omega

theorem hold_placed (a : Held s liveSet xs d) (l : Layer) (x y : Word) :
    Held (Orient.placed l s x y) liveSet xs d :=
  a.frame rfl (fun _ _ => rfl)

#print axioms orient
#print axioms Delivery.transfer
#print axioms Delivery.stop
#print axioms hold_placed
end Alias29.U2752.LogHeap.Meter
