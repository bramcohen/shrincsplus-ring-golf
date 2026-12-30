import SignLogCapWalkSteps2752

/-! Combine the charged rules at the installed height. The initial
account uses the physical table in LogRows. See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open SignerLog (image)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
open OwnerStart
open Signer.Scan.Stores.Owner (Height)
open Signer.Scan.Attached.Route (height)
open Uniform2752.Digest (Mark)
open LogHeads.Bucket.Site.ChildInsert (caps)

theorem layout (d : Height) :
    Signer.Scan.Stores.Owner.LogRows.caps d = 0 :: caps d.value.toNat := by
  cases d <;> rfl

theorem supported (d : Height) :
    d.value.toNat = 4 ∨ d.value.toNat = 5 ∨ d.value.toNat = 6 := by
  cases d <;> decide

variable {z tree : MachineState} {h : Hash} {mark : Mark} {i j : Nat}

theorem walk_of_edges
    (rules : ∀ fs p s t, Source z tree h mark fs i j p s →
      Start z tree h mark fs i j p s t →
      ∃ live : Live, live (budget (height p).value.toNat) t ∧
        ∀ a u, live a u → Edge h (Returned z tree h mark fs i j p) live a u) :
    Walk z tree h mark i j := by
  intro fs p s t source start
  obtain ⟨live,initial,progress⟩ := rules fs p s t source start
  obtain ⟨_,_,hb,ho⟩ := room (supported (height p))
  exact (follow progress initial).weaken
    ((Nat.le_add_right _ _).trans hb) ((Nat.le_add_right _ _).trans ho)

#print axioms layout
#print axioms supported
#print axioms walk_of_edges
end Alias29.U2752.LogCap.OwnerWalk
