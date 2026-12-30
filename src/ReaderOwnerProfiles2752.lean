import ReaderOwnerTransfer2752

/-! Check the three owner profiles. See ReaderOwnerLayer2752.md. -/
noncomputable section
namespace Uniform2752.GiveUp.LogRows.Orders.OwnerModel.OwnerLayer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (tipValue joinValue joinHeader)
open Alias29.U2752.Signer.Scan.Stores.Menu (High)
open Alias29.U2752.Signer.Scan.Stores.Owner (Height)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy (sameTag)
open Alias29.U2752.Signer.Scan.Stores.Owner.LogRows (Installed childLayout rowTag selectByte)
open Alias29.U2752.SignerLog (Keys)
open Alias29.Shortage (Ans)
open Uniform2752.Digest (Place)
open Uniform2754.Calls (halves)
open Uniform2754.Calls.Wire (rootCount)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
variable {Q : Type} {p : Place} {f : Hash} {s : MachineState} {L : Inputs}
    {e : Atom ↪ Q} {z : Q → Ans} {h : Height} {i d k j : ℕ}

def layer16 (L : Inputs) : OwnerLayer 1 3 :=
  let x4 := leaves L (ownerWidth .four) 4 (by decide)
  let x3 := x4.step (by decide) (by decide) 8 (by decide) 1183 1250 (by decide)
  let x2 := x3.step (by decide) (by decide) 9 (by decide) 2319 2640 (by decide)
  let x1 := x2.step (by decide) (by decide) 9 (by decide) 9667 12250 (by decide)
  x1

theorem transfers16 (a : Access p f s L e z) :
    Transfers a .four (layer16 L) := by
  have t4 := transferLeaves a .four
  have t3 := transferStep (d := 3) (k := 0) (b := 8) (old := 1183) (cap := 1250)
    t4 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold Schedule; decide +kernel)
  have t2 := transferStep (d := 2) (k := 1) (b := 9) (old := 2319) (cap := 2640)
    t3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold Schedule; decide +kernel)
  have t1 := transferStep (d := 1) (k := 2) (b := 9) (old := 9667) (cap := 12250)
    t2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold Schedule; decide +kernel)
  exact t1

#print axioms transfers16

def layer32 (L : Inputs) : OwnerLayer 1 4 :=
  let x5 := leaves L (ownerWidth .five) 5 (by decide)
  let x4 := x5.step (by decide) (by decide) 8 (by decide) 162 162 (by decide)
  let x3 := x4.step (by decide) (by decide) 4 (by decide) 1183 1250 (by decide)
  let x2 := x3.step (by decide) (by decide) 9 (by decide) 2319 2640 (by decide)
  let x1 := x2.step (by decide) (by decide) 9 (by decide) 9667 12250 (by decide)
  x1

theorem transfers32 (a : Access p f s L e z) :
    Transfers a .five (layer32 L) := by
  have t5 := transferLeaves a .five
  have t4 := transferStep (d := 4) (k := 0) (b := 8) (old := 162) (cap := 162)
    t5 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold Schedule; decide +kernel)
  have t3 := transferStep (d := 3) (k := 1) (b := 4) (old := 1183) (cap := 1250)
    t4 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold Schedule; decide +kernel)
  have t2 := transferStep (d := 2) (k := 2) (b := 9) (old := 2319) (cap := 2640)
    t3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold Schedule; decide +kernel)
  have t1 := transferStep (d := 1) (k := 3) (b := 9) (old := 9667) (cap := 12250)
    t2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold Schedule; decide +kernel)
  exact t1

#print axioms transfers32

def layer64 (L : Inputs) : OwnerLayer 1 5 :=
  let x6 := leaves L (ownerWidth .six) 6 (by decide)
  let x5 := x6.step (by decide) (by decide) 8 (by decide) 77 77 (by decide)
  let x4 := x5.step (by decide) (by decide) 4 (by decide) 162 162 (by decide)
  let x3 := x4.step (by decide) (by decide) 4 (by decide) 1183 1250 (by decide)
  let x2 := x3.step (by decide) (by decide) 9 (by decide) 2319 2640 (by decide)
  let x1 := x2.step (by decide) (by decide) 9 (by decide) 9667 12250 (by decide)
  x1

theorem transfers64 (a : Access p f s L e z) :
    Transfers a .six (layer64 L) := by
  have t6 := transferLeaves a .six
  have t5 := transferStep (d := 5) (k := 0) (b := 8) (old := 77) (cap := 77)
    t6 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold Schedule; decide +kernel)
  have t4 := transferStep (d := 4) (k := 1) (b := 4) (old := 162) (cap := 162)
    t5 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold Schedule; decide +kernel)
  have t3 := transferStep (d := 3) (k := 2) (b := 4) (old := 1183) (cap := 1250)
    t4 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold Schedule; decide +kernel)
  have t2 := transferStep (d := 2) (k := 3) (b := 9) (old := 2319) (cap := 2640)
    t3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold Schedule; decide +kernel)
  have t1 := transferStep (d := 1) (k := 4) (b := 9) (old := 9667) (cap := 12250)
    t2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold Schedule; decide +kernel)
  exact t1

#print axioms transfers64

def fixedPorts (L : Inputs) : (h : Height) → Ports h.count ↪ Atom
  | .four => (layer16 L).ports
  | .five => (layer32 L).ports
  | .six => (layer64 L).ports

#print axioms fixedPorts
end Uniform2752.GiveUp.LogRows.Orders.OwnerModel.OwnerLayer
end
