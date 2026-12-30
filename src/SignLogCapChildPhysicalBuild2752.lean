import SignLogCapChildPhysicalNode2752

/-! See docs/reduction/SignLogCapChildPhysicalTree2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Wire (mkQuery query_word unpackWord)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
  (joinHeader joinWords joinValue tipWords tipValue halfValue payloadNat)
open Uniform2752.GiveUp.LogRows.Orders (TreeModel RootModel lowBits lowBits_val wire wire_injective width oldWidth)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.Shortage (Ans)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
variable {h : Height} {g : Hash} {t : MachineState} {i j k : Nat}

open Lazy (sameTag)

structure Data (h : Height) (g : Hash) (t : MachineState) where
  pos : Position t
  tips : TipUnique h g t
  threshold : Nat → Nat

variable (a : Data h g t)

def Data.old (i : Nat) : Nat :=
  min (if i < 4 then 9667 else a.threshold i) ((childLayout h).cap i)

theorem Data.fits (i : Nat) : a.old i ≤ (childLayout h).cap i := Nat.min_le_right _ _

def Data.branch (lo : 2 ≤ i) (hi : i < h.count)
    (l : Node h g t (2*i)) (r : Node h g t (2*i+1)) : Node h g t i where
  model := TreeModel.joinNode (sameTag (rowTag h i)) (a.old i) ((childLayout h).cap i)
    (a.fits i) l.model r.model (siblings a.pos (by omega) l.inside r.inside)
    (joinEmbed h t i) (skipParent a.pos lo hi l.inside r.inside) decodeLabel decode_low
  inside := includeParent lo hi l.inside r.inside

def Data.node (a : Data h g t) (i : Nat) (lo : 2 ≤ i) (hi : i < 2*h.count) : Node h g t i :=
  if mid : i < h.count then
    a.branch lo mid (a.node (2*i) (by omega) (by omega))
      (a.node (2*i+1) (by omega) (by omega))
  else leafNode a.tips (Nat.le_of_not_gt mid) hi
termination_by 2*h.count - i
decreasing_by all_goals omega

theorem minLeaves (h : Height) : 4 ≤ h.count := by cases h <;> decide

def Data.rows (i : Nat) : TreeModel Query RowLabel :=
  if valid : 2 ≤ i ∧ i < 2*h.count then (a.node i valid.1 valid.2).model
  else (a.node 2 (by decide) (by have := minLeaves h; omega)).model

theorem Data.rows_eq (lo : 2 ≤ i) (hi : i < 2*h.count) :
    a.rows i = (a.node i lo hi).model := by
  rw [Data.rows,dif_pos ⟨lo,hi⟩]

end
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
