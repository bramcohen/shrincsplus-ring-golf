import SignLogCapChildTreeIndex2752

/-! See docs/reduction/SignLogCapChildFixedTree2752.md. -/
noncomputable section
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.FixedTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open Alias29.Shortage (Ans)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinHeader joinValue tipValue)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

variable {h : Height} {i j k x : Nat} {Q : Type}

def halves : Height → Nat
  | .four => 25
  | .five => 17
  | .six => 15

def tips : Height → Nat
  | .four => 616
  | .five => 274
  | .six => 211

def bits (h : Height) (d : Nat) := if d ≤ 2 then 9 else if d+1 = h.value.toNat then 8 else 4
def prior (d : Nat) := if d = 1 then 9667 else if d = 2 then 2319 else if d = 3 then 1183
  else if d = 4 then 162 else 77
def limit (d : Nat) := if d = 1 then 12250 else if d = 2 then 2640 else if d = 3 then 1250
  else if d = 4 then 162 else 77

theorem prior_le (d : Nat) : prior d ≤ limit d := by
  unfold prior limit
  split_ifs <;> decide

theorem bits_le (h : Height) (d : Nat) : bits h d ≤ 120 := by
  unfold bits
  split_ifs <;> decide

theorem tipCap (lo : h.count ≤ j) (hi : j < 2*h.count) :
    (childLayout h).cap j = tips h := by
  change rowCap (caps h) 1 j = _
  cases h <;> simp only [Height.count,Height.value,show (4 : Word).toNat = 4 by rfl,
    show (5 : Word).toNat = 5 by rfl,show (6 : Word).toNat = 6 by rfl] at lo hi
  all_goals simp only [caps,capacity,List.drop,List.nil_append,List.cons_append,
    rowCap,tips]
  all_goals split_ifs <;> omega

theorem measured {d : Nat} (pos : 1 ≤ d) (inside : d < h.value.toNat)
    (lo : 2^d ≤ j) (hi : j < 2^(d+1)) :
    (childLayout h).cap j = limit d ∧ rowTag h j = 2^bits h d := by
  change rowCap (caps h) 1 j = _ ∧ Heap.rowModulus (moduli h) 1 j = _
  cases h <;> simp only [Height.value,show (4 : Word).toNat = 4 by rfl,
    show (5 : Word).toNat = 5 by rfl,show (6 : Word).toNat = 6 by rfl] at inside
  all_goals interval_cases d
  all_goals
    constructor
    · simp only [caps,capacity,List.drop,List.cons_append,List.nil_append,rowCap]
      split_ifs <;> first | rfl | omega
    · simp only [moduli,Heap.rowModulus]
      split_ifs <;> first | rfl | omega

theorem layout (lo : 2 ≤ j) (hi : j < h.count) :
    (childLayout h).cap j = limit j.log2 ∧ rowTag h j = 2^bits h j.log2 := by
  have ⟨a,b⟩ := (Nat.log2_eq_iff (by omega : j ≠ 0)).mp rfl
  refine measured ?_ ?_ a b
  · by_contra! no
    rw [show j.log2 = 0 by omega] at b
    omega
  · by_contra! no
    exact (not_le_of_gt hi) (le_trans (Nat.pow_le_pow_right (by decide) no) a)

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.FixedTree
end
