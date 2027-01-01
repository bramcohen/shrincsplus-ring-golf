import SignLogCapLowerCharge2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open Signer.Scan.Attached (Layer)
open LowerFrames (count)
set_option autoImplicit false
set_option maxHeartbeats 1300000

def returnCost (i n : Nat) := if i < 4 then 2571 else 7*n+10

variable {l : Layer} {a : Account} {i step r v : ℕ}

structure Produced (l : Layer) (a b : Account) (i v : ℕ) : Prop where
  valid : Account.Valid l b
  blocks : Account.total l b = Account.total l a + 1
  cost : Account.cost l a + (77 + 4*v) + returnCost i (a.len i) + 400 ≤ Account.cost l b
  index : b.swept i = a.swept i + v
  len : b.len i = a.len i + 1
  other : ∀ j, j ≠ i → b.len j = a.len j ∧ b.swept j = a.swept j

theorem Charge.produce (h : Charge l a i step r v) (hi : i ∈ below l)
    (lt : a.len i < capacity l i) :
    Produced l a ((a.scan i v).bump i) i v := by
  obtain ⟨lo,small⟩ := Finset.mem_Ico.mp hi
  have valid : i < count l := by omega
  refine ⟨h.valid.bump_one lt,?_,?_,?_,?_,?_⟩
  · rw [Account.bump_total _ lo valid,h.blocks]
  · rw [Account.bump_cost _ lo valid,h.cost]
    simp only [returnCost,Account.price,Account.scan]
    split <;> omega
  · simp [Account.bump,Account.scan]
  · simp [Account.bump,Account.scan]
  · intro j ne
    simp [Account.bump,Account.scan,ne]

#print axioms Charge.produce
end Alias29.U2752.LogHeap.Meter
