import SignLogCapNondraw2752

/-! One owner shape includes both menu chains beneath each heap leaf.
See SignLogOwnerModel2752.md. -/
namespace Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open Alias29.Shortage (Ans)
open Uniform2754.Shortage (profile)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

inductive Shape where
  | leaf (n : ℕ)
  | step (s : Shape)
  | join (bits old cap : ℕ) (s : Shape)

def chain (s : Shape) := Shape.step (.step (.step (.step (.step (.step (.step s))))))

def ownerSide (u : ℕ) : Shape :=
  let quarter := chain (.leaf 5)
  let h := if u = 16 then 25 else if u = 32 then 17 else 15
  let half := chain (.join 0 h h quarter)
  let tip := if u = 16 then 616 else if u = 32 then 274 else 211
  let leaf := Shape.join 0 tip tip half
  let low := if u = 16 then leaf else if u = 32 then .join 8 162 162 leaf
    else .join 4 162 162 (.join 8 77 77 leaf)
  .join 9 9667 12250 (.join 9 2319 2640 (.join (if u = 16 then 8 else 4) 1183 1250 low))

def Shape.old : Shape → ℕ
  | .leaf n => n
  | .step s => s.old
  | .join _ n _ _ => n

def Shape.cap : Shape → ℕ
  | .leaf n => n
  | .step s => s.cap
  | .join _ _ n _ => n

def Shape.slots : Shape → ℕ
  | .leaf n => n
  | .step s => s.slots + s.cap
  | .join _ _ n s => s.slots + s.slots + n

def Shape.base : Shape → List (ℕ × ℕ)
  | .leaf _ => []
  | .step s => s.base
  | .join b _ _ s => (b,s.old) :: s.base

def Shape.extra : Shape → List (ℕ × ℕ)
  | .leaf _ => []
  | .step s => s.extra
  | .join b o n s => if o = n then [] else (b,s.cap) :: s.extra

theorem side_slots {u : ℕ} (hu : u = 16 ∨ u = 32 ∨ u = 64) :
    (ownerSide u).slots + (ownerSide u).slots ≤ 89220 := by
  rcases hu with rfl | rfl | rfl <;> decide +kernel

theorem side_base {u : ℕ} (hu : u = 16 ∨ u = 32 ∨ u = 64) :
    (ownerSide u).base = (profile u).tail := by
  rcases hu with rfl | rfl | rfl <;> rfl

theorem side_extra {u : ℕ} (hu : u = 16 ∨ u = 32 ∨ u = 64) :
    (ownerSide u).extra = (extraOwner u).tail := by
  rcases hu with rfl | rfl | rfl <;> rfl

structure Fits {Q V : Type} (M : TreeModel Q V) (s : Shape) : Prop where
  slots : M.T = s.slots
  old : M.oldCap = s.old
  cap : M.newCap = s.cap
  base : ∀ {N : ℕ} (e : Fin M.T ↪ Fin N),
    Owner s.old s.base (fun ω : Fin N → Ans => M.oldShort (ω ∘ e))
  extra : ∀ {N : ℕ} (e : Fin M.T ↪ Fin N),
    Owner s.cap s.extra (fun ω : Fin N → Ans =>
      ∃ xs, M.evalSlot (ω ∘ e) = some xs ∧ xs.length < s.cap)

theorem events {Q V : Type} [Fintype Q] [DecidableEq Q]
    (M : RootModel Q V 0) {u : ℕ} (hu : u = 16 ∨ u = 32 ∨ u = 64)
    (left : Fits M.left (ownerSide u)) (right : Fits M.right (ownerSide u)) :
    CapEvents 0 M.rootOf M.ovfOf := by
  have count : M.T ≤ 89220 := by
    change M.left.T + M.right.T ≤ _
    rw [left.slots,right.slots]
    exact side_slots hu
  have rep : M.allRepPairs.card ≤ 2^40 := by
    refine (Finset.card_le_univ _).trans ?_
    rw [Fintype.card_prod,Fintype.card_fin]
    exact (Nat.mul_le_mul count count).trans (by decide +kernel)
  apply M.capEvents_owner hu rep
  · rw [← side_base hu]
    exact left.base M.eL
  · rw [← side_base hu]
    exact right.base M.eR
  · rw [← side_extra hu]
    exact left.extra M.eL
  · rw [← side_extra hu]
    exact right.extra M.eR

#print axioms side_slots
#print axioms side_base
#print axioms side_extra
#print axioms events
end Uniform2752.GiveUp.LogRows.Orders.OwnerModel
