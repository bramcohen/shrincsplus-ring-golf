import RetainRadix2752

namespace RetainBatch2752
set_option autoImplicit false

variable {α : Type} [DecidableEq α]

structure Plan (α : Type) where
  index : α → Nat
  bits : Nat
  unit : Nat → Nat
  emit : Nat → Batch α → Batch α

def replay (plan : Plan α) : Nat → Batch α
  | 0 => []
  | b+1 =>
    if b = 0 then [] else
      sweep plan.index plan.bits (plan.unit b) (plan.emit b (replay plan b))

theorem replay_le (plan : Plan α) (b : Nat) (hb : 1 ≤ b)
    (hu : 0 < plan.unit b) (F : α → Nat) :
    value F (plan.emit b (replay plan b)) ≤
      plan.unit b * value F (replay plan (b+1)) := by
  rw [replay, if_neg (by omega)]
  exact sweep_le F _ _ _ hu _

end RetainBatch2752
