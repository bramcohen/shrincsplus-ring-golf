import RetainOverlap2752

namespace RetainPacked2752.Overlap
set_option autoImplicit false

theorem narrowClipped (q y : Nat) (hq : q ≤ 12)
    (F G : Bool → Panel) (f g : Panel)
    (hf : ∀ n i, n ≤ q → i ≤ n → F false n i = f n i)
    (hg : ∀ n i, n ≤ q → i ≤ n → G false n i = g n i) :
    clipped q q y 0 F G = clipped q q y 0 (fun _ => f) (fun _ => g) := by
  simp only [clipped, Nat.min_self, Nat.add_zero]
  apply on_range
  intro r _
  apply segment_congr
  intro a ra aq
  apply segment_congr
  intro h hl hh
  have small : decide (12 < a ∨ 12 < q-a+0+r) = false := decide_eq_false (by omega)
  simp only [ticket, small, hf a h (by omega) (by omega),
    hg (q-a+0+r) (y-(h-r)) (by omega) (by omega)]

end RetainPacked2752.Overlap
