import HeavyTargetCore2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace Target
open GuardPower.Exchange
open PhysicalRanks
variable (v : Data) (k : Fin 3) (j : ℕ) (l : Timeline)

def Split (x : Bits 7) (A B : ℚ) :=
  ∃ (m : ℚ) (u w : Fin 11 → Fin 4 → ℚ),
    B ≤ m + (∑ z, ∑ i, (u z i + w z i)) ∧
    Groups v k j l empty empty m (baseAt v x * A) ∧
    (∀ z i, Groups v k j l (atOne z none) (atOne z (some i))
      (u z i) (freeAt v j (time z i) x * A)) ∧
    (∀ z i, Groups v k j l (atOne z (some i)) (atOne z none)
      (w z i) (forceAt v j (time z i) x * A))

theorem split_le {x : Bits 7} {A B : ℚ} (h : Split v k j l x A B) :
    B ≤ conditional v j (fun f a => A * total v k j l f a) x := by
  obtain ⟨m,u,w,le,h0,hu,hw⟩ := h
  have go {f a : Setting} {b t : ℚ} (g : Groups v k j l f a b (t*A)) :
      b ≤ t * (A * total v k j l f a) :=
    (groups_le v k j l f a g).trans_eq (mul_assoc ..)
  exact le.trans (add_le_add (go h0) (sum_le_sum fun z _ => sum_le_sum fun i _ =>
    add_le_add (go (hu z i)) (go (hw z i))))

theorem zero_groups (f a : Setting) :
    Groups v k j l f a 0 0 := by
  refine Groups.cover (fun _ : Fin 0 => 0) (fun _ => 0) ?_ ?_ ?_
  · simp
  · simp
  exact fun i => Fin.elim0 i

end Target

#print axioms Target.split_le
#print axioms Target.zero_groups
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
