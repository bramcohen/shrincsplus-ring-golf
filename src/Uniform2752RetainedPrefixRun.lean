import Uniform2752RetainedPrefixVisit

/-! Continue a center without charging an intervening position.
Each constrained bit costs one half, including a divergent bit. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
open Finset Contacts Donor Contacts.Labels
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

variable {L : Type} {u : ℕ} (hw : u ≤ 2049) (o : Fin u) (B : Finset L)
variable {D E : Finset (Tape45 u)} {n b z y : ℕ} {M : ℚ} {l : L}

theorem extend_run (sub : E ⊆ D) (v : Visit hw E n b z y)
    (old : tapeBound hw o B l (.released n z) D M) :
    tapeBound hw o B l (.released b y) E (M * (1 / 2^(b-n))) := by
  refine And.intro v.exit ?_
  have h := tape_advance old.2 sub v.times v.stop (fun _ => ()) {()}
    (fun _ _ => mem_singleton_self _)
    (fun x hx x' hx' _ => ⟨rfl,v.common x hx x' hx'⟩)
  rw [card_singleton,Nat.cast_one] at h
  exact h

def numerator (u w n z : ℕ) : Last → ℚ
  | .fresh => Local.fresh u w n z
  | .released s a => Fresh.released (a*2^(n-s)) (n-s) z

def earlier (n : ℕ) : Last → Prop
  | .fresh => True
  | .released s _ => s < n

theorem next_position {d : Last} (sub : E ⊆ D) (v : Visit hw E n b z y)
    (prev : earlier n d) (old : tapeBound hw o B l d D M) :
    tapeBound hw o B l (.released b y) E (M * (numerator u o.val n z d / 2048 / 2^(b-n))) := by
  cases d with
  | fresh => exact on_fresh hw o B sub v old
  | released s a =>
    have pos : 0 ≤ M := le_trans (sum_nonneg fun _ _ => (tapeLaw hw o B).pos l _)
      ((tapeLaw hw o B).total l (.released s a) _ D old)
    exact on_release hw o B ⟨s,n,a,z⟩ sub v old pos prev

theorem raise_rate {d : Last} {r p : ℚ} (old : tapeBound hw o B l d D M)
    (next : tapeBound hw o B l (.released b y) E (M * r)) (le : r ≤ p) :
    tapeBound hw o B l (.released b y) E (M * p) := by
  have pos : 0 ≤ M := le_trans (sum_nonneg fun _ _ => (tapeLaw hw o B).pos l _)
    ((tapeLaw hw o B).total l d _ D old)
  exact ⟨next.1,fun V hv same => (next.2 V hv same).trans (mul_le_mul_of_nonneg_left le pos)⟩

#print axioms extend_run
#print axioms next_position
#print axioms raise_rate
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
