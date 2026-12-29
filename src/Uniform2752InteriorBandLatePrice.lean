import Uniform2752InteriorBandLateBox
import Uniform2752InteriorBandLateSum

/-! Price the full cover tree using the recurrence of First §5. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.EndTree
open Finset
set_option autoImplicit false

def value (p : ℚ) : ℕ → ℚ
  | 0 => 0
  | h+1 => let v := value p h; p^2 + 2*p*v + v^2/p

theorem fresh (i h : ℕ) (x y : ℤ) {A : Term} (mem : A ∈ tree (i+1) x h) :
    (i,y) ∉ A := by
  intro ha
  exact Nat.not_succ_le_self i ((boxes _ _ _ _ rfl A mem).age _ ha).1

theorem priced (p : ℚ) (pos : 0 < p) (small : p ≤ 1) (i : ℕ) (x : ℤ) (h : ℕ) :
    bill p (tree i x h) ≤ value p h := by
  induction h generalizing i x with
  | zero => simp [bill,tree,value]
  | succ h ih =>
    let F := tree (i+1) (2*x) h
    let G := tree (i+1) (2*x+1) h
    have left : bill p F ≤ value p h := ih _ _
    have right : bill p G ≤ value p h := ih _ _
    have zero : ∀ H, 0 ≤ bill p H := fun H => sum_nonneg fun _ _ => by positivity
    rw [tree,value]
    refine (total p pos small F G (i,x) (i,x+1) (by simp)
      (fun _ ha => ⟨fresh _ _ _ _ ha,fresh _ _ _ _ ha⟩)
      (fun _ hb => ⟨fresh _ _ _ _ hb,fresh _ _ _ _ hb⟩)
      (fun _ ha _ hb => siblings i h x ha hb)).trans ?_
    refine le_trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left right pos.le))
      (add_le_add (mul_le_mul_of_nonneg_left left pos.le)
        (div_le_div_of_nonneg_right (mul_le_mul left right (zero G) ((zero F).trans left)) pos.le))) ?_
    exact le_of_eq (by ring)

#print axioms priced
end Short2755.Primary.RootGame.Alias29.Contacts.EndTree
