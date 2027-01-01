import Uniform2752ReaderEndpoints

/-! ReaderRowsLog2752 §4. Each paid row uses a record from its parent
and an endpoint table on the fixed cells. A disabled row has no zero. -/
namespace Uniform2752.Reuse.Mask.LogRows
open ShrincsGolf Alias29.Shortage
open Uniform2752.CountScreen (newCT)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
attribute [local irreducible] layoutDeep

variable {D : Finset Query} {A : Type} {l : ℕ} {R : RowLayout D A} {H : Set D}

abbrev Input (A : Type) (l : ℕ) := Option (A × Tri l × Fin (newCT (l+1)))

structure Step (R : RowLayout D A) (H : Set D) (l : ℕ) where
  tree : A → ℕ
  index : A → Fin (leaves (l+1))
  prev : A → (D → Ans) → Option (Opp (l+1))
  zero : ∀ a, Tri l → Fin (newCT (l+1)) → (R.J a → Ans) → Prop
  hi : ∀ a (y z : D → Ans), (∀ d ∈ H, y d = z d) → prev a y = prev a z
  fixed : (layoutDeep D).fixed ⊆ H
  small : l < 4
  pos : 0 < newCT (l+1)

namespace Step
open Alias29.U2754.Images
variable (hb : Bank.book ⊆ D) (s : Step R H l)

def tag (a : A) (y : D → Ans) : Input A l :=
  (s.prev a y).map fun o => (a, tau hb l (s.tree a) y, outCarry _ s.pos o (s.index a))

def row : UpperRow R H where
  E := Input A l
  enabled a y := (s.prev a y).isSome
  e := s.tag hb
  zeros a := {p | ∃ t c, p.1 = some (a,t,c) ∧ s.zero a t c p.2}
  enabled_hi a y z h := by rw [s.hi a y z h]
  e_hi a y z h := by
    unfold tag
    rw [s.hi a y z h, tau_fixed hb l (s.tree a) s.small (y := y) (z := z)
      (fun d hd => h d (s.fixed hd))]

theorem disabled (a : A) (y : D → Ans) (off : ¬ (s.row hb).enabled a y) (v : R.J a → Ans) :
    ((s.row hb).e a y, v) ∉ (s.row hb).zeros a := by
  change ¬ (s.prev a y).isSome = true at off
  rintro ⟨t,c,e,_⟩
  change s.tag hb a y = some (a,t,c) at e
  unfold tag at e
  cases h : s.prev a y <;> simp [h] at off e

def next (sel : ∀ a, Tri l → Fin (newCT (l+1)) → (R.J a → Ans) → Option (Opp l))
    (a : A) (y : D → Ans) : Option (Opp l) :=
  (s.tag hb a y).bind fun t => sel a t.2.1 t.2.2 (fun j => y (R.block a j))

theorem next_hi (sel : ∀ a, Tri l → Fin (newCT (l+1)) → (R.J a → Ans) → Option (Opp l))
    (a : A) (y z : D → Ans) (h : ∀ d ∈ H ∪ R.cells, y d = z d) :
    s.next hb sel a y = s.next hb sel a z := by
  have he : s.tag hb a y = s.tag hb a z := (s.row hb).e_hi a y z (fun d hd => h d (.inl hd))
  have hj : (fun j => y (R.block a j)) = (fun j => z (R.block a j)) :=
    funext fun j => h _ (.inr ⟨a,j,rfl⟩)
  unfold next
  rw [he, hj]

end Step
end
end Uniform2752.Reuse.Mask.LogRows
