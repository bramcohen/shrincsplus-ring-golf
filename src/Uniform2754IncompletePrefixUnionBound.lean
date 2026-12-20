import Uniform2754IncompletePrefixOutline
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

namespace Stem.Layout
variable {α β : Type} [DecidableEq β] {w : β → ℚ}

theorem unionBound (S : Finset α) (f : α → Finset β) (nn : ∀ b, 0 ≤ w b) :
    ∑ b ∈ S.biUnion f, w b ≤ ∑ a ∈ S, ∑ b ∈ f a, w b := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have e : (insert a S).biUnion f = f a ∪ S.biUnion f := by
      ext b
      simp
    rw [e,sum_insert ha]
    refine le_trans ?_ (add_le_add le_rfl ih)
    rw [←sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun b _ => nn b)

theorem imageBound (S : Finset α) (f : α → β) (nn : ∀ b, 0 ≤ w b) :
    ∑ b ∈ S.image f, w b ≤ ∑ a ∈ S, w (f a) := by
  have e : S.image f = S.biUnion fun a => {f a} := by ext; simp [eq_comm]
  rw [e]
  simpa only [sum_singleton] using unionBound S (fun a => {f a}) nn

#print axioms imageBound
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
