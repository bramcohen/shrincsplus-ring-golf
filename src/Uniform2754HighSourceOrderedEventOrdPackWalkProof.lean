import Uniform2754HighSourceOrderedEventOrdPackCuts

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Raw
variable (k : Fin 3) (b : Fin 11) (p : Phase) (S : Res) (i : WordIndex b)
  (mask : ℕ → Bool) (keep join : ℕ → ℕ)

structure Profile : Prop where
  masks : ∀ d : Fin 4, mask d.val = S d
  stays : ∀ d : Fin 4, keep d.val = retained k (4*b.val) p S d
  joins : ∀ d : Fin 4, join d.val = arrival k (4*b.val + d.val)

theorem walk_eq (h : Profile k b p S mask keep join)
    (z n : ℕ) (T : Days) (t : ℕ → Bool) (ht : Represents T t) (c : Bool) :
    walk b.val i.val mask keep join z n t c =
      rates k (4*b.val) p S z (weights b i) n T c := by
  induction n generalizing T t c with
  | zero => cases c <;> simp [walk,rates,weight_eq b i T t ht]
  | succ n ih =>
    let d : Fin 4 := ⟨3-n,by omega⟩
    rw [walk,rates]
    dsimp only
    rw [h.masks d,h.stays d,h.joins d,ih _ _ ht false,ih _ _ ht true,
      ih _ _ (ht.extend d) true]

#print axioms walk_eq
end Packed.Raw
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
