import Uniform2754IncompletePathWindow
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic.Discount
open _root_.Uniform2754.IncompleteCap
open _root_.Uniform2754.IncompletePhaseLoss
set_option maxHeartbeats 1400000
variable {q u : ℕ}

def tested (q z u d : ℕ) (rows : List (Steps × Steps)) : Prop :=
  q = reach u 46 ∧ reach z 45 ≤ reach u 45 ∧ reach u 45 + q ≤ reach d 45 ∧
  reach u 45 = 2*q ∧
  ∀ i < 44,
    let a := rows.getD i ([],[])
    checks q z u d (i+1) a.1 a.2 = true ∧
    bound u (i+1+1) ≤ _root_.Uniform2754.IncompleteCap.total q (44-i)

theorem tested.book {z d : ℕ} {rows : List (Steps × Steps)} (h : tested q z u d rows) :
    Book q z u d := by
  refine ⟨h.1.le,h.2.1,h.2.2.1,?_⟩
  intro t lo hi
  cases t with
  | zero => omega
  | succ i => exact ⟨_,_,(h.2.2.2.2 i (by omega)).1⟩

#print axioms tested.book
end Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic.Discount
