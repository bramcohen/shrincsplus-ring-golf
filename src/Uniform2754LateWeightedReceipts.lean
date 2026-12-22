import Uniform2754LateWeightedBilling

/-! A list of proved cells can be used by membership. Grouping lists
lets each import check a short block independently. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Billing
set_option maxHeartbeats 3000000

structure High where
  k : Fin 3
  n : ℕ
  j : ℕ
  size : ℕ
  ticks : ℕ
deriving DecidableEq

structure LateCell where
  j : Fin 44
  k : Fin 3
  i : Fin 28
  ticks : ℕ
deriving DecidableEq

def High.valid (e : High) := high e.k e.n e.j e.size e.ticks
def LateCell.valid (e : LateCell) := late e.j e.k e.i e.ticks

variable {α : Type} {P : α → Prop}

def Checked (P : α → Prop) (l : List α) : Prop := ∀ e ∈ l, P e

theorem Checked.nil : Checked P [] := by simp [Checked]

theorem Checked.cons {e : α} {l : List α} (h : P e) (t : Checked P l) :
    Checked P (e :: l) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|m
  · exact h
  · exact t a m

theorem Checked.append {l r : List α} (h : Checked P l) (t : Checked P r) :
    Checked P (l ++ r) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (h a) (t a)

theorem Checked.high_cell {l : List High} (h : Checked High.valid l)
    {k : Fin 3} {n j sz ticks : ℕ} (m : (⟨k,n,j,sz,ticks⟩ : High) ∈ l) :
    high k n j sz ticks := h ⟨k,n,j,sz,ticks⟩ m

theorem Checked.late_cell {l : List LateCell} (h : Checked LateCell.valid l)
    {j : Fin 44} {k : Fin 3} {i : Fin 28} {ticks : ℕ}
    (m : (⟨j,k,i,ticks⟩ : LateCell) ∈ l) : late j k i ticks := h ⟨j,k,i,ticks⟩ m

end Billing
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
