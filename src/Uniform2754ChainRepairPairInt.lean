import Uniform2754ChainRepairEndInt
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

namespace Integers
open Paths _root_.Alias29 _root_.Alias29.CDF

open Visits

def back (m : ℕ) := finish (fun i l r => guard i l (m+r)) meter
def next (Y : Profile) := finish Y 1
def upper40 (Y : Profile) (extent : ℕ) :=
  ∀ i l,i+l≤extent → ∀ m≤4,total (back m) i l ≤ Y i l m
def upper36 (Y : Profile) (E : Sheet) (extent : ℕ) :=
  ∀ i l,i+l≤extent → total (next Y) i l ≤ E i l

theorem cashLe {a b : ℕ} (h : a≤b) : norm a ≤ norm b :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)

theorem twoBills (n extent : ℕ) (p : n≤extent) (Y : Profile) (E : Sheet)
    (keys : ready) (u : upper40 Y extent) (v : upper36 Y E extent) :
    correct n (cash E) := by
  refine Visits.terminal n 6 (bill Y 1) (cash E) ?_ ?_
  · intro i l e m h
    have w : (fun a b t => endFare a b (m+t)) =
        bill (fun a b t => guard a b (m+t)) meter := by funext a b t;exact endEq .. 
    rw [w]
    have r := lastUpper (fun a b t => guard a b (m+t)) meter (by decide) keys i l
    simp only [bill,Nat.cast_one,div_one] at r ⊢
    exact r.trans (cashLe (u i l (le_trans e p) m h))
  intro i l e
  exact ⟨(lastUpper Y 1 (by decide) keys i l).trans (cashLe (v i l (le_trans e p))),nn ..⟩

def canonical40 : Profile := fun i l m => total (back m) i l
def canonical36 : Sheet := total (next canonical40)

theorem completeEnd (n : ℕ) (keys : ready) : correct n (cash canonical36) :=
  twoBills n n le_rfl canonical40 canonical36 keys
    (fun _ _ _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
#print axioms completeEnd

end Integers
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

