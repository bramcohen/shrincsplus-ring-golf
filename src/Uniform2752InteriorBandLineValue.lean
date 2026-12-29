import Uniform2752InteriorBandIncrement
import Uniform2752InteriorBandItems

/-! A constructed line covers the sum of all its items. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Transform
open Uniform2752InteriorBandTariff Lanes
open Uniform2752InteriorBandPrice (prodAt)
set_option autoImplicit false

def charge (x : List ℕ) (a : Item) := a.2.2.2 * prodAt x a.2.2.1

def insertItem (r : Row) (a : Item) := radd r a.2.2.1 a.2.2.2

theorem line_clean (g : List Item) : Clean (line g).2 := by
  suffices h : ∀ r, Clean r → Clean (g.foldl insertItem r) from h [] (by simp [Clean])
  induction g with
  | nil => exact fun _ h => h
  | cons a g ih => exact fun r h => ih _ (clean_add r _ _ h)

theorem line_value (x : List ℕ) (g : List Item) :
    (g.map (charge x)).sum ≤ evaluate x (line g).2 := by
  suffices h : ∀ r, evaluate x r + (g.map (charge x)).sum ≤ evaluate x (g.foldl insertItem r) by
    have t := h []
    rw [show evaluate x [] = 0 from rfl,zero_add] at t
    exact t
  induction g with
  | nil => simp
  | cons a g ih =>
    intro r
    rw [List.foldl_cons,List.map_cons,List.sum_cons,← add_assoc]
    exact (Nat.add_le_add_right (add_eval x r a.2.2.1 a.2.2.2) _).trans (ih _)

#print axioms line_clean
#print axioms line_value
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Transform
