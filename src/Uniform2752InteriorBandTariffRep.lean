import Uniform2752InteriorBandTariffShare
import Uniform2752InteriorBandTariffCheck

/-! Checked sharing with identity fallback. See InteriorTariffShare2752.md.
The literal cases are the nonrepresentatives of partition() in
docs/reduction/scripts/InteriorTariffShare2752.py, ordered by coverage and degrees. -/
namespace Uniform2752InteriorBandTariff
open Uniform2752InteriorBandTariffCheck (TK)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000

abbrev Entry := (Nat × Nat) × Nat

def matchDegree (e : Entry) := sameDegrees TK e.1.1 e.2 e.1.2

def shares : List Entry := [
  ((28, 210), 27), ((28, 211), 27), ((27, 212), 26), ((28, 213), 26), ((26, 215), 25), ((28, 215), 25),
  ((27, 216), 24), ((25, 217), 24), ((24, 218), 23), ((26, 218), 23), ((28, 218), 23), ((23, 219), 22),
  ((25, 219), 22), ((27, 219), 22), ((26, 220), 24), ((23, 220), 22), ((22, 221), 21), ((23, 221), 21),
  ((25, 222), 21), ((27, 222), 21), ((21, 223), 20), ((22, 223), 20), ((24, 223), 20), ((26, 223), 20),
  ((20, 224), 19), ((21, 224), 19), ((23, 224), 19), ((25, 224), 19), ((20, 225), 19), ((22, 225), 19),
  ((24, 225), 19), ((28, 225), 19), ((19, 226), 18), ((21, 226), 18), ((23, 226), 18), ((27, 226), 18),
  ((28, 226), 18), ((18, 227), 17), ((20, 227), 17), ((22, 227), 17), ((26, 227), 17), ((27, 227), 17),
  ((18, 228), 17), ((19, 228), 17), ((21, 228), 17), ((24, 228), 17), ((25, 228), 17), ((26, 228), 17),
  ((28, 228), 17), ((17, 229), 16), ((18, 229), 16), ((20, 229), 16), ((23, 229), 16), ((25, 229), 16),
  ((27, 229), 16), ((16, 230), 15), ((17, 230), 15), ((19, 230), 15), ((22, 230), 15), ((24, 230), 15),
  ((26, 230), 15), ((16, 231), 15), ((17, 231), 15), ((18, 231), 15), ((21, 231), 15), ((23, 231), 15),
  ((25, 231), 15), ((15, 232), 14), ((16, 232), 14), ((17, 232), 14), ((20, 232), 14), ((22, 232), 14),
  ((24, 232), 14), ((14, 233), 13), ((15, 233), 13), ((16, 233), 13), ((19, 233), 13), ((21, 233), 13),
  ((23, 233), 13), ((14, 234), 13), ((15, 234), 13), ((18, 234), 13), ((20, 234), 13), ((22, 234), 13),
  ((13, 235), 12), ((14, 235), 12), ((16, 235), 12), ((17, 235), 12), ((19, 235), 12), ((21, 235), 12),
  ((12, 236), 11), ((13, 236), 11), ((15, 236), 11), ((18, 236), 11), ((20, 236), 11), ((11, 237), 10),
  ((12, 237), 10), ((13, 237), 10), ((14, 237), 10), ((17, 237), 10), ((19, 237), 10), ((11, 238), 10),
  ((12, 238), 10), ((13, 238), 10), ((16, 238), 10), ((18, 238), 10), ((10, 239), 9), ((11, 239), 9),
  ((12, 239), 9), ((15, 239), 9), ((17, 239), 9), ((9, 240), 8), ((10, 240), 8), ((11, 240), 8),
  ((14, 240), 8), ((16, 240), 8), ((8, 241), 7), ((10, 241), 7), ((11, 241), 7), ((13, 241), 7),
  ((15, 241), 7), ((8, 242), 7), ((9, 242), 7), ((10, 242), 7), ((12, 242), 7), ((14, 242), 7),
  ((7, 243), 6), ((9, 243), 6), ((11, 243), 6), ((13, 243), 6), ((6, 244), 5), ((7, 244), 5),
  ((8, 244), 5), ((9, 244), 5), ((10, 244), 5), ((12, 244), 5), ((5, 245), 4), ((6, 245), 4),
  ((7, 245), 4), ((8, 245), 4), ((9, 245), 4), ((11, 245), 4), ((7, 246), 4), ((8, 246), 4),
  ((10, 246), 4), ((5, 247), 4), ((6, 247), 4), ((7, 247), 4), ((9, 247), 4), ((8, 248), 6),
  ((5, 249), 4), ((6, 249), 4), ((7, 249), 4), ((5, 250), 4), ((6, 250), 4), ((5, 251), 4)]

theorem shares_ok : shares.all matchDegree = true := by decide +kernel

def representative (q c : Nat) : Nat := (shares.lookup (q,c)).getD q

private theorem get {xs : List Entry} {q c r : Nat} (h : xs.lookup (q,c) = some r) :
    ((q,c),r) ∈ xs := by
  induction xs with
  | nil => simp at h
  | cons e xs ih =>
    rcases e with ⟨k,v⟩
    by_cases eq : k = (q,c)
    · subst k
      simp at h
      subst v
      exact List.mem_cons_self
    have ne : ((q,c) == k) = false := by
      cases h' : (q,c) == k with
      | false => rfl
      | true => exact (eq (eq_of_beq h').symm).elim
    exact List.mem_cons_of_mem _ (ih (by simpa only [List.lookup,ne] using h))

theorem representative_eq (q c : Nat) : tariff TK q c = tariff TK (representative q c) c := by
  unfold representative
  cases e : shares.lookup (q,c) with
  | none => rfl
  | some r =>
    have h := List.all_eq_true.mp shares_ok _ (get e)
    exact tariff_agree (q := q) (r := r) (c := c) h

#print axioms representative_eq
end Uniform2752InteriorBandTariff
