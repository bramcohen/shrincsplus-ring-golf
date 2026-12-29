import Uniform2752InteriorBandActualBound

/-! Translate the eight weight classes back to natural weights. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Parts
open Uniform2752InteriorBandTariff Grid
set_option autoImplicit false

def idx (b : ℕ) : Kind := ⟨min 7 (code b),by omega⟩

theorem inverse : ∀ i : Kind, idx (width i) = i := by decide +kernel

def lift (j : Counts) (b : ℕ) := if width (idx b) = b then j (idx b) else 0

theorem lift_width (j : Counts) (i : Kind) : lift j (width i) = j i := by
  simp [lift,inverse]

theorem lift_le {j : Counts} {xs : List ℕ} (le : j ≤ vector xs) (b : ℕ) :
    lift j b ≤ xs.count b := by
  unfold lift
  split
  · rename_i eq
    have h := le (idx b)
    rw [vector,eq] at h
    exact h
  exact Nat.zero_le _

def regular (xs : List ℕ) := ∀ b ∈ xs, width (idx b) = b

private theorem max_spec (xs : List ℕ) (a : ℕ) :
    a ≤ xs.foldl max a ∧ (∀ b ∈ xs, b ≤ xs.foldl max a) ∧
    (xs.foldl max a = a ∨ xs.foldl max a ∈ xs) := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨lo,all,h⟩ := ih (max a x)
    rw [List.foldl_cons]
    refine ⟨by omega,?_,?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · omega
      exact all _ hb
    rw [List.mem_cons]
    rcases h with e|h
    · omega
    exact Or.inr (Or.inr h)

theorem highest {xs : List ℕ} (ok : regular xs) (ne : xs ≠ []) :
    xs.foldl max 0 = width (peak (vector xs)) := by
  let r := peak (vector xs)
  have high := peak_top (vector xs)
  have pos (b : ℕ) (hb : b ∈ xs) : 0 < vector xs (idx b) := by
    rw [vector,ok b hb]
    exact List.count_pos_iff.mpr hb
  rcases high with ⟨hr,limit⟩|zero
  · obtain ⟨_,all,h⟩ := max_spec xs 0
    refine le_antisymm ?_ (all _ (List.count_pos_iff.mp hr))
    rcases h with e|mem
    · omega
    have le : idx (xs.foldl max 0) ≤ r := le_of_not_gt fun gt =>
      (Nat.ne_of_gt (pos _ mem)) (limit _ gt)
    exact (ok _ mem).ge.trans (Nat.pow_le_pow_right (by decide : 0 < 2) le)
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil xs ne
  exact ((Nat.ne_of_gt (pos b hb)) (zero _)).elim

#print axioms highest
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Parts
