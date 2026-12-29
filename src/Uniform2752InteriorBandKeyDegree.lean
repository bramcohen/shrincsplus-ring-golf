import Uniform2752InteriorBandTariff
import Mathlib

/-! A key determines the positive degree up to four, because
every summand is one modulo four. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Loop
open Uniform2752InteriorBandTariff
set_option autoImplicit false

private theorem pow5 (n : ℕ) : ∃ d : ℕ, 5^n = 1 + 4*d := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨d,h⟩ := ih
    exact ⟨1+5*d,by rw [pow_succ,h]; ring⟩

theorem congruent (xs : List ℕ) : ∃ d : ℕ, keyOf xs = xs.length + 4*d := by
  suffices h : ∀ a : ℕ, ∃ d : ℕ, xs.foldl (fun s c => s+5^c) a = a + xs.length + 4*d by
    simpa only [keyOf,zero_add] using h 0
  induction xs with
  | nil => exact fun a => ⟨0,by simp⟩
  | cons i xs ih =>
    intro a
    obtain ⟨d,h⟩ := ih (a+5^i)
    obtain ⟨b,e⟩ := pow5 i
    refine ⟨d+b,?_⟩
    rw [List.foldl_cons,List.length_cons,h,e]
    omega

theorem key_degree {xs ys : List ℕ} (x : xs.length ≤ 4)
    (pos : 0 < ys.length) (y : ys.length ≤ 4) (eq : keyOf xs = keyOf ys) :
    xs.length = ys.length := by
  obtain ⟨i,h⟩ := congruent xs
  obtain ⟨j,k⟩ := congruent ys
  by_cases z : xs = []
  · rw [z] at eq
    change 0 = keyOf ys at eq
    omega
  have := List.length_pos_of_ne_nil z
  omega

#print axioms key_degree
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Loop
