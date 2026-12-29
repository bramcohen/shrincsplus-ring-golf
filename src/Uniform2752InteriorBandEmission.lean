import Uniform2752InteriorBandSplit

/-! The leaf emits each listed small-support coefficient. The
degree choice never exceeds the remaining number of slots. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Loop
open Uniform2752InteriorBandTariff Uniform2752InteriorBandValue
set_option autoImplicit false

private theorem fold_limit (limit : ℕ) (xs : List ℕ) (f : (ℕ × ℕ × ℕ) → ℕ → ℕ × ℕ × ℕ)
    (ok : ∀ a i, (f a i).1 = i+1 ∨ (f a i).1 = a.1)
    (bound : ∀ i ∈ xs, i < limit) (a : ℕ × ℕ × ℕ) (ha : a.1 ≤ limit) :
    (xs.foldl f a).1 ≤ limit := by
  induction xs generalizing a with
  | nil => exact ha
  | cons i xs ih =>
    refine ih (fun j h => bound j (List.mem_cons_of_mem _ h)) _ ?_
    rcases ok a i with h | h
    · rw [h]
      exact bound i (by simp)
    rw [h]
    exact ha

theorem degree (K : Consts) (q c top limit : ℕ) : choose K q c top limit ≤ limit := by
  unfold choose
  dsimp only
  apply fold_limit
  · intro a i
    split <;> simp
  · exact fun i hi => List.mem_range.mp hi
  exact Nat.zero_le _

theorem emitted (g : Term → Term) (l : Terms) (T : Terms) {p : Term} (mem : p ∈ l) :
    g p ∈ l.foldl (fun A t => g t :: A) T := by
  induction l generalizing T with
  | nil => simp at mem
  | cons x l ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp mem with rfl | h
    · exact cons_keep g l _ (by simp)
    exact ih _ h

theorem leaf_mem (K : Consts) (q : ℕ) (T : Terms) (Ks : List ℕ) (left : ℕ)
    {J : List ℕ} {v d : ℕ} (eq : d = choose K q left (Ks.foldl max 0) (4 - Ks.length))
    (mem : (J,v) ∈ small d) :
    (J ++ Ks,min K.weight (cdiv (v*K.weight) (left^d))) ∈ leaf K q T Ks left := by
  subst d
  exact emitted (fun t => (t.1 ++ Ks,min K.weight (cdiv (t.2*K.weight)
    (left ^ choose K q left (Ks.foldl max 0) (4 - Ks.length))))) _ T mem

#print axioms degree
#print axioms leaf_mem
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Loop
