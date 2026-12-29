import Uniform2752InteriorBandLoop

/-! Follow an actual large-weight branch through the tariff's
split, before duplicate keys are resolved. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Loop
open Uniform2752InteriorBandTariff Uniform2752InteriorBandValue
set_option autoImplicit false

variable {p : Term} (K : Consts) (q : ℕ)

theorem cons_keep (g : List ℕ × ℕ → Term) (l : Terms)
    (T : Terms) (h : p ∈ T) :
    p ∈ l.foldl (fun A t => g t :: A) T := by
  induction l generalizing T with
  | nil => exact h
  | cons x l ih => exact ih _ (List.mem_cons_of_mem _ h)

theorem growth (fuel : ℕ) (T : Terms) (Ks : List ℕ) (left w : ℕ) (mem : p ∈ T) :
    p ∈ Uniform2752InteriorBandTariff.split K q fuel T Ks left w := by
  induction fuel generalizing T Ks left w with
  | zero => exact mem
  | succ fuel ih =>
    rw [Uniform2752InteriorBandTariff.split]
    split
    · exact List.mem_cons_of_mem _ mem
    split
    · exact cons_keep (fun t => (t.1 ++ Ks,min K.weight (cdiv (t.2*K.weight)
        (left ^ choose K q left (Ks.foldl max 0) (4 - Ks.length)))))
        (small (choose K q left (Ks.foldl max 0) (4 - Ks.length))) T mem
    exact keep (left := left) (w := w)
      (f := fun n A => Uniform2752InteriorBandTariff.split K q fuel A
        (List.replicate n w ++ Ks) (left - n*w) (w/2))
      (fun _ _ h => ih _ _ _ _ h) (T,false) mem (List.range (1 + min (W w) (4 - Ks.length)))

theorem follow (fuel : ℕ) (T : Terms) (Ks : List ℕ) (left w n : ℕ)
    (liveWeight : left ≠ 0) (room : Ks.length ≠ 4) (large : 64 ≤ w)
    (le : n ≤ min (W w) (4 - Ks.length)) (early : ∀ j < n, j*w < left)
    (emit : ∀ A, p ∈ Uniform2752InteriorBandTariff.split K q fuel A
      (List.replicate n w ++ Ks) (left - n*w) (w/2)) :
    p ∈ Uniform2752InteriorBandTariff.split K q (fuel+1) T Ks left w := by
  rw [Uniform2752InteriorBandTariff.split,if_neg (not_or.mpr ⟨liveWeight,room⟩),
    if_neg (not_lt.mpr large)]
  exact visit (f := fun j A => Uniform2752InteriorBandTariff.split K q fuel A
      (List.replicate j w ++ Ks) (left - j*w) (w/2))
    (fun _ _ h => growth K q _ _ _ _ _ h) T le early emit

#print axioms follow
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Loop
