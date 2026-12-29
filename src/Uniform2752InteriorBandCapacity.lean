import Uniform2752InteriorBandIntervalGrid

/-! Exact exclusion count for smaller marker intervals, with
the same available-site formula as the tariff calculation. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Grid
open Finset Uniform2752InteriorBandTariff
open scoped Classical
noncomputable section
set_option autoImplicit false

def free (i r : Fin 8) (x : ℕ) :=
  (range (W (width i))).filter fun j => ¬ cells i j ⊆ cells r x

theorem capacity {i r : Fin 8} (lt : i < r)
    {x : ℕ} (size : start r x + width r ≤ 256) :
    (free i r x).card ≤ available (width i) (width r) := by
  have wr := ((constants i).2.2 r lt).1
  rw [available]
  split
  · exact (card_le_card (filter_subset _ _)).trans (card_range _).le
  rename_i h
  have sub : cut i r x ⊆ range (W (width i)) :=
    fun _ hj => (excluded lt (fun e => h (Or.inr e)) size hj).1
  have ok : free i r x ⊆ range (W (width i)) \ cut i r x := by
    intro j hj
    obtain ⟨mem,out⟩ := mem_filter.mp hj
    exact mem_sdiff.mpr ⟨mem,fun bad => out (excluded lt (fun e => h (Or.inr e)) size bad).2⟩
  have le := card_le_card ok
  rw [card_sdiff_of_subset sub,card_range,cut,Nat.card_Ico] at le
  exact le.trans (by omega)

#print axioms capacity
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Grid
