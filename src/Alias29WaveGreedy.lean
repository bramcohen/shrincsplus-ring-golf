import Alias29WaveExcess
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave
open Finset
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
variable {H : Type} [Fintype H] {f : H → ℕ} {n : ℕ}
structure Selection (f : H → ℕ) (n : ℕ) (S : Finset H) : Prop where
  paid : n ≤ ∑ a ∈ S, f a
  trim : ∀ a ∈ S, (∑ b ∈ S, f b) < n+f a
  heavier : ∀ a ∈ S, ∀ b ∉ S, f b ≤ f a
theorem select [DecidableEq H] (h : n ≤ ∑ a, f a) : ∃ S, Selection f n S := by
  classical
  let pool := (univ : Finset (Finset H)).filter (fun s => n ≤ ∑ a ∈ s, f a)
  obtain ⟨T,t,m⟩ := exists_min_image pool card ⟨univ,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  let cand := pool.filter (fun s => s.card=T.card)
  obtain ⟨S,s,best⟩ := exists_max_image cand (fun s => ∑ a ∈ s, f a)
    ⟨T,mem_filter.mpr ⟨t,rfl⟩⟩
  obtain ⟨r,c⟩ := mem_filter.mp s
  have p := (mem_filter.mp r).2
  refine ⟨S,p,?_,?_⟩
  · intro a ha
    have e := add_sum_erase S f ha
    by_contra! u
    have q := m (S.erase a) (mem_filter.mpr ⟨mem_univ _,by omega⟩)
    rw [card_erase_of_mem ha] at q
    have := card_pos.mpr (show S.Nonempty from ⟨a,ha⟩)
    omega
  intro a ha b hb
  by_contra! u
  have e := add_sum_erase S f ha
  have l : b ∉ S.erase a := fun z => hb (mem_of_mem_erase z)
  have z := sum_insert (f:=f) l
  have ne := card_pos.mpr (show S.Nonempty from ⟨a,ha⟩)
  have q := best (insert b (S.erase a)) (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,
    by rw [card_insert_of_notMem l,card_erase_of_mem ha];omega⟩)
  omega
#print axioms select
end Short2755.Primary.RootGame.Alias29.Contacts.Wave
