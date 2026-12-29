import Uniform2752InteriorBandDominate

/-! A row occurring at any point in a fold is dominated by a
row still present after the last insertion. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Lanes
open Uniform2752InteriorBandTariff
set_option autoImplicit false

abbrev Line := ℕ × Row

def finish (l : List Line) (rs : List Row) :=
  l.foldl (fun rows p => keep rows p.2) rs

theorem final_clean (l : List Line) (rs : List Row) (clean : ∀ p ∈ l, Clean p.2)
    (all : ∀ t ∈ rs, Clean t) : ∀ t ∈ finish l rs, Clean t := by
  induction l generalizing rs with
  | nil => exact all
  | cons p l ih =>
    exact ih (keep rs p.2) (fun a ha => clean a (List.mem_cons_of_mem _ ha))
      (clean_keep rs _ all (clean p List.mem_cons_self))

theorem final_row (x : List ℕ) (l : List Line) (rs : List Row) (clean : ∀ p ∈ l, Clean p.2)
    (all : ∀ t ∈ rs, Clean t) {t : Row} (ht : t ∈ rs ∨ t ∈ l.map Prod.snd) :
    ∃ v ∈ finish l rs, evaluate x t ≤ evaluate x v := by
  induction l generalizing rs t with
  | nil =>
    have h : t ∈ rs := by simpa using ht
    exact ⟨t,h,le_rfl⟩
  | cons p l ih =>
    have c := clean p List.mem_cons_self
    have rest := fun a ha => clean a (List.mem_cons_of_mem p ha)
    have nd := clean_keep rs _ all c
    rw [List.map_cons,List.mem_cons] at ht
    by_cases tail : t ∈ l.map Prod.snd
    · exact ih _ rest nd (Or.inr tail)
    have inNow : t ∈ p.2 :: rs := List.mem_cons.mpr (ht.elim Or.inr
      (fun h => Or.inl (h.resolve_right tail)))
    obtain ⟨u,hu,le⟩ := retained x rs _ all c inNow
    obtain ⟨v,hv,up⟩ := ih _ rest nd (Or.inl hu)
    exact ⟨v,hv,le.trans up⟩

#print axioms final_row
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Lanes
