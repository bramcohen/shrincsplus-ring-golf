import Uniform2752InteriorHistoryOrder
import Uniform2752InteriorHistoryPrefix

/-! Exclusion sets common to all completions of the same prefix.
The end-center case uses two different arguments on either side
of the block boundary. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.BandOrder
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {Λ ι : Type} {tape : Tape Λ} {target : ℕ → Fin 2049}
    {s a : ℕ} {z : Fin 2049}

theorem earlier_slot {C : Finset Λ} (center : centered tape target a C)
    (site : Ordinary tape target s z) (lo : a ≤ s) (hi : s ≤ a+4) :
    ∀ l ∈ C, tape.pos l s ≠ z :=
  fun l hl => site.excludes (center l hl) lo (by omega)

theorem extra_exclusion {C earlier : Finset Λ}
    (center : centered tape target a C)
    (site : Ordinary tape target s z) (lo : a ≤ s) (hi : s < a+4)
    (past : ∀ l ∈ earlier, ∃ t, a ≤ t ∧ t ≤ s ∧ Ordinary tape target t (tape.pos l t))
    {l : Λ} (hit : tape.pos l s = z) (distinct : l ∉ earlier) :
    (C ∪ earlier).card = C.card + earlier.card ∧ l ∉ C ∪ earlier := by
  have dis : Disjoint C earlier := by
    refine disjoint_left.mpr fun i hC he => ?_
    obtain ⟨t,atT,ts,ord⟩ := past i he
    exact ord.excludes (center i hC) atT (by omega) rfl
  refine ⟨card_union_of_disjoint dis,fun mem => ?_⟩
  exact (mem_union.mp mem).elim
    (fun h => site.excludes (center l h) lo (by omega) hit) distinct

theorem later_slot {C : Finset Λ} {x : Record Λ}
    (center : centered tape target (a+4) C)
    (site : Ordinary tape target s z) (lo : a ≤ s) (hi : s ≤ a+12)
    (atDate : x.date = s) (atSite : tape.pos x.label s = z)
    (early : s < a+4 → ∀ i ∈ C, tape.pos i s = target s ∨
      ∃ y : Record Λ, y.label = i ∧ s ≤ y.date ∧ y.date < a+4 ∧
        (s = y.date → x.label ≠ i) ∧ (s < y.date → Framed tape x y)) :
    x.label ∉ C := by
  by_cases late : a+4 ≤ s
  · exact fun h => site.excludes (center x.label h) late (by omega) atSite
  refine ending_exclusion atDate atSite site ?_
  intro i hiC
  rcases early (by omega) i hiC with c|⟨y,h,lt,up,tie,fr⟩
  · exact Or.inl ⟨s,le_rfl,by omega,c⟩
  · exact Or.inr ⟨y,h,lt,by omega,tie,fr⟩

/-- An already named token set is invariant under extension. -/
theorem named_prefix {S T : Finset ι} {rank : ι → ℕ} {y : ι} {f g : ι → Λ}
    (pre : Labels.Replay.agrees S rank y f g)
    (named : ∀ x ∈ T, x ∈ S ∧ rank x < rank y) :
    T.image f = T.image g :=
  Finset.image_congr (fun x hx => pre x (named x hx).1 (named x hx).2)

theorem impossible {E : Finset Λ} [Fintype Λ] {d : ℕ}
    (enough : d ≤ E.card) (full : Fintype.card Λ ≤ d) (l : Λ) : l ∈ E := by
  have e : E = univ := eq_of_subset_of_card_le (subset_univ E)
    (by rw [card_univ]; exact full.trans enough)
  rw [e]
  exact mem_univ _

#print axioms earlier_slot
#print axioms extra_exclusion
#print axioms later_slot
#print axioms named_prefix
#print axioms impossible
end
end Short2755.Primary.RootGame.Alias29.Contacts.BandOrder
