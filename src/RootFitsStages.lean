import RootFitsMasks
namespace Short2755.Primary.RootGame.FitsCert.Masks
open Windows RateAudit Finset Grid.Join.CoverageSplit.RootInput Placement.Decode
open ShrincsGolfCandidate.CodeW Offer
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
set_option Elab.async false

variable (F : Frozen)
def offerAt (p : P) := F.offer (pos p) (tops (F.table (pos p)) (Offer.owners (pos p)) default)

-- Only ask for agreement on words that actually reach the next stage.
structure Stages (a : Bad) : Prop where
  leaf : ∀ p, offerAt F p = none ↔ p ∈ a.leaf
  branch : ∀ p u, offerAt F p = some u →
    (F.upper (pos p) 0 u = none ↔ p.2 ∈ a.branch)
  tail : ∀ p u v, offerAt F p = some u → F.upper (pos p) 0 u = some v →
    (F.upper (pos p) 1 v = none ↔ p.2.2 ∈ a.tail)
  top : ∀ p u v w, offerAt F p = some u → F.upper (pos p) 0 u = some v →
    F.upper (pos p) 1 v = some w → F.upper (pos p) 2 w ≠ none

private theorem go (k : ℕ) (u : Offer.Word) (f : Offer.Word → Except ℕ Offer.Word) :
    (atCode k (some u) >>= f) = f u := rfl

variable (a : Bad) (s : Stages F a)
include s in
theorem recorded (p : P) :
    observed F p = if p ∈ a.leaf then some 0 else if p.2 ∈ a.branch then some 1
      else if p.2.2 ∈ a.tail then some 2 else none := by
  unfold observed Offer.failure search
  rw [←offerAt]
  cases e : offerAt F p with
  | none => rw [if_pos ((s.leaf p).mp e)]; rfl
  | some u =>
    rw [go,if_neg (show p ∉ a.leaf by simp [←s.leaf p,e])]
    cases d : F.upper (pos p) 0 u with
    | none =>
      rw [if_pos ((s.branch p u e).mp d)]
      rfl
    | some v =>
      rw [go,if_neg (show p.2 ∉ a.branch by simp [←s.branch p u e,d])]
      cases z : F.upper (pos p) 1 v with
      | none =>
        rw [if_pos ((s.tail p u v e d).mp z)]
        rfl
      | some w =>
        rw [go,if_neg (show p.2.2 ∉ a.tail by simp [←s.tail p u v e d,z])]
        cases y : F.upper (pos p) 2 w with
        | none => exact False.elim (s.top p u v w e d z y)
        | some v' => rfl

include s in
theorem stagesGood : Caps F ∧ Closed F := by
  have code := recorded F a s
  have branch (p : P) (h : observed F p=some 1) : p.2 ∈ a.branch := by
    rw [code] at h
    split_ifs at h <;> simp_all only [reduceCtorEq,Option.some.injEq]; omega
  have tail (p : P) (h : observed F p=some 2) : p.2.2 ∈ a.tail := by
    rw [code] at h
    split_ifs at h <;> simp_all only [reduceCtorEq,Option.some.injEq]; omega
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · apply le_trans _ a.h0
    apply card_le_card
    intro p hp
    obtain ⟨n,nb,nt⟩ := mem_filter.mp hp
    have hn := (mem_filter.mp n).2
    rw [code] at hn
    by_contra h
    rw [if_neg h] at hn
    by_cases b : p.2 ∈ a.branch
    · exact nb (mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,by rw [code,if_neg h,if_pos b]⟩,rfl⟩)
    rw [if_neg b] at hn
    by_cases t : p.2.2 ∈ a.tail
    · exact nt (mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,by rw [code,if_neg h,if_neg b,if_pos t]⟩,rfl⟩)
    exact hn (if_neg t)
  · apply le_trans _ a.h1
    apply card_le_card
    intro u hu
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    exact branch p (mem_filter.mp hp).2
  · apply le_trans _ a.h2
    apply card_le_card
    intro u hu
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    exact tail p (mem_filter.mp hp).2
  · intro p q h e
    have b : q.2 ∈ a.branch := e ▸ branch p h
    rw [code,if_pos b]
    split <;> simp
  · intro p q h e
    have t : q.2.2 ∈ a.tail := e ▸ tail p h
    rw [code,if_pos t]
    split_ifs <;> simp
  · intro p
    rw [code]
    split_ifs <;> decide

#print axioms stagesGood
end
end Short2755.Primary.RootGame.FitsCert.Masks
