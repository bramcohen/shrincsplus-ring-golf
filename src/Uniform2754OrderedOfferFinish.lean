import Uniform2754OrderedOfferTag
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies} {u : Archive n}
    {x : Fin n → Seed} {b : Bonus n}


namespace Offers

def finish (w : Contacts.Path) (D : Finset Seed) (l : Lane) (C : ℚ) : Prop :=
  (l=.none → (D.card:ℚ) ≤ C) ∧
    ∀ h : Status, (h=.pending ∨ h=.centered) → l ≠ .none → (h.live=true ↔ l=.centered) →
      ∃ W, Flex.Input play w (D.filter fun r => ((play r).site 36=w.site 36 ↔ h.live=true)) h W ∧
        W (!h.live) ≤ C

theorem finish.mono {D : Finset Seed} {l : Lane} {C C' : ℚ}
    (ok : finish w D l C) (le : C ≤ C') : finish w D l C' := by
  refine ⟨fun hl => (ok.1 hl).trans le,?_⟩
  intro h plain use key
  obtain ⟨W,input,bound⟩ := ok.2 h plain use key
  exact ⟨W,input,bound.trans le⟩

theorem finishReady {D : Finset Seed} {l : Lane} {C : Account} {N : ℕ}
    (ok : ready w 36 D C) (hot : C.hot=true ↔ l=.centered) (sz : D.card ≤ N)
    (terminal : l ≠ .c) (terminal' : l ≠ .d) :
    finish w D l (reserve N C 36 l) := by
  constructor
  · rintro rfl
    simp only [reserve,if_true,settle,Bool.false_eq_true,if_false]
    split
    · exact Nat.cast_le.mpr sz
    next h => exact unused (ok _ (Subset.refl _)) (fun e => False.elim (h e))
  intro h plain use key
  have hl : h.live=C.hot := by
    have q := key.trans hot.symm
    cases a : h.live <;> cases b : C.hot <;> simp [a,b] at q ⊢
  rw [reserve,if_neg use]
  have earliest36 : earliest 36 l = 36 ∨ l=.c ∨ l=.d := by cases l <;> simp [earliest]
  have p := discount (ok (D.filter fun r => ((play r).site 36=w.site 36 ↔ h.live=true)) (filter_subset _ _))
    h plain (fun r hr => (mem_filter.mp hr).2) hl
  rw [show earliest 36 l=36 by
    rcases earliest36 with e|e|e
    · exact e
    · exact False.elim (terminal e)
    exact False.elim (terminal' e)]
  exact p

#print axioms finishReady
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
