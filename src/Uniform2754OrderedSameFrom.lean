import Uniform2754OrderedContinuing
import Uniform2754OrderedGuardedMean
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



variable {H : Fin n → Bool} {P : Fin n → Contacts.Path} {l : Rows (Fin n)}
    {ranks : DrawRanks n} {pick : Fin 4 → Fin n}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing
variable {A : Fin n → Contacts.Path} {W : Contacts.Path} {i j : ℕ}

structure SameFrom (s : ℕ) (a w : Contacts.Path) : Prop where
  site : ∀ j,s ≤ j → j ≤ 46 → a.site j=w.site j
  dir : ∀ j,s ≤ j → j < 46 → a.dir j=w.dir j

theorem fromSwitch {a : Contacts.Path} {c : Aux} (h : Switched a w c) :
    SameFrom s (completePath w c) a := by
  constructor
  · intro j _ hi
    by_cases lo : j ≤ 45
    · exact (h.done lo).symm
    rw [show j=45+1 by omega,(completePath w c).follows 45,a.follows 45,h.done le_rfl,h.lo]
    rfl
  intro j _ hi
  by_cases lo : j<44
  · exact (show (completePath w c).dir j=w.dir j by simp [completePath,lo]).trans
      (h.agree.2 j lo).symm
  rcases (show j=44 ∨ j=45 by omega) with rfl|rfl
  · exact h.hi.symm
  exact h.lo.symm

theorem SameFrom.sibling (eq : SameFrom s w W) (lo : s ≤ i) (hi : i<46) :
    Sibling w i=Sibling W i := by
  rw [Sibling,Sibling,eq.site i lo hi.le,eq.dir i lo hi]

theorem joinedFrom (eq : ∀ k, SameFrom s (P k) (A k)) (lo : s ≤ i) (hi : i+j ≤ 46)
    (y : Site) (h : Joined (paths P) j i y) : Joined (paths A) j i y := by
  induction j generalizing i y with
  | zero =>
    obtain ⟨k,hit⟩ := h
    exact ⟨k,((eq k).site i lo (by omega)).symm.trans hit⟩
  | succ j ih =>
    intro b
    rcases h b with seen|⟨k,send⟩
    · exact Or.inl (ih (by omega) (by omega) _ seen)
    right
    refine ⟨k,?_⟩
    change step ((A k).site i) (!((A k).dir i)) = _
    rw [←(eq k).site i lo (by omega),←(eq k).dir i lo (by omega)]
    exact send

#print axioms fromSwitch
#print axioms joinedFrom
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
