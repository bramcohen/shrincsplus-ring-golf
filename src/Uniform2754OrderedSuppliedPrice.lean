import Uniform2754OrderedHelperSupply
import Uniform2754OrderedFlagDepartures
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
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies}
    {x : Fin n → Seed} {b : Bonus n}

namespace Offers
open Reentry.Partial.Ordered
variable {D E : Finset Seed} {P : ℚ} {start lag date rad time : ℕ}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Paired.Forest

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.Survival
variable {A : Finset (Core k)} {j i : ℕ}

variable {G d : ℕ}

def selectedFlags (accept : Fin n → Bool → Prop) :=
  univ.filter fun H : Fin n → Bool => ∀ k,accept k (H k)

structure Carried (w : Contacts.Path) (s G d : ℕ) {X : Type}
    (p : X → Contacts.Path) (T : Finset X) : Prop where
  realize : ∃ (date : ℕ) (U : Finset Seed), U.Nonempty ∧ stable U ∧ Release (w.site 0) 0 s date p T U ∧
    (∀ x∈U,prefixRun (play x) (shiftGoal w) s G d) ∧
    (∀ x∈U,(play x).site s=(shiftGoal w).site s) ∧
    ((d=G ∨ d<36-s) → 2^46 ≤ (U.card:ℚ) * 2^min G (d+1))

theorem suppliedPrice {X : Type} (hi : s ≤ 44) (A : Fin n → X → Contacts.Path)
    (T : Fin n → Finset X) (source : (Fintype.piFinset T).Nonempty)
    (accept : Fin n → Bool → Prop) (ρ : Fin n → Lane → ℚ) (carrier : Fin n)
    (hot : accept carrier true)
    (center : Carried w s G d (A carrier) (T carrier))
    (helpers : ∀ k,k≠carrier → Supplied w s G d (A k) (T k) (accept k) (ρ k)) :
    ∃ S,FlagDeparture 0 s G d (selectedFlags accept) carrier ρ
      (physicalAverage s w A T) (tapeOf w) S := by
  have entries (k : Fin n) :
      ∃ (date : ℕ) (U : Finset Seed),U.Nonempty ∧ stable U ∧
        Release (w.site 0) 0 s date (A k) (T k) U ∧
        (∀ x∈U,accept k (live (play x) (shiftGoal w) s)) ∧
        (k=carrier → (∀ x∈U,prefixRun (play x) (shiftGoal w) s G d) ∧
          (∀ x∈U,(play x).site s=(shiftGoal w).site s) ∧
          ((d=G ∨ d<36-s) → 2^46 ≤ (U.card:ℚ) * 2^min G (d+1))) ∧
        (k≠carrier → ∀ b,accept k b →
          allowance (shiftGoal w) U s b (fun l => ρ k l * U.card) G d) := by
    by_cases eq : k=carrier
    · subst k
      obtain ⟨r,U,one,st,rel,run,base,mass⟩ := center.realize
      refine ⟨r,U,one,st,rel,?_,fun _ => ⟨run,base,mass⟩,fun ne => (ne rfl).elim⟩
      intro x hx
      have on : live (play x) (shiftGoal w) s=true :=
        (Reentry.sameCenter _ _ _ 0).mpr (base x hx)
      rw [on]
      exact hot
    obtain ⟨r,U,one,st,rel,flags,pay⟩ := (helpers k eq).realize
    exact ⟨r,U,one,st,rel,flags,fun e => (eq e).elim,fun _ => pay⟩
  choose r U one st rel flags atCenter fee using entries
  obtain ⟨run,base,mass⟩ := atCenter carrier rfl
  have dest : (Fintype.piFinset U).Nonempty := by
    choose x hx using one
    exact ⟨x,Fintype.mem_piFinset.mpr hx⟩
  refine ⟨U,st,?_,run,base,mass,?_,?_⟩
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,fun k => flags k (x k) (Fintype.mem_piFinset.mp hx k)⟩
  · intro H hH k diff
    exact fee k diff (H k) ((mem_filter.mp hH).2 k)
  exact releasedPrice (Nat.zero_le _) hi (targetOrigin w (Nat.zero_le _) hi) rel source dest
#print axioms suppliedPrice
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
