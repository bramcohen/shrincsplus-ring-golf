import Uniform2754OrderedCensusSum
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




open Reentry.Uniform2754.HighSource.Rolling

namespace CensusSum


attribute [local instance] laneFinite

def screen (accept : Fin n → Bool → Prop) (ρ : Fin n → Lane → ℚ)
    (i : Fin n) (l : Lane) : ℚ :=
  if accept i (decide (l=.centered)) then ρ i l else 0

def starts (accept : Fin n → Bool → Prop) : Finset (Lanes n) :=
  univ.filter fun a => liveLanes a ∈ selectedFlags accept

theorem starts_iff (accept : Fin n → Bool → Prop) (a : Lanes n) :
    a∈starts accept ↔ liveLanes a∈selectedFlags accept := by
  simp only [starts,mem_filter,mem_univ,true_and]

theorem screen_eq (accept : Fin n → Bool → Prop) (ρ : Fin n → Lane → ℚ) (a : Lanes n) :
    firstCost (screen accept ρ) a =
      if liveLanes a∈selectedFlags accept then firstCost ρ a else 0 := by
  split
  next h =>
    apply prod_congr rfl
    intro i _
    exact if_pos ((mem_filter.mp h).2 i)
  next h =>
    have miss : ¬∀ i,accept i (liveLanes a i) := fun all =>
      h (mem_filter.mpr ⟨mem_univ _,all⟩)
    obtain ⟨i,no⟩ := not_forall.mp miss
    exact prod_eq_zero (mem_univ i) (if_neg no)

def scaled (T : Table) : Table := fun c => (Colors.scale c:ℚ) * T c

theorem startCost (accept : Fin n → Bool → Prop) (ρ : Fin n → Lane → ℚ)
    (T : ℕ → Table) (s : ℕ) :
    (∑ a∈starts accept,firstCost ρ a * Colors.rescale T s a) =
      run n (screen accept ρ) (scaled (T s)) := by
  rw [←score_eq,score,starts,sum_filter]
  apply sum_congr rfl
  intro a _
  rw [screen_eq,ite_mul,zero_mul]
  rfl
#print axioms startCost
end CensusSum
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
