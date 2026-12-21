import Uniform2754OrderedPhaseGroup
import Uniform2754OrderedCovering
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
    {R : Ranks (Fin n)} {M : Policies}
    {b : Bonus n}

namespace Offers
open Reentry.Partial.Ordered
variable {D E : Finset Seed} {P : ℚ} {start lag date rad time : ℕ}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Paired.Forest

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.Survival
variable {A : Finset (Core k)} {j i : ℕ}

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Reentry.Uniform2754.HighSource
variable {p : Fin 44} {x : Ticket} {d : ℕ} {H : Ticket → Prop}



open _root_.Uniform2754.PriceBridge.OrderedReserve.Conditional
open Continuing (tickets)







structure Choice where
  options : Finset ℕ
  weight : ℕ → ℚ
  accept : ℕ → Bool → Prop
  charge : ℕ → Lane → ℚ

def Choice.single (accept : Bool → Prop) (charge : Lane → ℚ) : Choice :=
  ⟨{0},fun _ => 1,fun _ => accept,fun _ => charge⟩

def Choice.center (lag : ℕ) : Choice :=
  ⟨Iic lag,fun i => 1/(2:ℚ)^depth lag i,portionAccept lag,portionFee lag⟩

structure Slot (w : Contacts.Path) (j s : ℕ) (k : Fin 3) (A : Finset (Core k))
    (D : Choice) (V : Ticket → ℕ → Finset (Core k)) : Prop where
  nn : ∀ r∈D.options,0 ≤ D.weight r
  cover : ∀ x : Ticket,Paired.Forest.Prefix (j+1) w (Event.path k x) →
    ∀ y∈population k A,∃ r∈D.options,y∈population k (V x r)
  count : ∀ x : Ticket,Paired.Forest.Prefix (j+1) w (Event.path k x) →
    ∀ r∈D.options,((population k (V x r)).card:ℚ)=(population k A).card * D.weight r
  full : ∀ x : Ticket,Paired.Forest.Prefix (j+1) w (Event.path k x) →
    ∀ r∈D.options,(population k (V x r)).Nonempty
  supply : ∀ x : Ticket,Paired.Forest.Prefix (j+1) w (Event.path k x) →
    ∀ r∈D.options,∀ G d,Grouped (Event.path k x) s G d (Event.path k)
      (population k (V x r)) (D.accept r) (D.charge r)

theorem Slot.single (one : (population k A).Nonempty) (test : Bool → Prop) (fee : Lane → ℚ)
    (h : ∀ x : Ticket,Paired.Forest.Prefix (j+1) w (Event.path k x) → ∀ G d,
      Grouped (Event.path k x) s G d (Event.path k) (population k A) test fee) :
    Slot w j s k A (.single test fee) (fun _ _ => A) := by
  exact ⟨fun _ _ => zero_le_one,fun _ _ _ hy => ⟨0,mem_singleton_self _,hy⟩,
    fun _ _ _ _ => (mul_one _).symm,fun _ _ _ _ => one,fun x pre _ _ => h x pre⟩

theorem Slot.center (e : Slice k A w j P .centered) (one : (population k A).Nonempty)
    (short : lag ≤ 3) (hi : j+1+lag ≤ 32) :
    Slot w j (j+1+lag) k A (.center lag)
      (fun x r => phase k A (Event.path k x) (j+1) lag r) := by
  obtain ⟨u,hu⟩ := one
  have nz : A.Nonempty := ⟨_,inPopulation.mp hu⟩
  refine ⟨fun _ _ => by simp only [Choice.center];positivity,?_,?_,?_,?_⟩
  · intro x pre y hy
    have mem := inPopulation.mp hy
    obtain ⟨r,hr,h⟩ := existsPiece _ _ _ lag ((prefixSlice e pre).live rfl _ mem)
    exact ⟨r,hr,inPopulation.mpr (mem_filter.mpr ⟨mem,h⟩)⟩
  · intro x pre r hr
    exact phaseTicketCount (prefixSlice e pre) short hi (mem_Iic.mp hr)
  · intro x pre r hr
    apply card_pos.mp
    apply (Nat.cast_pos (α:=ℚ)).mp
    rw [phaseTicketCount (prefixSlice e pre) short hi (mem_Iic.mp hr)]
    exact mul_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨u,hu⟩)) (by positivity)
  intro x pre r hr G d
  exact phaseGroup (prefixSlice e pre) nz short hi (mem_Iic.mp hr)
#print axioms Slot.single
#print axioms Slot.center
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
