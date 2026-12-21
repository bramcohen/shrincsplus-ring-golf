import Uniform2754OrderedHelperSlot
import Uniform2754OrderedMixBound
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








def choices (D : Fin n → Choice) := Fintype.piFinset fun b => (D b).options
def weights (D : Fin n → Choice) (r : Fin n → ℕ) := ∏ b,(D b).weight (r b)
def fees (D : Fin n → Choice) (r : Fin n → ℕ) : Terms n :=
  ⟨fun b => (D b).accept (r b),fun b => (D b).charge (r b)⟩
def blocks (V : Fin n → Ticket → ℕ → Finset (Core k)) (x : Ticket) (r : Fin n → ℕ) :=
  fun b => V b x (r b)

structure Family (w : Contacts.Path) (j s : ℕ) (k : Fin 3)
    (U : Fin n → Finset (Core k)) (a : Fin n)
    (D : Fin n → Choice) (V : Fin n → Ticket → ℕ → Finset (Core k)) : Prop where
  source : (Fintype.piFinset (tickets U)).Nonempty
  index : (D a).options = {0}
  unit : (D a).weight 0=1
  same : ∀ x,V a x 0=U a
  other : ∀ b,b≠a → Slot w j s k (U b) (D b) (V b)

variable {U : Fin n → Finset (Core k)} {a : Fin n} {D : Fin n → Choice}
    {V : Fin n → Ticket → ℕ → Finset (Core k)} {r : Fin n → ℕ}

theorem Family.base (h : Family w j s k U a D V) (hr : r∈choices D) : r a=0 := by
  have atA := Fintype.mem_piFinset.mp hr a
  change r a∈(D a).options at atA
  rwa [h.index,mem_singleton] at atA

theorem Family.nonneg (h : Family w j s k U a D V) (hr : r∈choices D) : 0 ≤ weights D r := by
  apply prod_nonneg
  intro b _
  by_cases eq : b=a
  · subst b
    rw [h.base hr,h.unit]
    exact zero_le_one
  exact (h.other b eq).nn _ (Fintype.mem_piFinset.mp hr b)

theorem Family.covering (h : Family w j s k U a D V)
    (pre : Paired.Forest.Prefix (j+1) w (Event.path k x)) :
    Covering U a (choices D) (blocks V x) (weights D) := by
  refine ⟨h.source,?_,?_,?_⟩
  · intro z hz
    rw [blocks,h.base hz,h.same]
  · intro y hy
    have entry (b : Fin n) : ∃ r∈(D b).options,y b ∈ population k (V b x r) := by
      have mem := Fintype.mem_piFinset.mp hy b
      by_cases eq : b=a
      · subst b
        exact ⟨0,by rw [h.index];exact mem_singleton_self _,by rw [h.same];exact mem⟩
      exact (h.other b eq).cover _ pre _ mem
    choose z hz mem using entry
    exact ⟨z,Fintype.mem_piFinset.mpr hz,Fintype.mem_piFinset.mpr mem⟩
  intro z hz
  refine boxCard (tickets U) (fun b i => population k (V b x i)) (fun b => (D b).weight) z ?_
  intro b
  by_cases eq : b=a
  · subst b
    rw [h.base hz,h.same,h.unit,mul_one]
    rfl
  exact (h.other b eq).count _ pre _ (Fintype.mem_piFinset.mp hz b)
#print axioms Family.covering
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
