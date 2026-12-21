import Uniform2754OrderedAssignedSlot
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




namespace SameSlots
variable {d : ℕ} (f h : Fin d ↪ Fin n)

def move (b : Fin n) : Fin n :=
  if p : ∃ i,f i=b then h p.choose else b

theorem atSlot (i : Fin d) : move f h (f i) = h i := by
  have p : ∃ k,f k=f i := ⟨i,rfl⟩
  rw [move,dif_pos p,f.injective p.choose_spec]

theorem offSlot {b : Fin n} (out : b∉univ.image f) : move f h b=b := by
  exact dif_neg fun ⟨i,hi⟩ => out (mem_image.mpr ⟨i,mem_univ _,hi⟩)

theorem back (same : univ.image f = univ.image h) :
    Function.LeftInverse (move h f) (move f h) := by
  intro b
  by_cases inF : b∈univ.image f
  · obtain ⟨i,_,rfl⟩ := mem_image.mp inF
    rw [atSlot,atSlot]
  rw [offSlot f h inF,offSlot h f (by rwa [←same])]

def exchange (same : univ.image f = univ.image h) : Equiv.Perm (Fin n) :=
  ⟨move f h,move h f,back f h same,back h f same.symm⟩

#print axioms exchange
end SameSlots
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
