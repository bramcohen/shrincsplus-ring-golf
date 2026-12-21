import Uniform2754OrderedSwitchPrefix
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



variable {h : ℕ}


def portion (k : Fin 3) (x : Ticket) (p : Fin 44) (g h i : ℕ) (H : Ticket → Prop) :=
  (batchOf H).filter fun y =>
    Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.Survival.piece (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.carry k x p g y) (Event.path k x) (p.val+1+g) h i

theorem portionCost (stop : pattern p.val g (len g g) x)
    (ex : Exposed k (p.val+1+g) H) (short : h ≤ 3) (hi : p.val+1+g+h ≤ 44) :
    ((portion k x p g h i H).card:ℚ) ≤ (batchOf H).card / (2:ℚ)^depth h i := by
  apply sparseCount (pieceSparse _ (switchSparse (p:=p) (x:=x) ex)
    (filter_subset ..) (fun y _ => switchBase stop k y) short hi (i:=i) ?_)
  exact fun _ hy => (mem_filter.mp hy).2

theorem portionSparse (ex : Exposed k (p.val+1+g) H) (hi : p.val+1+g+h ≤ 44) :
    Sparse (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.carry k x p g) blank (portion k x p g h i H)
      (p.val+1+g+depth h i) (portion k x p g h i H).card := by
  let z := Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.Survival.target (Event.path k x) (p.val+1+g) h i
  let C := fun y => (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.carry k x p g y).site (p.val+1+g+depth h i)=z
  have same : portion k x p g h i H = batchOf (fun y => H y ∧ C y) := by
    ext y
    unfold portion batchOf
    simp only [mem_filter,mem_univ,true_and]
    rfl
  rw [same]
  exact switchSparseLater ((ex.later (by omega)).both
    (switchVisible (by unfold depth;omega) z))

theorem portionCover (stop : pattern p.val g (len g g) x) (y : Ticket) (hy : y ∈ batchOf H) :
    ∃ i∈Iic h, y∈portion k x p g h i H := by
  obtain ⟨i,hi,sel⟩ := existsPiece (l:=h) _ _ _ (switchBase stop k y)
  exact ⟨i,hi,mem_filter.mpr ⟨hy,sel⟩⟩
#print axioms portionCost
#print axioms portionSparse
#print axioms portionCover
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
