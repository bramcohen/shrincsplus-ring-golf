import Uniform2754OrderedReadRows
import Uniform2754OrderedOfferFirst
import Uniform2754ChainRepairPhysicalDraw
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

variable {i : Fin n} {D : Finset Seed} {C : Account} {P : ℚ}
    {y : List (Record (Fin n))}


variable {a a' w' : Contacts.Path} {Y : ℕ → Run}

theorem selectedRows {a : Fin n → Contacts.Path} (dates : calendar s bs)
    (sel : u.selected bs g q f M z R a w) (i : Fin n) :
    seenRows (a i) w g i u.masks (u.tracks i) bs u.rows := by
  obtain ⟨X,phys,plan,_,eq⟩ := sel
  refine observe dates plan ?_ ?_
  · intro d hd
    rw [eq]
    simpa only [truncate,if_pos hd] using phys i d
  intro d hd
  rw [eq]
  simp only [truncate,if_pos hd]

def reading (w : Contacts.Path) (g : ℕ) (bs : List ℕ) (K : Finset (Fin n))
    (u : Archive n) (i : Fin n) (x : Seed) :=
  seenRows (play x) w g i u.masks (u.tracks i) bs u.rows ∧
    (live (play x) w 36=true ↔ i∈K)

def narrow (w : Contacts.Path) (g : ℕ) (bs : List ℕ) (K : Finset (Fin n))
    (S : Fin n → Finset Seed) (u : Archive n) (i : Fin n) :=
  (S i).filter (reading w g bs K u i)

theorem narrowMem (h : B≤44) (dates : calendar s bs)
    (sel : u.selected bs g q f M (terminalLane T K) R (play ∘ shifts b x) (goal B (Coins.shift b t)))
    (last : ∀ i,i∈K ↔ live (play (x i)) (goal B t) 36=true)
    (hx : x∈Fintype.piFinset S) :
    x∈Fintype.piFinset (narrow (goal B t) g bs K S u) := by
  refine Fintype.mem_piFinset.mpr fun i => mem_filter.mpr
    ⟨Fintype.mem_piFinset.mp hx i,?_,(last i).symm⟩
  exact (selectedRows dates sel i).mirror dates (sameSeed _ _) (sameGoal t (fstBits b.1) h)

#print axioms narrowMem
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
