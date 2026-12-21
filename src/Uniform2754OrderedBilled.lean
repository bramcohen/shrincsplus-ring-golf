import Uniform2754OrderedObserved
import Uniform2754OrderedJointSweep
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

variable {j : Tagged n} {G d : ℕ}

theorem exampleSeed (h : B≤44) (dates : calendar s bs)
    (actual : witness B t s g q f M j.1.all j.1.live (symbols v) S c bs j.2)
    (k : Fin n) : (restricted B g bs S j t k).Nonempty := by
  obtain ⟨b,x,hx,sel,adm⟩ := actual
  exact ⟨x k,Fintype.mem_piFinset.mp (narrowMem h dates sel adm.2.1 hx) k⟩

theorem inRows {k : Fin n} {y : Seed} (m : y∈restricted B g bs S j t k) :
    y∈S k ∧ seenRows (play y) (goal B t) g k j.2.masks (j.2.tracks k) bs j.2.rows ∧
    (live (play y) (goal B t) 36=true ↔ k∈j.1.live) :=
  mem_filter.mp m

theorem billFromRun {ρ : Fin n → Lane → ℚ} (dates : calendar s bs) (before : s<36)
    (one : (restricted B g bs S j t i).Nonempty)
    (run : ∀ y∈S i, prefixRun (play y) (goal B t) s G d)
    (pay : ∀ k, due (creditOne i (min G (d+1)) ρ) g bs j (goal B t)
      (restricted B g bs S j t) k) :
    Billed B s g bs S i G (36-s) d ρ j t := by
  obtain ⟨x,hx⟩ := one
  obtain ⟨mem,rows,key⟩ := inRows hx
  refine ⟨observedMatch dates rows (run x mem),?_,pay⟩
  intro cross on
  exact ⟨key.mp (observedCross (run x mem) before cross on).1,
    fun y hy => (observedCross (run y (inRows hy).1) before cross on).2⟩
#print axioms exampleSeed
#print axioms billFromRun
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
