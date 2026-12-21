import Uniform2754OrderedMergeSelected
import Uniform2754ChainRepairPhysicalTogether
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


def archiveBill (B g : ℕ) (bs : List ℕ) (S : Fin n → Finset Seed)
    (j : Tagged n) (v : DrawRanks n) (t : Tape) :=
  (j.2.rate bs * realized B g bs S j.1.all j.1.live v t j.2) * markedRate bs j.2

theorem joinSelected (h : B≤44) (dates : calendar s bs)
    (hq : n≤q) (vr : Wave.valid q f) (D : Finset (Teams n))
    (ok : ∀ i,stable (S i))
    (H : Fin n → Bool) (C : Tape → Fin n → Account)
    (hot : ∀ t i,(C t i).hot=H i)
    (g : ℕ) (M : Policies) :
    ∃ (V : Finset (Tagged n)) (v : Tagged n → DrawRanks n) (t : Tagged n → Tape),
      (∀ j∈V,admittedForm bs g q f M H j ∧
        witness B (t j) s g q f M j.1.all j.1.live (symbols (v j)) S (C (t j)) bs j.2) ∧
      wholeMean S (fun z => Contacts.Masks.ind (allEvent D s B q f bs H z)) ≤
        ∑ j∈V,archiveBill B g bs S j (v j) (t j) := by
  choose U v t pass le using fun i : Teams n => mergeSelected (K:=i.live) (T:=i.all)
    h dates hq vr ok H C hot g M
  refine ⟨D.sigma U,fun j => v j.1 j.2,fun j => t j.1 j.2,?_,?_⟩
  · rintro ⟨i,u⟩ hu
    exact pass i u (mem_sigma.mp hu).2
  refine le_trans (allTeams D S (fun i z => qualifies s B q f bs i.all i.live H z.1 z.2.1 z.2.2)) ?_
  rw [sum_sigma]
  exact sum_le_sum fun i _ => le i
#print axioms joinSelected
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
