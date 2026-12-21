import Uniform2754OrderedMergeSelected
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

variable {τ : Tape}

/-- Freeze the target through date 44. Only its two guard bits are resampled. -/
def guardedMean (τ : Tape) (S : Fin n → Finset Seed) (F : Round n → Prop) :=
  wholeMean S (fun z => Contacts.Masks.ind (F (z.1,swapEnds τ (taps z.2.1),z.2.2)))

theorem guardedRefresh (ok : ∀ i,stable (S i))
    (F : DrawRanks n → Tape → (Fin n → Seed) → Prop) (T : Finset (Fin n)) :
    guardedMean τ S (fun z => F z.1 z.2.1 z.2.2) =
      avg (fun v => avg (fun A => avg (fun b : Bonus n =>
        ∑ x ∈ Fintype.piFinset S, Contacts.Masks.ind
          (F (refresh (switchRanks T v A) b) (Coins.shift b τ) (shifts b x))))) := by
  unfold guardedMean
  rw [refreshed S ok (fun v t x => F v (swapEnds τ (taps t)) x) T]
  simp only [Coins.shift,taps_swap,avgConst]
#print axioms guardedRefresh
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
