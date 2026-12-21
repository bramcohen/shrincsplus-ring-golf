import Uniform2754OrderedOfferTrace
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

theorem terminalCost (h : B ≤ 44) (sub : K ⊆ T) (F : Fin n → ℚ)
    (nn : ∀ i, 0 ≤ F i) {E : ℚ}
    (tbl : table8 K.card (T.card-K.card) ≤ E) (pos : 0 ≤ E)
    (pay : ∀ i, finish (goal B t) (S i) (terminalLane T K i) (F i)) :
    avg (fun R => renewCount B S T K (switchRanks T v R) t) ≤ (∏ i,F i)*E := by
  refine paidUsing h sub F nn ?_ tbl pos ?_
  · intro i hi
    exact (pay i).1 (by simp [terminalLane,hi,mt (@sub i) hi])
  intro i
  have eq : (orient T K i).live=true ↔ i.val∈K := by
    by_cases e : i.val∈K <;> simp [orient,e,Status.live]
  have cases' : orient T K i=.pending ∨ orient T K i=.centered := by
    rw [orient];split <;> simp
  have l : terminalLane T K i ≠ .none := by
    unfold terminalLane
    split <;> simp [i.property]
  have center : (orient T K i).live=true ↔ terminalLane T K i=.centered := by
    rw [eq,terminalLane]
    by_cases e : i.val∈K <;> simp [e,i.property]
  have a := (pay i).2 (orient T K i) cases' l center
  simpa only [selectedSeeds,eq] using a

#print axioms terminalCost
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
