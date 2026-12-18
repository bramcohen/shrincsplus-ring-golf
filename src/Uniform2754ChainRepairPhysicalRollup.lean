import Uniform2754ChainRepairPhysicalEvaluate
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

theorem rollup {E : ℕ → ℕ → ℚ} {F : ℕ → Lanes n → ℚ}
    (h : B≤44) (dates : calendar s bs)
    (hq : n≤q) (vr : Wave.valid q f) (D : Finset (Teams n))
    (tbl : ∀ i : Teams n,table8 i.live.card (i.all.card-i.live.card) ≤ i.cost E)
    (pos : ∀ i : Teams n,0 ≤ i.cost E) (ok : ∀ i,stable (S i))
    (H : Fin n → Bool) (C : Tape → Fin n → Account)
    (initial : ∀ t i,ready (goal B t) s (S i) (C t i))
    (hot : ∀ t i,(C t i).hot=H i)
    (g : ℕ) (M : Policies)
    (low : ∀ z,0 ≤ F 36 z) (atEnd : ∀ t : Teams n,t.cost E ≤ F 36 t.final)
    (localFees : recurring g q f M F bs)
    (A : Finset (Lanes n)) (start : ∀ a : Lanes n,(∀ i,a i=.centered ↔ H i=true) → a∈A) :
    wholeMean S (fun z => Contacts.Masks.ind (allEvent D s B q f bs H z)) ≤
      avg (fun t => ∑ a∈A,starter S (C t) s a * F s a) := by
  obtain ⟨V,legal,bound⟩ := joinTeams h dates hq vr D tbl pos ok H C initial hot g M
  have early : s≤36 := by cases bs <;> simp only [calendar] at dates <;> omega
  exact bound.trans (avgMono fun t =>
    evaluate dates (fun i => validSound (initial t i _ (Subset.refl _)) early)
      low atEnd localFees A start V legal)

#print axioms rollup
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

