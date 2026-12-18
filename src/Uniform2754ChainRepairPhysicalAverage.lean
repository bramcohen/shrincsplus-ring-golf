import Uniform2754ChainRepairPhysicalRankMean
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

theorem scored (dates : calendar s bs)
    (U : DrawRanks n → Finset (Archive n)) (V : Finset (Archive n)) (W : Archive n → ℚ)
    (sub : ∀ v,U v ⊆ V) (nn : ∀ u∈V,0≤W u)
    (quiet : ∀ u∈V,∀ d,d∉bs → u.masks d=[])
    (fit : ∀ v,∀ u∈U v,u.masks=fullMask v bs u.tracks) :
    avg (fun v => ∑ u∈U v,W u) ≤ ∑ u∈V,W u * markedRate bs u := by
  let L := fun (u : Archive n) (v : DrawRanks n) =>
    Contacts.Masks.ind (u.masks=fullMask v bs u.tracks)
  calc
    _ ≤ avg (fun v => ∑ u∈V,W u * L u v) := by
      apply avgMono
      intro v
      refine le_trans (b:=∑ u∈U v,W u * L u v) (le_of_eq ?_) ?_
      · refine sum_congr rfl fun u hu => ?_
        simp only [L,Contacts.Masks.ind,if_pos (fit v u hu),mul_one]
      exact sum_le_sum_of_subset_of_nonneg (sub v) fun u hu _ =>
        mul_nonneg (nn u hu) (by unfold L Contacts.Masks.ind;split <;> norm_num)
    _ = _ := by
      rw [shareAvg V W L]
      exact sum_congr rfl fun u hu => congrArg (W u * ·) (meanObserved dates (quiet u hu))

theorem ratePositive {E : ℕ → ℕ → ℚ} (pos : 0≤E K.card (T.card-K.card)) (h : ∀ i,sound (c i)) :
    0 ≤ u.price S c s g bs T K E := by
  unfold Archive.price ledger
  dsimp only
  split
  · exact mul_nonneg (mul_nonneg (prod_nonneg (fun i _ => solvent (h i) _ _ _))
      (prod_nonneg fun _ _ => traceNN)) pos
  exact le_rfl

#print axioms scored
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

