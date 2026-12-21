import Uniform2754OrderedOfferSplit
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
theorem combinedSweep {H : Fin n → Bool} {E : ℕ → ℕ → ℚ} {F : ℕ → Lanes n → ℚ}
    (dates : calendar s bs) (ρ : Fin n → Lane → ℚ) (good : ∀ i l, 0 ≤ ρ i l)
    (low : ∀ z,0 ≤ F 36 z) (atEnd : ∀ t : Teams n,t.cost E ≤ F 36 t.final)
    (localFees : recurring g q f M F bs)
    (A : Finset (Lanes n)) (start : ∀ a : Lanes n,(∀ i,a i=.centered ↔ H i=true) → a∈A)
    (V : Finset (Tagged n)) (valid : ∀ j∈V,admittedForm bs g q f M H j)
    (i : Fin n) (G P : ℕ) (price : ℕ → Tagged n → ℚ) (W : Tagged n → ℕ → ℚ)
    (nn : ∀ j ∈ V, ∀ e ∈ range (G-P+1), 0 ≤ W j e)
    (total : ∀ j ∈ V, (∑ e ∈ range (G-P+1), W j e) ≤ j.1.cost E)
    (bound : ∀ d ∈ range (G+1), ∀ j ∈ V,
      let live := follows j.2.tracks i s
      (¬ matchesRun live G P d → price d j = 0) ∧
      (matchesRun live G P d →
        price d j / 2^min G (d+1) ≤ firstCost ρ (taggedStart g bs j) *
          (chainCost g bs (taggedRoute g bs j) *
           (if d < min G P then ∑ e ∈ range (G-P+1), W j e else W j (d-min G P))))) :
    (∑ d ∈ range (G+1), (∑ j∈V,price d j) / 2^min G (d+1)) ≤
      ∑ a∈A,firstCost ρ a * F s a := by
  refine splitSweep dates ρ good low atEnd localFees A start V valid G price
    (fun d j => shares (follows j.2.tracks i s) G P d (W j)) ?_ ?_
  · intro d hd j hj
    obtain ⟨miss,hit⟩ := bound d hd j hj
    by_cases seen : matchesRun (follows j.2.tracks i s) G P d
    · have b := hit seen
      split at b
      next h => rwa [beforeCut _ seen h]
      next h => rwa [atCut _ seen (le_of_not_gt h) (Nat.le_of_lt_succ (mem_range.mp hd))]
    have zero : shares (follows j.2.tracks i s) G P d (W j) = 0 :=
      sum_eq_zero fun _ _ => if_neg fun q => seen q.1
    rw [zero,miss seen,mul_zero,mul_zero,zero_div]
  intro j hj
  exact (sharesBound _ _ _ _ (nn j hj)).trans (total j hj)
#print axioms combinedSweep
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
