import Uniform2754OrderedExitRow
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

def exitFee (i : Fin n) (G P d : ℕ) (j : Tagged n) :=
  if d < min G P ∨ G ≤ P then j.1.cost table8 else rowShare i (G-P) j (d-min G P)

theorem exitFeeEq (i : Fin n) (G P d : ℕ) (j : Tagged n) (hd : d ≤ G) :
    exitFee i G P d j =
      if d < min G P then ∑ e ∈ range (G-P+1), rowShare i (G-P) j e
      else rowShare i (G-P) j (d-min G P) := by
  unfold exitFee
  rw [rowShareTotal]
  by_cases h : d < min G P
  · simp [h]
  by_cases l : G ≤ P
  · have eq := rowShareTotal i 0 j
    simp only [Nat.zero_add,range_one,sum_singleton] at eq
    rw [if_pos (Or.inr l),if_neg h,Nat.sub_eq_zero_of_le l,show d-min G P=0 by omega,eq]
  simp [l,h]

theorem exitSweep {H : Fin n → Bool} {E : ℕ → ℕ → ℚ} {F : ℕ → Lanes n → ℚ}
    (dates : calendar s bs) (ρ : Fin n → Lane → ℚ) (good : ∀ i l, 0 ≤ ρ i l)
    (low : ∀ z,0 ≤ F 36 z) (atEnd : ∀ t : Teams n,t.cost E ≤ F 36 t.final)
    (localFees : recurring g q f M F bs)
    (A : Finset (Lanes n)) (start : ∀ a : Lanes n,(∀ i,a i=.centered ↔ H i=true) → a∈A)
    (V : Finset (Tagged n)) (valid : ∀ j∈V,admittedForm bs g q f M H j)
    (i : Fin n) (G P : ℕ) (price : ℕ → Tagged n → ℚ)
    (nn : ∀ j ∈ V, 0 ≤ j.1.cost table8)
    (cap : ∀ j ∈ V, j.1.cost table8 ≤ j.1.cost E)
    (bound : ∀ d ∈ range (G+1), ∀ j ∈ V,
      let live := follows j.2.tracks i s
      (¬ matchesRun live G P d → price d j = 0) ∧
      (matchesRun live G P d →
        price d j / 2^min G (d+1) ≤ firstCost ρ (taggedStart g bs j) *
          (chainCost g bs (taggedRoute g bs j) *
           exitFee i G P d j))) :
    (∑ d ∈ range (G+1), (∑ j∈V,price d j) / 2^min G (d+1)) ≤
      ∑ a∈A,firstCost ρ a * F s a := by
  refine combinedSweep dates ρ good low atEnd localFees A start V valid i G P price
    (rowShare i (G-P)) (fun j hj _ _ => rowShareNN (nn j hj) i) ?_ ?_
  · intro j hj
    rw [rowShareTotal]
    exact cap j hj
  intro d hd j hj
  rw [←exitFeeEq i G P d j (Nat.le_of_lt_succ (mem_range.mp hd))]
  exact bound d hd j hj
#print axioms exitSweep
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
