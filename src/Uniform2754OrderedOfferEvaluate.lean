import Uniform2754ChainRepairPhysicalRollingPrice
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

def firstCost (ρ : Fin n → Lane → ℚ) (a : Lanes n) := ∏ i, ρ i (a i)

def quote (ρ : Fin n → Lane → ℚ) (g : ℕ) (bs : List ℕ) (E : ℕ → ℕ → ℚ) (j : Tagged n) :=
  firstCost ρ (taggedStart g bs j) * (chainCost g bs (taggedRoute g bs j) * j.1.cost E)

theorem evaluateOffers {H : Fin n → Bool} {E : ℕ → ℕ → ℚ} {F : ℕ → Lanes n → ℚ}
    (dates : calendar s bs) (ρ : Fin n → Lane → ℚ) (good : ∀ i l, 0 ≤ ρ i l)
    (low : ∀ z,0 ≤ F 36 z) (atEnd : ∀ t : Teams n,t.cost E ≤ F 36 t.final)
    (localFees : recurring g q f M F bs)
    (A : Finset (Lanes n)) (start : ∀ a : Lanes n,(∀ i,a i=.centered ↔ H i=true) → a∈A)
    (V : Finset (Tagged n)) (valid : ∀ j∈V,admittedForm bs g q f M H j) :
    ∑ j∈V,quote ρ g bs E j ≤ ∑ a∈A,firstCost ρ a * F s a := by
  have m (j) (hj : j∈V) := start (taggedStart g bs j) (valid j hj).2.2.2
  rw [←sum_fiberwise_of_maps_to m]
  apply sum_le_sum
  intro a _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sweep (fun j : Tagged n => j.1.final) (fun j => j.1.cost E) low (fun j => atEnd j.1)
      dates localFees a (taggedRoute g bs) (V.filter (fun j => taggedStart g bs j=a)) ?_ ?_)
    (prod_nonneg (fun i _ => good i (a i))))
  · rw [mul_sum]
    refine le_of_eq (sum_congr rfl ?_)
    intro j hj
    obtain ⟨p,e⟩ := mem_filter.mp hj
    rw [quote,e]
  · intro j hj
    obtain ⟨p,e⟩ := mem_filter.mp hj
    rw [←e]
    exact actsOn dates (valid j p)
  exact fun i mi j mj => uniqueRows (valid i (mem_filter.mp mi).1) (valid j (mem_filter.mp mj).1)

#print axioms evaluateOffers
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
