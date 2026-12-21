import Uniform2754OrderedNormalizedGuarded
import Uniform2754OrderedGuardedWeight
import Uniform2754OrderedCarrierFees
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
theorem normalizedCarrier {H : Fin n → Bool} {E : ℕ → ℕ → ℚ} {F : ℕ → Lanes n → ℚ}
    (dates : calendar s bs) (ρ : Fin n → Lane → ℚ) (good : ∀ i l, 0 ≤ ρ i l)
    (low : ∀ z,0 ≤ F 36 z) (atEnd : ∀ t : Teams n,t.cost E ≤ F 36 t.final)
    (localFees : recurring g q f M F bs)
    (A : Finset (Lanes n)) (start : ∀ a : Lanes n,(∀ i,a i=.centered ↔ H i=true) → a∈A)
    (i : Fin n) (G : ℕ) (D : Finset (Teams n))
    (h : B ≤ 44) (hg : G ≤ 8) (hq : n≤q) (vr : Wave.valid q f)
    (nn : ∀ j : Teams n, 0 ≤ j.cost table8)
    (cap : ∀ j : Teams n, j.cost table8 ≤ j.cost E)
    (τ : ℕ → Tape) (U : ℕ → Fin n → Finset Seed) (ok : ∀ d i,stable (U d i))
    (C : Tape → Fin n → Account) (hot : ∀ t i,(C t i).hot=H i)
    (before : s<36) (center : H i=true)
    (pool : ∀ d ≤ G,U d i=carrierPool (goal B (τ d)) s G d)
    (credit : 1 ≤ ρ i .centered)
    (fees : ∀ d ≤ G, ∀ k, k≠i → allowance (goal B (τ d)) (U d k) s (H k) (fun l => ρ k l * (U d k).card) G d) :
    (∑ d ∈ range (G+1), guardedAverage (τ d) (U d) (allEvent D s B q f bs H) / 2^min G (d+1)) ≤
      ∑ a∈A,firstCost ρ a * F s a := by
  refine le_trans ?_ (normalizedGuarded dates ρ good low atEnd localFees A start i G (36-s) D h hg hq vr
    nn cap τ U ok C hot (fun d => capacity (U d) i) (fun d => capacityNN _ _) ?_)
  · apply sum_le_sum
    intro d hd
    exact (guardedWeight i (by omega) (pool d (Nat.le_of_lt_succ (mem_range.mp hd))) _).le
  intro d hd j v form actual
  have run (x) (hx : x∈U d i) : prefixRun (play x) (goal B (τ d)) s G d :=
    carrierRun (by rwa [←pool d hd])
  have base (x) (hx : x∈U d i) : (play x).site s = (goal B (τ d)).site s :=
    carrierStart (G:=G) (d:=d) (by rwa [←pool d hd])
  refine fromRun dates before (exampleSeed h dates actual i) run ?_
  intro k
  by_cases eq : k=i
  · subst k
    apply centerSeed dates form (exampleSeed h dates actual i) base center
    simpa only [scaled,capacity,if_true,one_mul] using
      mul_le_mul_of_nonneg_right credit (show (0:ℚ) ≤ 2^46 by positivity)
  apply allowance.pay (k':=i) h dates before form actual run base k
  unfold scaled
  simpa only [capacity,if_neg eq] using fees d hd k eq
#print axioms normalizedCarrier
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
