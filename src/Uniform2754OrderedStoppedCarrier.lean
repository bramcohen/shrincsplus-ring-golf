import Uniform2754OrderedLateDue
import Uniform2754OrderedNormalizedCarrier
import Uniform2754OrderedExitActual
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

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Stopping
variable {G d : ℕ}





variable {a : Contacts.Path} {i : Fin n} {j : Tagged n} {D : Finset Seed}

def stoppedMass (G d : ℕ) (S : Fin n → Finset Seed) (i k : Fin n) : ℚ :=
  if k=i then (S k).card * 2^min G (d+1) else (S k).card

theorem stoppedMassNN (G d : ℕ) (S : Fin n → Finset Seed) (i k : Fin n) : 0 ≤ stoppedMass G d S i k := by
  unfold stoppedMass
  split <;> positivity

theorem stoppedMassCount (i : Fin n) (G d : ℕ) :
    (∏ k,stoppedMass G d S i k) = ((Fintype.piFinset S).card : ℚ) * 2^min G (d+1) := by
  have single : (∏ k : Fin n, if k=i then (2:ℚ)^min G (d+1) else 1) = 2^min G (d+1) := by
    simp
  rw [Fintype.card_piFinset,Nat.cast_prod,←single,←prod_mul_distrib]
  apply prod_congr rfl
  intro k _
  by_cases e : k=i <;> simp [stoppedMass,e]


theorem stoppedCarrier {H : Fin n → Bool} {E : ℕ → ℕ → ℚ} {F : ℕ → Lanes n → ℚ}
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
    (runs : ∀ d ≤ G,∀ y∈U d i,prefixRun (play y) (goal B (τ d)) s G d)
    (bases : ∀ d ≤ G,∀ y∈U d i,(play y).site s=(goal B (τ d)).site s)
    (mass : ∀ d ≤ G, (d=G ∨ d<36-s) → 2^46 ≤ ((U d i).card:ℚ) * 2^min G (d+1))
    (credit : 1 ≤ ρ i .centered)
    (fees : ∀ d ≤ G, ∀ k, k≠i → allowance (goal B (τ d)) (U d k) s (H k) (fun l => ρ k l * (U d k).card) G d) :
    (∑ d ∈ range (G+1), guardedAverage (τ d) (U d) (allEvent D s B q f bs H) / 2^min G (d+1)) ≤
      ∑ a∈A,firstCost ρ a * F s a := by
  refine le_trans ?_ (normalizedGuarded dates ρ good low atEnd localFees A start i G (36-s) D h hg hq vr
    nn cap τ U ok C hot (fun d => stoppedMass G d (U d) i) (fun d => stoppedMassNN G d _ _) ?_)
  · apply sum_le_sum
    intro d hd
    rw [guardedAverage,stoppedMassCount]
    exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv_rev];ring)
  intro d hd j v form actual
  have run := runs d hd
  have base := bases d hd
  refine fromRun dates before (exampleSeed h dates actual i) run ?_
  intro k
  by_cases eq : k=i
  · subst k
    have high : ((U d i).card:ℚ) * 2^min G (d+1) ≤
        scaled (stoppedMass G d (U d) i) ρ i .centered := by
      simpa only [scaled,stoppedMass,if_true,one_mul] using
        mul_le_mul_of_nonneg_right credit
          (show (0:ℚ) ≤ ((U d i).card:ℚ) * 2^min G (d+1) by positivity)
    by_cases standard : d=G ∨ d<36-s
    · exact centerSeed dates form (exampleSeed h dates actual i) base center
        ((mass d hd standard).trans high)
    exact lateDue dates hg (by omega) before (by omega) (exampleSeed h dates actual i) run base high
  apply allowance.pay (k':=i) h dates before form actual run base k
  unfold scaled
  simpa only [stoppedMass,if_neg eq] using fees d hd k eq
#print axioms stoppedCarrier
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
