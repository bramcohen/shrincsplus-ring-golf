import Uniform2754OrderedPaidDepartures
import Uniform2754OrderedFlagClasses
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

variable {G d : ℕ} {y : Seed}

structure FlagDeparture (B s G d : ℕ) (V : Finset (Fin n → Bool)) (i : Fin n)
    (ρ : Fin n → Lane → ℚ) (cost : ℚ) (t : Tape) (S : Fin n → Finset Seed) : Prop where
  stableSeeds : ∀ k,stable (S k)
  flags : ∀ x∈Fintype.piFinset S,flagAt (goal B t) s x∈V
  runs : ∀ y∈S i,prefixRun (play y) (goal B t) s G d
  bases : ∀ y∈S i,(play y).site s=(goal B t).site s
  mass : (d=G ∨ d<36-s) → 2^46 ≤ ((S i).card:ℚ) * 2^min G (d+1)
  fees : ∀ H∈V,∀ k,k≠i → allowance (goal B t) (S k) s (H k) (fun l => ρ k l * (S k).card) G d
  bound : cost ≤ seedAverage s (goal B t) S

theorem flagDepartures (V : Finset (Fin n → Bool)) {E : ℕ → ℕ → ℚ} {F : ℕ → Lanes n → ℚ}
    (dates : calendar s bs) (ρ : Fin n → Lane → ℚ) (good : ∀ i l, 0 ≤ ρ i l)
    (low : ∀ z,0 ≤ F 36 z) (atEnd : ∀ t : Teams n,t.cost E ≤ F 36 t.final)
    (localFees : recurring g q f M F bs)
    (A : Finset (Lanes n)) (covers : ∀ a : Lanes n,a∈A ↔ liveLanes a∈V)
    (i : Fin n) (G : ℕ)
    (h : B ≤ 44) (hg : G ≤ 8) (hq : n≤q) (vr : Wave.valid q f)
    (nn : ∀ j : Teams n, 0 ≤ j.cost table8)
    (cap : ∀ j : Teams n, j.cost table8 ≤ j.cost E)
    (before : s<36) (center : ∀ H∈V,H i=true) (credit : 1 ≤ ρ i .centered)
    (cost : ℕ → ℚ) (cert : ∀ d ≤ G,∃ t S,FlagDeparture B s G d V i ρ (cost d) t S) :
    (∑ d ∈ range (G+1),cost d / 2^min G (d+1)) ≤ ∑ a∈A,firstCost ρ a * F s a := by
  choose τ U pass using fun d => cert (min d G) (min_le_right _ _)
  have pay (d) (hd : d ≤ G) : FlagDeparture B s G d V i ρ (cost d) (τ d) (U d) := by
    simpa only [min_eq_left hd] using pass d
  let toll (H : Fin n → Bool) (d : ℕ) :=
    guardedAverage (τ d) (U d) (allEvent univ s B q f bs H)
  refine le_trans (b:=∑ d ∈ range (G+1),(∑ H∈V,toll H d) / 2^min G (d+1)) ?_ ?_
  · apply sum_le_sum
    intro d hd
    have p := pay d (Nat.le_of_lt_succ (mem_range.mp hd))
    exact div_le_div_of_nonneg_right (p.bound.trans
      (classifiedSeeds h dates before.le p.stableSeeds V p.flags)) (by positivity)
  simp only [sum_div]
  rw [sum_comm,←sumByLanes A V (fun a ha => (covers a).mp ha)]
  apply sum_le_sum
  intro H hH
  have start (a : Lanes n) (ha : ∀ i,a i=.centered ↔ H i=true) :
      a∈A.filter (fun a => liveLanes a=H) := by
    have eq : liveLanes a=H := by
      funext k
      apply Bool.eq_iff_iff.mpr
      simpa only [liveLanes,decide_eq_true_eq] using ha k
    exact mem_filter.mpr ⟨(covers a).mpr (eq.symm ▸ hH),eq⟩
  exact stoppedCarrier dates ρ good low atEnd localFees _ start i G univ h hg hq vr
    nn cap τ U (fun d => (pass d).stableSeeds) (fun _ k => badge (H k))
    (by intro t k;cases H k <;> rfl) before (center H hH)
    (fun d hd => (pay d hd).runs) (fun d hd => (pay d hd).bases) (fun d hd => (pay d hd).mass)
    credit (fun d hd => (pay d hd).fees H hH)
#print axioms flagDepartures
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
