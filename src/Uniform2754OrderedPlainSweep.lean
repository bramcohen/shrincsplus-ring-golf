import Uniform2754OrderedFlagDepartures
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
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies}
    {x : Fin n → Seed} {b : Bonus n}

namespace Offers
open Reentry.Partial.Ordered
variable {D E : Finset Seed} {P : ℚ} {start lag date rad time : ℕ}

inductive PlainBill (w : Contacts.Path) (D : Finset Seed) (s : ℕ) (hot : Bool)
    (charge : Lane → ℚ) : Prop where
  | regular (bill : allowance w D s hot charge 0 0)
  | past (i j δ cut : ℕ) (P : ℚ) (site : appointment w D i j δ cut P)
      (cold : hot=false) (lo : 26 ≤ i) (hi : i+1 ≤ 32) (first : i+1 ≤ s)
      (lag : s ≤ i+1+3) (early : cut < s)
      (high : ∀ l, firstFee D.card (fun L => feeAt P δ L j) i s l ≤ charge l)

variable {ρ : Fin n → Lane → ℚ} {H : Fin n → Bool} {j' : Tagged n}

theorem PlainBill.pay (dates : calendar s bs) (before : s<36)
    (ok : admittedForm bs g q f M H j') (k : Fin n)
    (one : (restricted B g bs S j' t k).Nonempty)
    (bill : PlainBill (goal B t) (S k) s (H k) (ρ k)) :
    due ρ g bs j' (goal B t) (restricted B g bs S j' t) k := by
  have sub : restricted B g bs S j' t k ⊆ S k := filter_subset _ _
  cases bill with
  | past i j δ cut P site cold lo hi first lag early high =>
    refine (site.honor sub lo hi).dueAt first lag before dates ok one cold ?_
      (Nat.cast_le.mpr (card_le_card sub)) high
    intro b hb d _
    have := (ascending dates).2 b hb
    omega
  | regular payment =>
    cases payment with
    | ordinary C entry initial high => exact ordinarySeed dates before ok one entry initial high
    | recent lag date rad P entry first high => exact entry.pay first dates before ok one high
    | liveNow base center high => exact centerSeed dates ok one base center high
    | free unused used => exact unpinned dates before ok one unused used
    | marked i j δ cut P cap site cold lo hi first lag exceptionDate mass high =>
      refine (site.honor sub lo hi).dueAt first lag before dates ok one cold ?_
        ((Nat.cast_le.mpr (card_le_card sub)).trans mass) high
      have eq : cut=0 := exceptionDate.resolve_right (by omega)
      subst cut
      exact skipped.zero dates (by omega)

theorem plainSweep {H : Fin n → Bool} {E : ℕ → ℕ → ℚ} {F : ℕ → Lanes n → ℚ}
    (dates : calendar s bs) (ρ : Fin n → Lane → ℚ) (good : ∀ i l, 0 ≤ ρ i l)
    (low : ∀ z,0 ≤ F 36 z) (atEnd : ∀ t : Teams n,t.cost E ≤ F 36 t.final)
    (localFees : recurring g q f M F bs)
    (A : Finset (Lanes n)) (start : ∀ a : Lanes n,(∀ i,a i=.centered ↔ H i=true) → a∈A)
    (i : Fin n) (D : Finset (Teams n))
    (h : B ≤ 44) (hq : n≤q) (vr : Wave.valid q f)
    (nn : ∀ j : Teams n, 0 ≤ j.cost table8)
    (cap : ∀ j : Teams n, j.cost table8 ≤ j.cost E)
    (ok : ∀ i,stable (S i)) (before : s<36)
    (fees : ∀ k,PlainBill (goal B t) (S k) s (H k) (fun l => ρ k l * (S k).card)) :
    guardedAverage t S (allEvent D s B q f bs H) ≤ ∑ a∈A,firstCost ρ a * F s a := by
  have plan := normalizedGuarded dates ρ good low atEnd localFees A start i 0 (36-s) D h
    (by decide) hq vr nn cap (fun _ => t) (fun _ => S) (fun _ => ok)
    (fun _ k => badge (H k)) (by intro t k;cases H k <;> rfl)
    (fun _ k => ((S k).card:ℚ)) (by intros;positivity)
  refine le_trans ?_ (plan ?_)
  · simp [guardedAverage,Fintype.card_piFinset,Nat.cast_prod]
  intro d hd j v form actual
  refine fromRun dates before (exampleSeed h dates actual i) ?_ ?_
  · intro x _ b hb
    omega
  intro k
  exact PlainBill.pay dates before form k (exampleSeed h dates actual k) (fees k)
theorem plainPrice (V : Finset (Fin n → Bool)) {E : ℕ → ℕ → ℚ} {F : ℕ → Lanes n → ℚ}
    (dates : calendar s bs) (ρ : Fin n → Lane → ℚ) (good : ∀ i l, 0 ≤ ρ i l)
    (low : ∀ z,0 ≤ F 36 z) (atEnd : ∀ t : Teams n,t.cost E ≤ F 36 t.final)
    (localFees : recurring g q f M F bs)
    (A : Finset (Lanes n)) (covers : ∀ a : Lanes n,a∈A ↔ liveLanes a∈V)
    (i : Fin n)
    (h : B ≤ 44) (hq : n≤q) (vr : Wave.valid q f)
    (nn : ∀ j : Teams n, 0 ≤ j.cost table8)
    (cap : ∀ j : Teams n, j.cost table8 ≤ j.cost E)
    (before : s<36) (ok : ∀ i,stable (S i))
    (flags : ∀ x∈Fintype.piFinset S,flagAt (goal B t) s x∈V)
    (fees : ∀ H∈V,∀ k,PlainBill (goal B t) (S k) s (H k) (fun l => ρ k l * (S k).card)) :
    seedAverage s (goal B t) S ≤ ∑ a∈A,firstCost ρ a * F s a := by
  refine le_trans (classifiedSeeds (q:=q) (f:=f) h dates before.le ok V flags) ?_
  rw [←sumByLanes A V (fun a ha => (covers a).mp ha)]
  apply sum_le_sum
  intro H hH
  have start (a : Lanes n) (ha : ∀ i,a i=.centered ↔ H i=true) :
      a∈A.filter (fun a => liveLanes a=H) := by
    have eq : liveLanes a=H := by
      funext k
      apply Bool.eq_iff_iff.mpr
      simpa only [liveLanes,decide_eq_true_eq] using ha k
    exact mem_filter.mpr ⟨(covers a).mpr (eq.symm ▸ hH),eq⟩
  exact plainSweep dates ρ good low atEnd localFees _ start i univ h hq vr nn cap ok before (fees H hH)
#print axioms plainSweep
#print axioms plainPrice
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
