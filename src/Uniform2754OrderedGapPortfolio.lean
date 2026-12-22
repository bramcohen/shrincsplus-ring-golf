import Uniform2754OrderedGapPriceSheet
import Uniform2754OrderedGapRootSheet
import Uniform2754OrderedGapAdjusted
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

namespace Forest.Physical
open Paired.Forest Single Single.Forward

variable {n m : ℕ} {k : Fin 3} {A : Weights m}


open Direct RepairTotal

structure Portfolio (n : ℕ) (k : Fin 3) (P : Policy) (J : ℕ → Ledger)
    (A : ℕ → Weights m) : Prop where
  start : CoveredBy n (root n (Event.width k)) ((J 0).bill n)
  next : ∀ a < 6, (J a).Next (J (a+1)) n (Event.width k) a P
  last : (J 6).Ready n (Event.width k) 6 P
  initial : RootOffers (A 0) n k
  price : commonPrice k n * (Load.unitCap k * firstPrice (A 0) n k) ≤ Adjusted.price57 k n 0
  later : ∀ (b : Fin 11) (c : ℕ), c < 4 → 0 < 4*b.val+c → ∀ h : 4*b.val+c < 26,
    Offers (A (4*b.val+c)) n k h (b.val+1) ∧
    commonPrice k n * (Load.unitCap k *
      (J b.val).terminal n (Event.width k) b.val c
        (pooled57Price (A (4*b.val+c)) n k (4*b.val+c))) ≤ Adjusted.price57 k n (4*b.val+c)

theorem Portfolio.paid {P : Policy} {J : ℕ → Ledger} {B : ℕ → Weights m}
    (h : Portfolio n k P J B) (hi : n ≤ 73) (j : ℕ) (hj : j < 26) :
    individual57 k n j (Adjusted.price57 k n j) ∨ word57 k n j (Adjusted.price57 k n j) := by
  by_cases z : j = 0
  · subst j
    exact .inl (h.initial.priced h.price)
  let b : Fin 11 := ⟨j/4, by omega⟩
  have e : j = 4*b.val+j%4 := by dsimp [b]; omega
  have hb : b.val ≤ 6 := by omega
  have ready : (J b.val).Ready n (Event.width k) b.val P := by
    rcases hb.eq_or_lt with a|a
    · rw [a]; exact h.last
    exact (h.next _ a).ready
  obtain ⟨offer,price⟩ := h.later b (j%4) (by omega) (by omega) (by omega)
  exact .inr (e.symm ▸ (ledger_price J h.start h.next hi b (j%4)
    (by omega) (by omega) ready offer price))

theorem portfolio_paid (all : ∀ k n, 29 ≤ n → n ≤ 73 → Active k n →
    ∃ (m : ℕ) (P : Policy) (J : ℕ → Ledger) (B : ℕ → Weights m), Portfolio n k P J B) :
    BeforePaid Adjusted.invoice := by
  apply Adjusted.paid
  intro k n lo hi a
  obtain ⟨_,_,_,_,h⟩ := all k n lo hi a
  exact h.paid hi

#print axioms portfolio_paid
end Forest.Physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
