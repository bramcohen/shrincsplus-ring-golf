import Alias29ContactsPairWideCode
import Alias29ContactsPairForward
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 11500
abbrev Pricing := ℕ → Bool → Bill

def active (blast b : ℕ) (wide : Bool) (w : Window) : Prop :=
  recent b w ∧ promote w=w ∧ (wide=true ∨ b=0 ∨ w.k<blast)

def route (blast burst : ℕ) (wide : Bool) (d k : ℕ) :=
  wide || decide (blast≤k) || decide (burst≤d)

def nextBill (blast burst : ℕ) (wide : Bool) (D : Bool → Bill) (d : ℕ) : Bill :=
  fun i j w => D (route blast burst wide d w.k) i j (promote w)

def dynamic (u b q s blast burst cut : ℕ) (wide : Bool) (D : Bool → Bill)
    (i j : Bool) (w : Window) (e l : ℕ) :=
  scheduleAt u b q s w i j (nextBill blast burst wide D (e+l)) cut e l

def branchBase (wide : Bool) (w : Window) (u b q : ℕ) :=
  if wide then wideBase (q-w.k) else capBase w u b q
def branchCode (wide : Bool) (w : Window) (u b q : ℕ) :=
  if wide then wideCode q (q-w.k) else capCode w u b q
def branchDen (wide : Bool) (u b : ℕ) := if wide then 2048 else den u b

theorem branchCapacity {q b u : ℕ} {g : Fin q → Status} {w : Window}
    (h : Fits b g w) (hu : Width u) (hb : b<11) (wide : Bool) :
    Capacity g u b q (branchBase wide w u b q) (branchCode wide w u b q) (branchDen wide u b) := by
  cases wide
  · have c := capacity h hu hb
    simp only [Fintype.card_fin] at c
    exact c
  exact wideCapacity h hu hb

structure Roll (u q s blast burst cut : ℕ) (B : Pricing) : Prop where
  guard : ∀ wide i j w, validState w q → active blast 11 wide w →
    totalInt w q i j * (s:ℤ) ≤ (B 11 wide i j w:ℤ)*totalDen q
  step : ∀ b, b<11 → ∀ wide i j w, validState w q → active blast b wide w →
    row q (branchBase wide w u b q) (branchCode wide w u b q) (branchDen wide u b)
      (dynamic u b q s blast burst cut wide (B (b+1)) i j w) ≤ bill s (B b wide) i j w

variable {u q s blast burst cut : ℕ} {B : Pricing}
theorem Roll.bound (h : Roll u q s blast burst cut B) (hs : 0<s) (hu : Width u)
    (n : ℕ) (l : n≤11) (i j : Bool) (g : Fin q → Status) (w : Window)
    (t : Fits (11-n) g w) (wide : Bool) (a : active blast (11-n) wide w) :
    expected u defer finalFee n i j g ≤ bill s (B (11-n) wide) i j w := by
  induction n generalizing i j g w wide with
  | zero =>
    rw [expectedZero]
    have z := terminalBound t i j
    rw [Fintype.card_fin] at z
    exact z.trans (terminalQuote _ _ (validFits t) i j s _ hs (h.guard wide i j w (validFits t) a))
  | succ n ih =>
    let b := 11-(n+1)
    have hb : b<11 := by unfold b;omega
    have c := branchCapacity t hu hb wide
    rw [expectedSucc u defer finalFee n (by omega)]
    apply le_trans _ (h.step b hb wide i j w (validFits t) a)
    refine stepBound q _ _ _ _ g u b (expected u defer finalFee n) i j c ?_ ?_
    · intro p v
      let D := nextBill blast burst wide (B (b+1)) (load p false + load p true)
      have m := maxLoad t v
      have r : populationSize w.k (load p) ≤ Fintype.card (Fin q) := by
        rw [Fintype.card_fin,populationSize];omega
      apply le_trans (b:=avg (fun x => oriented g u b x (bill s D) w i j p))
      · apply avgMono
        intro x
        apply compressExact t x i j p v
        intro i' j' g' k z W H
        have r' : active blast (b+1) (route blast burst wide (load p false+load p true) W.k)
            (promote W) := by
          refine ⟨recent_next a.1,promote_twice W,?_⟩
          by_cases y : blast ≤ W.k
          · left;simp [route,y]
          exact Or.inr (Or.inr (Nat.lt_of_not_ge y))
        have hp := H.promoteFits
        change Fits (b+1) _ _ at hp
        unfold bill D nextBill
        rw [show b+1=11-n by unfold b;omega] at hp r' ⊢
        exact ih (by omega) i' j' g' _ hp _ r'
      rw [sharedEq v t r,Fintype.card_fin,dynamic,scheduleAt,if_pos m]
      have z : lanes (load p false) (load p true)=load p := by funext x;cases x <;> rfl
      rw [z]
      exact invoiceUpper _ _ _ _ _ _ _ _ _ _
    intro e l
    unfold dynamic scheduleAt
    split
    · exact div_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    exact le_rfl
#print axioms Roll.bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
