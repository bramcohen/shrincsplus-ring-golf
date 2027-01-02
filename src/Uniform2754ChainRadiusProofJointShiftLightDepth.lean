import Uniform2754ChainRimStack
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
section
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open Wide.History2754.Draws
namespace WideFinal

def emptyBelow (m : ℕ) (X : Tickets) := ∀ n, n < m → ∀ s j, X n s j=0
def raises (M : NOp) := ∀ {m X}, emptyBelow m X → emptyBelow (m+1) (M X)

theorem pushRaises (v : ℕ → MenuDP.Ticket) : raises (push v) := by
  intro m X h n hn s j
  cases n with
  | zero => rfl
  | succ n => simp [push,h n (by omega)]

theorem zeroRaises : raises (fun _ => 0) := by
  intro m X _ n _ s j
  rfl

theorem raiseMany {m : ℕ} {X : Tickets} {M : NOp} (h : raises M)
    (x : emptyBelow m X) (n : ℕ) : emptyBelow (m+n) (many M X n) := by
  induction n with
  | zero => exact x
  | succ _ ih => exact h ih

def reaches (R : Recipe) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,l => decide (l=0)
  | n+1,h,k,l =>
    if l=0 then true else
    if k=0 then false else
    match R.quote h k with
    | .stop => false
    | .draw => if l=1 then true else
        decide (∀ v∈R.bands h, reaches R n h (k-v) (l-1)=true)
    | .split c => decide (k≤c*h) &&
        (List.range (min (c+1) l)).all (fun m => decide (m*h < k) && reaches R n (R.down h) (k-m*h) (l-m))

theorem reachesZero (R : Recipe) (n h k : ℕ) : reaches R n h k 0=true := by
  cases n <;> simp [reaches]

theorem cookFloor (R : Recipe) (V : ℕ → NOp) (hv : ∀ i,raises (V i))
    {m : ℕ} {X : Tickets} (x : emptyBelow m X) (n h k l : ℕ)
    (ok : reaches R n h k l=true) : emptyBelow (m+l) (cook R V X n h k) := by
  induction n generalizing h k l with
  | zero =>
    simp only [reaches,decide_eq_true_eq] at ok
    subst l
    exact x
  | succ n ih =>
    rw [cook]
    rw [reaches] at ok
    split
    · next hk =>
      simp [hk] at ok
      subst l
      exact x
    · next hk =>
      rw [if_neg hk] at ok
      split
      · next eq =>
        simp [eq] at ok
        subst l
        exact x
      · next eq =>
        rw [eq] at ok
        intro d hd s j
        rw [Finset.sum_apply,Finset.sum_apply,Finset.sum_apply]
        refine sum_eq_zero fun v hv' => ?_
        have h' : reaches R n h (k-v) (l-1)=true := by
          by_cases t : l≤1
          · rw [show l-1=0 by omega,reachesZero]
          simp [show l≠0 by omega,show l≠1 by omega] at ok
          exact ok v hv'
        simp only [chargeN, hv v (ih _ _ _ h') d (by omega),mul_zero]
      · next c eq =>
        rw [eq] at ok
        split
        · next cap =>
          intro d hd s j
          rw [Finset.sum_apply,Finset.sum_apply,Finset.sum_apply]
          refine sum_eq_zero fun i hi => ?_
          have aux : emptyBelow (m+(l-i)) (if k ≤ i*h then X else cook R V X n (R.down h) (k-i*h)) := by
            by_cases hi' : i < l
            · simp [show l≠0 by omega,cap] at ok
              have u := ok i (by simpa using hi) hi'
              rw [if_neg (not_le.mpr u.1)]
              exact ih _ _ _ u.2
            rw [show l-i=0 by omega]
            split
            · exact x
            · exact ih _ _ 0 (reachesZero ..)
          simp only [chargeN,raiseMany (hv h) aux i d (by omega),mul_zero]
        · next cap =>
          simp [cap] at ok
          subst l
          exact x

#print axioms cookFloor
end WideFinal
end

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open Wide.History2754.Draws
namespace WideFinal


open PhysicalSum.ChainRim

theorem earlyRaises (q : ℕ) (big : Bool) (C : Finset Wide.Ticket) : raises (earlyI q big C) := by
  unfold earlyI
  split
  · exact pushRaises _
  · exact zeroRaises

theorem lateRaises (q : ℕ) (big : Bool) (C : Finset Wide.Ticket) : raises (lateI q big C) := by
  unfold lateI
  split
  · exact pushRaises _
  · exact zeroRaises

def slotReaches (J due : Fin 4 → ℕ) (rule : Rules) (n : ℕ)
    (M : Finset Wide.Ticket → Op) (i : Fin 4) :=
  let C := catalogue i (J i)
  reaches (basket (J i) C (rule i) M) n (Draws.ceiling (J i) C) (due i) 1

theorem layerDepth (J due : Fin 4 → ℕ) (rule : Rules) (n : ℕ)
    (M : Finset Wide.Ticket → Op) (V : Finset Wide.Ticket → NOp) (l : List (Fin 4))
    (e : ∀ a,raises (V a)) (ok : ∀ i,slotReaches J due rule n M i=true) :
    emptyBelow l.length (iLayer J due rule n M V oneTicket l) := by
  induction l with
  | nil => intro k hk; simp at hk
  | cons i l ih =>
    let C := catalogue i (J i)
    exact cookFloor (basket (J i) C (rule i) M)
      (fun h => V (supportedAt (J i) C h))
      (fun _ => e _) ih n (Draws.ceiling (J i) C) (due i) 1 (ok i)

def rearCheck (q : ℕ) (big : Bool) (i : Fin 4) :=
  slotReaches ceilingDepth (fun i => floorDue q (Ordinary2754.cap q) i q)
    (program q 0).late (program q 0).fuel8 (later q big) i

theorem rearComplete (q h : ℕ) (big : Bool) (ok : ∀ i,rearCheck q big i=true) :
    emptyBelow 4 (finalRows q h univ big) := by
  have cert := layerDepth ceilingDepth (fun i => floorDue q (Ordinary2754.cap q) i q)
    (program q 0).late (program q 0).fuel8 (later q big) _ [0,1,2,3] (lateRaises q big) ok
  unfold finalRows
  dsimp only
  have f : Wide.History2754.firstLoss (fun i => i ∈ (univ : Mask)) [0,1,2,3] = some 0 := by
    simp [Wide.History2754.firstLoss]
  simp only [f,show ¬ (2 ≤ (0:Fin 4).val ∧ (∀ j, j ∈ (univ : Mask) → j=0)) from by simp,if_false]
  simpa [MenuDP.menuSlots] using cert

#print axioms rearComplete
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
