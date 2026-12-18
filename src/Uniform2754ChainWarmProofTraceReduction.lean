import Uniform2754ChainWarmProofTraceMachine
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward
namespace Machine

def den (u q scale t : ℕ) := if t=0 then u^q else scale

def run (P : Shelf) (unit u q k scale : ℕ) (K : PolicyRow) : ℕ → State
  | 0 => initial u q scale (gate q K)
  | t+1 => advance P unit u q k (6-t) (den u q scale t) scale
      (gate q K) (run P unit u q k scale K t)

theorem runValid (P : Shelf) (unit u q k scale : ℕ) (K : PolicyRow) (t : ℕ) :
    (run P unit u q k scale K t).valid q := by
  cases t with
  | zero =>
    rw [run]
    intro s hs
    exact initialSound (K:=gate q K) hs
  | succ t =>
    rw [run]
    unfold advance
    exact validSend P unit u q k (6-t) scale K _ _ _

def tableAt (P : Shelf) (unit u q k scale : ℕ) (K : PolicyRow) (p : ℕ) :=
  (run P unit u q k scale K (7-p)).read q (den u q scale (7-p)) scale

theorem propagate {unit u q scale : ℕ} (P : Shelf) (k : ℕ) (K : PolicyRow)
    (hu : Width u) (hq : q ≤ 28) (hi : 0 < scale) (hp : 0 < unit)
    (p : ℕ) (h : p < 7) :
    Below q (push u k q (lanes P unit u) (gate q K) p (tableAt P unit u q k scale K (p+1)))
      (tableAt P unit u q k scale K p) := by
  let t := 7-(p+1)
  have a : 7-p=t+1 := by unfold t;omega
  have b : 6-t=p := by unfold t;omega
  have hd : 0 < den u q scale t := by
    have pos : 0 < u := by rcases hu with rfl | rfl | rfl <;> decide
    unfold den
    split <;> positivity
  unfold tableAt
  rw [a,run,b,show den u q scale (t+1)=scale by simp [den]]
  exact step P k p K _ hu hq hd hi hp (runValid P unit u q k scale K t)

def guarded (i : Fin 28) (K : Local) : Local :=
  fun a d => gate (i.val+1) (K a d)

def endPrice (unit scale : ℕ) (i : Fin 28) (K : Local) (a : Fin 3) (d : Fin 4) :=
  let u := Event.width a
  let q := i.val+1
  tableAt shelf unit u q 26 scale (K a d) 0
    (eval u 26 q d (lanes shelf unit u) (finalLane HistU16B8N1.catalogue unit)
      sharedRaw.expand (gate q (K a d)) 0)

def receipts {unit scale : ℕ} (i : Fin 28) (K : Local) (hp : 0 < unit) (hi : 0 < scale) :
    Receipts unit i (guarded i K) (endPrice unit scale i K) where
  rows := fun a d => tableAt shelf unit (Event.width a) (i.val+1) 26 scale (K a d)
  start := by
    intro a d
    have hw : 0 < Event.width a := by fin_cases a <;> decide
    exact startMixed (gate (i.val+1) (K a d)) hw hi
  steps := by
    intro a d p h
    have hw : Width (Event.width a) := by fin_cases a <;> unfold Width <;> decide
    exact propagate shelf 26 (K a d) hw (by omega) hi hp p h
  finish := fun _ _ => le_rfl

theorem reduced {unit scale : ℕ} (i : Fin 28) (K : Local) (hp : 0 < unit) (hi : 0 < scale)
    (h : 3 ≤ i.val+1) :
    localCharge unit i (guarded i K) ≤ totalPrice i (endPrice unit scale i K) :=
  (receipts i K hp hi).bound hp h

#print axioms reduced
