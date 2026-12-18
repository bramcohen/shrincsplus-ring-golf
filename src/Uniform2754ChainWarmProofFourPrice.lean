import Uniform2754ChainWarmProofFourCore
import Uniform2754ChainWarmProofFourVerify0
import Uniform2754ChainWarmProofFourRootRates
import Uniform2754ChainWarmProofFourEndpoints
import Uniform2754ChainWarmProofFourOdds
import Uniform2754ChainWarmProofFourOddsB
import Uniform2754ChainWarmProofFourEvens
import Uniform2754ChainWarmProofFourG4At2
import Uniform2754ChainWarmProofFourRearChecks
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
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

namespace FourPool

def owner (x : Fin 16) : Fin 4 :=
  if x.val.testBit 0 then 0 else if x.val.testBit 1 then 1 else if x.val.testBit 2 then 2 else 3

theorem ordering : ∀ (x : Fin 16) (d : Fin 4), masked x ∈ Bands.first d → x ≠ 0 ∧ owner x = d := by
  decide +kernel

theorem fronts : ∀ x : Fin 16, x ≠ 0 → Front (owner x) (masked x) := by
  intro x
  fin_cases x
  · exact fun e => (e rfl).elim
  · exact fun _ => front1
  · exact fun _ => front2
  · exact fun _ => front3
  · exact fun _ => front4
  · exact fun _ => front5
  · exact fun _ => front6
  · exact fun _ => front7
  · exact fun _ => front8
  · exact fun _ => front9
  · exact fun _ => front10
  · exact fun _ => front11
  · exact fun _ => front12
  · exact fun _ => front13
  · exact fun _ => front14
  · exact fun _ => front15

theorem frontMenu (d : Fin 4) (m : Mask) (h : m ∈ Bands.first d) : Front d m := by
  rw [←maskSlot_ok m] at h ⊢
  obtain ⟨e, rfl⟩ := ordering (maskSlot m) d h
  exact fronts _ e

#print axioms frontMenu





theorem rears : ∀ x : Fin 16, Rear 0 (masked x) := by
  intro x
  fin_cases x
  · exact rear0At0
  · exact rear1At0
  · exact rear2At0
  · exact rear3At0
  · exact rear4At0
  · exact rear5At0
  · exact rear6At0
  · exact rear7At0
  · exact rear8At0
  · exact rear9At0
  · exact rear10At0
  · exact rear11At0
  · exact rear12At0
  · exact rear13At0
  · exact rear14At0
  · exact rear15At0

theorem backMenu (w : Mask) (n : ℕ) (hn : n ≤ 2) : Rear (lateClass w n) w := by
  by_cases e : lateClass w n = 0
  · rw [e,←maskSlot_ok w]
    exact rears _
  by_cases h : isolated w
  · rw [lateClass,if_pos h] at e ⊢
    obtain ⟨i,hi,rfl⟩ := h
    rw [show min 11 n = n by omega]
    have z : i=2 ∨ i=3 := by omega
    rcases z with rfl|rfl
    · rw [←show masked 4 = ({2} : Mask) by decide +kernel]
      rcases (show n=1 ∨ n=2 by omega) with rfl|rfl
      · exact rear4At1
      exact rear4At2
    rw [←show masked 8 = ({3} : Mask) by decide +kernel]
    rcases (show n=1 ∨ n=2 by omega) with rfl|rfl
    · exact rear8At1
    exact rear8At2
  · simp [lateClass,h] at e

#print axioms backMenu




theorem rate0 : ∀ l : Fin 5,∀ n j : Fin 5,l.val+n.val ≤ 4 → j.val ≤ l.val+n.val →
    majorant (A3 (Event.width 0)) 0 l.val n.val j.val = tab 0 l.val n.val j.val := by
  intro l
  fin_cases l
  · exact rate0L0
  · exact rate0L1
  · exact rate0L2
  · exact rate0L3
  · exact rate0L4

theorem rate1 : ∀ l : Fin 5,∀ n j : Fin 5,l.val+n.val ≤ 4 → j.val ≤ l.val+n.val →
    majorant (A3 (Event.width 0)) 5 l.val n.val j.val = tab 1 l.val n.val j.val := by
  intro l
  fin_cases l
  · exact rate1L0
  · exact rate1L1
  · exact rate1L2
  · exact rate1L3
  · exact rate1L4

theorem rate2 : ∀ l : Fin 5,∀ n j : Fin 5,l.val+n.val ≤ 4 → j.val ≤ l.val+n.val →
    majorant (A3 (Event.width 1)) 5 l.val n.val j.val = tab 2 l.val n.val j.val := by
  intro l
  fin_cases l
  · exact rate2L0
  · exact rate2L1
  · exact rate2L2
  · exact rate2L3
  · exact rate2L4

theorem rate3 : ∀ l : Fin 5,∀ n j : Fin 5,l.val+n.val ≤ 4 → j.val ≤ l.val+n.val →
    majorant (A3 (Event.width 2)) 5 l.val n.val j.val = tab 3 l.val n.val j.val := by
  intro l
  fin_cases l
  · exact rate3L0
  · exact rate3L1
  · exact rate3L2
  · exact rate3L3
  · exact rate3L4

theorem rate4 : ∀ l : Fin 5,∀ n j : Fin 5,l.val+n.val ≤ 4 → j.val ≤ l.val+n.val →
    majorant (A3 (Event.width 0)) 6 l.val n.val j.val = tab 4 l.val n.val j.val := by
  intro l
  fin_cases l
  · exact rate4L0
  · exact rate4L1
  · exact rate4L2
  · exact rate4L3
  · exact rate4L4


def laneId (i : Fin 3) (p : Fin 7) := if p.val < 5 then 0 else if p.val = 5 then i.val+1 else 4

theorem majorSame (i : Fin 3) (p l n j : ℕ)
    (hs : shelf (Event.width i) (index p) = shelf (Event.width 0) (index p)) :
    majorant (A3 (Event.width i)) p l n j = majorant (A3 (Event.width 0)) p l n j := by
  simp only [majorant,A3,lanes,hs]

theorem variants (i : Fin 3) (p : Fin 7) (l n j : Fin 5) (hn : l.val+n.val ≤ 4)
    (hj : j.val ≤ l.val+n.val) :
    majorant (A3 (Event.width i)) p.val l.val n.val j.val = tab (laneId i p) l.val n.val j.val := by
  fin_cases i <;> fin_cases p
  · exact rate0 l n j hn hj
  · exact rate0 l n j hn hj
  · exact rate0 l n j hn hj
  · exact rate0 l n j hn hj
  · exact rate0 l n j hn hj
  · exact rate1 l n j hn hj
  · exact rate4 l n j hn hj
  · exact (majorSame 1 0 l.val n.val j.val (by rfl)).trans (rate0 l n j hn hj)
  · exact (majorSame 1 1 l.val n.val j.val (by rfl)).trans (rate0 l n j hn hj)
  · exact (majorSame 1 2 l.val n.val j.val (by rfl)).trans (rate0 l n j hn hj)
  · exact (majorSame 1 3 l.val n.val j.val (by rfl)).trans (rate0 l n j hn hj)
  · exact (majorSame 1 4 l.val n.val j.val (by rfl)).trans (rate0 l n j hn hj)
  · exact rate2 l n j hn hj
  · exact (majorSame 1 6 l.val n.val j.val (by rfl)).trans (rate4 l n j hn hj)
  · exact (majorSame 2 0 l.val n.val j.val (by rfl)).trans (rate0 l n j hn hj)
  · exact (majorSame 2 1 l.val n.val j.val (by rfl)).trans (rate0 l n j hn hj)
  · exact (majorSame 2 2 l.val n.val j.val (by rfl)).trans (rate0 l n j hn hj)
  · exact (majorSame 2 3 l.val n.val j.val (by rfl)).trans (rate0 l n j hn hj)
  · exact (majorSame 2 4 l.val n.val j.val (by rfl)).trans (rate0 l n j hn hj)
  · exact rate3 l n j hn hj
  · exact (majorSame 2 6 l.val n.val j.val (by rfl)).trans (rate4 l n j hn hj)

theorem replaySweep : ∀ i : Fin 3, ∀ p : Fin 7, ∀ l : Fin 5,
    max 0 (fallback 4 26 l.val (tab (laneId i p) l.val) (cutoffQ4 i p.val)) ≤
    cutoffQ4 i (p.val+1) l.val := by decide +kernel

theorem allRolls : ∀ i,localSweep i := by
  intro i p l
  refine le_trans ?_ (replaySweep i p l)
  apply max_le_max le_rfl
  apply bandMono (min_le_left ..)
  intro n hn
  have h := l.isLt
  simp only [if_pos (show n < 26 by omega)]
  apply sum_le_sum
  intro j hj
  rw [mem_range] at hj
  have e := variants i p l ⟨n,by omega⟩ ⟨j,by omega⟩ (by simp;omega) (by simp;omega)
  exact le_of_eq (congrArg (· * cutoffQ4 i p.val j) e)

#print axioms allRolls

theorem checkedQ4 :
    localCharge (2^500) 3 poolPolicy ≤ 37353309/10^9 :=
  (pooledInvoice ⟨frontMenu,backMenu⟩ panelChecks initialCheck allRolls).trans billQ4

theorem loadFour : Tight.Witness (2^500) 3 (37353309/10^9) :=
  ⟨poolPolicy,checkedQ4⟩

#print axioms checkedQ4
#print axioms loadFour

