import Uniform2754WarmNumerals
import Uniform2754ChainWarmProofSevenCell
import Uniform2754ChainWarmProofTraceEndWild
import Uniform2754ChainWarmProofTraceReady
import Uniform2754ChainWarmProofTraceCube16B8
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

namespace SevenPool.Packed

open Forward.RoundedRates
abbrev D3 := Send.endPrice WarmCore.Cube16B8.data
abbrev A3 (_u : ℕ) := Send.midPrice Bulk.Capped.grid.m
def tail (c v f : ℕ) :=
  ∑ w : Mask, banded (7-c) (min (7-c) 2) fun n =>
    if 5 < c+n then 0 else ∑ j ∈ range (v+n+1),peak n (fun t => D3 w v n t j) *
      max 0 (bound c v n j f w.card)

theorem tailBound (ck : MenuChecks) {c v : ℕ} (hc : c ≤ 7) (hv : v ≤ c)
    (d : Fin 4) (m : Mask) (hm : m ∈ Bands.first d) :
    Tight.tailCost sharedRaw.expand 7 26 d D3 c v m ≤ tail c v m.card := by
  apply sum_le_sum
  intro w _
  apply bandMono (min_le_left ..)
  intro n hn
  have e (j) := roughBounded (j:=j) (show c+n ≤ 7 by omega) hv (ck.1 d m hm) (fun h => ck.2 w _ h)
  rw [if_pos (show n < 26 by omega)]
  split
  · rename_i t
    apply le_of_eq
    apply sum_eq_zero
    intro j _
    have z := e j
    rw [bound,if_pos t] at z
    rw [max_eq_left z,mul_zero]
  apply sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (e j)) (peakNN ..)

#print axioms tailBound


def scalar (i : ℕ) (f : ℕ → ℚ) :=
  match i with
  | 0 => f 0
  | n+1 => f (n+1)

theorem scalar_eq (i : ℕ) (f : ℕ → ℚ) : scalar i f = f i := by cases i <;> rfl

def compact (c v f : ℕ) :=
  ∑ w : Mask, banded (7-c) (min (7-c) 2) fun n =>
    if 5 < c+n then 0 else scalar n fun n => ∑ j ∈ range (v+n+1),
      peak n (fun t => D3 w v n t j) *
      max 0 (scalar j fun j => scalar w.card fun g => bound c v n j f g)

theorem compact_eq (c v f : ℕ) : tail c v f = compact c v f := by
  simp only [tail,compact,scalar_eq]



set_option maxHeartbeats 400000000

/- Compute the two dyadic envelopes from the exact costs. The downstream
panel and start proofs check their inequalities separately. -/
private def ticks (x : ℚ) : ℕ :=
  (x.num.toNat * 2^360 + x.den - 1) / x.den

private def panelAt (index : ℕ) :=
  let c := index/24
  let v := index/4%6
  let f := index%4+1
  if v ≤ c ∧ c+f ≤ 6 then ticks (compact c v f) else 0

private def panelData : Array ℕ := warmArray% 144 panelAt

def panel (c v f : ℕ) : ℚ :=
  if c ≤ 5 then (panelData.getD (24*c + 4*v + (f-1)) 0 : ℚ) / 2^360 else 0

def startQ7 (d : Fin 4) (l : ℕ) :=
  ∑ m ∈ Bands.first d, banded (7-l) (min (7-l) 2) fun n =>
    ∑ v ∈ range (l+n+1),
      peak n (fun t => A3 16 7 m l n t v false + A3 16 7 m l n t v true) *
        max 0 (panel (l+n) v m.card)


def PanelChecks :=
  ∀ c ≤ 7, ∀ v ≤ c, ∀ f, 1 ≤ f → f ≤ 4 → tail c v f ≤ panel c v f

theorem startBound (menus : MenuChecks) (panels : PanelChecks)
    (u : ℕ) (d : Fin 4) (l : ℕ) (hl : l ≤ 7) :
    Tight.roughCost sharedRaw.expand 7 26 d (A3 u) D3 l ≤ startQ7 d l := by
  apply sum_le_sum
  intro m hm
  have size : 1 ≤ m.card ∧ m.card ≤ 4 := by
    have a : d ∈ m := (mem_filter.mp (mem_filter.mp hm).1).2
    exact ⟨Finset.card_pos.mpr ⟨d,a⟩,by simpa using card_le_univ m⟩
  apply bandMono (min_le_left ..)
  intro n hn
  rw [if_pos (show n<26 by omega)]
  apply sum_le_sum
  intro v hv
  rw [mem_range] at hv
  have same : ∀ t z, A3 u 7 m l n t v z = A3 16 7 m l n t v z := by
    intro t z
    rfl
  simp_rw [same]
  have h := tailBound menus (c:=l+n) (v:=v) (by omega) (by omega) d m hm
  exact mul_le_mul_of_nonneg_left
    (max_le_max le_rfl (h.trans (panels (l+n) (by omega) v (by omega) _ size.1 size.2))) (peakNN ..)


def thin (d : Fin 4) (l : ℕ) :=
  ∑ m ∈ Bands.first d, banded (7-l) (min (7-l) 2) fun n =>
    if 5 < l+n then 0 else ∑ v ∈ range (l+n+1),
      peak n (fun t => A3 16 7 m l n t v false + A3 16 7 m l n t v true) *
        max 0 (panel (l+n) v m.card)

theorem thinEq (d : Fin 4) (l : ℕ) : startQ7 d l = thin d l := by
  unfold startQ7 thin
  apply sum_congr rfl
  intro m _
  apply congrArg (banded _ _)
  funext n
  split
  · rename_i hn
    have z : ∀ v f,panel (l+n) v f = 0 := by
      intro v f
      unfold panel
      split <;> first | rfl | omega
    simp [z]
  rfl



private def upperData : Array ℕ := warmArray% 32 (fun j =>
  ticks (thin ⟨(j/8)%4, by omega⟩ (j%8)))

def upper (d : Fin 4) (l : ℕ) : ℚ :=
  (upperData.getD (8*d.val+l) 0 : ℚ) / 2^360

#print axioms scalar_eq
#print axioms compact_eq
#print axioms startBound
#print axioms thinEq
