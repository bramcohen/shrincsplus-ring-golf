import Uniform2754ChainWarmProofTraceRerate
import Uniform2754ChainWarmProofTraceRootRates
import Uniform2754ChainWarmProofTraceUse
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
namespace RoundedRates

structure Books where
  a : WarmCore.Cube
  b : WarmCore.Cube
  c : WarmCore.Cube
  m : WarmCore.Cube

open WarmCore (cubeOK book16_1_0 book16_1_2 book32_1_0 book32_1_2 book64_1_0 book64_1_2 book16_7_0 book16_7_2)
open Narrow.Carry

structure Correct (D : Books) : Prop where
  a : cubeOK (WarmCore.init book16_1_0 book16_1_2) D.a
  b : cubeOK (WarmCore.init book32_1_0 book32_1_2) D.b
  c : cubeOK (WarmCore.init book64_1_0 book64_1_2) D.c
  m : cubeOK (WarmCore.check book16_7_0 book16_7_2) D.m

def quoteTable (D : Books) : Prices := fun u p l n t j z =>
  if p=6 then
    if n=0 then wordLimb (RootRates.digits l z) j
    else price shelf (2^500) u p ⟨l,n,t,0,0,0,0⟩ z j
  else
    let v := if p=5 then (if u=16 then D.a else if u=32 then D.b else D.c) else D.m
    Narrow.Carry.ceiling v (l+n) n t j 0 z

theorem usable (D : Books) (ok : Correct D) : Safe (quoteTable D) (2^500) := by
  intro u hu p hp x hx ht j hj z
  unfold offers quoteTable
  by_cases p6 : p=6
  · subst p
    rw [if_pos rfl]
    by_cases a : x.arrivals=0
    · have b : x.late=0 := by omega
      rw [if_pos a,←RootRates.paid u x.live j z (by omega) (by omega)]
      simp only [price,a,b,le_refl]
    rw [if_neg a]
    exact le_rfl
  rw [if_neg p6]
  have empty : maskSlot ∅=0 := by decide +kernel
  rw [price,empty]
  split
  · exact Nat.zero_le _
  next h =>
    have no : z=true → j≠x.live+x.arrivals := fun e c => h ⟨e,c⟩
    by_cases p5 : p=5
    · subst p
      rcases hu with rfl|rfl|rfl
      · exact Narrow.Carry.earlier good16_1_0 good16_1_2 link16_1_0 link16_1_2 (w:=1) (by decide) ok.a hx ht hj z no
      · exact Narrow.Carry.earlier good32_1_0 good32_1_2 link32_1_0 link32_1_2 (w:=1) (by decide) ok.b hx ht hj z no
      exact Narrow.Carry.earlier good64_1_0 good64_1_2 link64_1_0 link64_1_2 (w:=1) (by decide) ok.c hx ht hj z no
    have h4 : p≤4 := by omega
    interval_cases p
    · exact Narrow.Carry.middle (w:=6) (by decide) ok.m hx ht hj 0 z no
    · exact Narrow.Carry.middle (w:=5) (by decide) ok.m hx ht hj 0 z no
    · exact Narrow.Carry.middle (w:=4) (by decide) ok.m hx ht hj 0 z no
    · exact Narrow.Carry.middle (w:=3) (by decide) ok.m hx ht hj 0 z no
    · exact Narrow.Carry.middle (w:=2) (by decide) ok.m hx ht hj 0 z no

theorem quoteReduced {scale : ℕ} (D : Books) (ok : Correct D)
    (i : Fin 28) (K : Local) (hi : 0 < scale) (h : 3 ≤ i.val+1) :
    localCharge (2^500) i (Machine.guarded i K) ≤
      totalPrice i (endPrice (quoteTable D) (2^500) scale i K) :=
  reduced _ (usable D ok) i K (by positivity) hi h

#print axioms quoteReduced
