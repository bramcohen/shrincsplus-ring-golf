import Uniform2754ChainRadiusProofOverflow
import Uniform2754SmallDueTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty
open Finset Contacts Paths History2754Arrival
open Partial.Flex.Wide.History2754 Partial.Flex.Wide.History2754.Witness
open Partial.Flex.Wide.History2754.Witness.Discount
open Ordinary2754.Triple.Seam.PhysicalSum.Bands
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] [DecidableEq H]
variable {q u k : ℕ} {d : Fin 4} {C : RowCost (Fin q)} {g : Fin q → Status} {w : Window}

def refinedTable (u q : ℕ) (D : Menu) (i first : Bool) (w : Window) :=
  row q (RefinedGate.capBase w u 7 q) (RefinedGate.capCode w u 7 q) (den u 7) (quote u q D i first w)

theorem viaRefined (hu : Width u) (fit : Tagged 7 g w) {i first : Bool} {D : Menu}
    (h : Supports u k d C i first g w D) :
    ask u k d C i first g ≤ refinedTable u q D i first w := by
  have c := RefinedGate.capacity fit hu (by decide)
  simp only [Fintype.card_fin] at c
  obtain ⟨a,m,ρ,v,s,z⟩ := c
  refine (splitPanel ..).trans ?_
  unfold refinedTable
  rw [←z,rowEq q _ _ _ ρ m s]
  apply sum_le_sum
  intro p _
  have y := priceTicks ρ _ a g u 7 v p
  have nn : 0 ≤ weight g u 7 p := prod_nonneg fun _ _ => rateNonneg ..
  have pos : 0 ≤ quote u q D i first w (load p false) (load p true) := by
    unfold quote;split
    · exact le_max_left ..
    exact le_rfl
  by_cases r : weight g u 7 p=0
  · rw [r,zero_mul];exact mul_nonneg (nn.trans y) pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_right y pos)
  apply mul_le_mul_of_nonneg_left _ nn
  have fitLoad : w.k+w.x+load p false+load p true ≤ q := liveLoad (w:=erased w) fit.fit.toFullFits r
  rw [quote,if_pos fitLoad]
  exact (h p r).trans (le_max_right ..)
#print axioms viaRefined
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open Duty

variable {p : Paired.Pick (Fin n)} {incoming first : Bool} {w : Window}


namespace Duty

theorem integerAsk [Fact _root_.Uniform2754.WarmReplay] (lim : n ≤ 28) (h : Tagged 7 g w) (D : Menu)
    {scale : ℕ} (hs : 0 < scale)
    (cert : ∀ p : Paired.Pick (Fin n), Paired.weight g (Event.width i) 7 p ≠ 0 →
      ∃ f : Ticks, IntegerChecks i d g p incoming first scale f ∧
      billEnd (Event.width i) w.k (Paired.load p) d incoming first (tickStack scale f) ≤
        D incoming first w (Paired.load p false) (Paired.load p true)) :
    ask (Event.width i) 26 d (netComputed guide i n d) incoming first g ≤
      refinedTable (Event.width i) n D incoming first w := by
  have hu : Width (Event.width i) := by fin_cases i <;> unfold Width <;> decide
  apply viaRefined hu h
  intro p hp
  obtain ⟨f,hf,c⟩ := cert p hp
  exact (integerStackBound lim h hp hs hf).trans c

#print axioms integerAsk
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
