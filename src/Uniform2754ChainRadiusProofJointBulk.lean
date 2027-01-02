import Uniform2754ChainRadiusProofJointSparse
import Uniform2754ChainRadiusProofJointShare
import Uniform2754ChainRadiusProofJointPrune
import Uniform2754ChainRadiusProofStack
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

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair
namespace Joint
open Paired.Duty
open Bands.Cohorts.ChainRim

variable {incoming first : Bool} {w : Window} {p : Paired.Pick (Fin n)}
    {E L : ℕ} {freq : Code → ℕ}

def offeredAt (n : ℕ) (d : Fin 4) (incoming : Bool) (m : Mask)
    (count b s μ : ℕ) :=
  let f := (Partial.due incoming d m).card
  s+b+f ≤ n ∧ f*2 ≤ count ∧ count < 26+f*2 ∧ f ≤ μ ∧ μ ≤ 2*f ∧ μ+s+b ≤ n

def ValidCell (n u : ℕ) (d : Fin 4) (incoming first : Bool) (count : ℕ)
    (freq : Code → ℕ) (F : Stack) :=
  ∀ m ∈ Paired.Duty.selected d incoming first, ∀ t s, 0 ≤ F m t s ∧
    ∀ μ, offeredAt n d incoming m count (mass freq (fun _ => 1)) s μ →
      histTotal n u d m freq s μ ≤ F m t s

theorem fitsQuote {u count : ℕ} {F : Stack}
    (h : ValidCell n u d incoming first count freq F) (hm : m ∈ Paired.Duty.selected d incoming first)
    (t s : ℕ) : tightQuote n u d freq incoming count m t s ≤ F m t s := by
  obtain ⟨nn,paid⟩ := h m hm t s
  unfold tightQuote
  dsimp only
  split
  · rename_i h
    refine max_le nn (sup'_le _ _ fun j hj => paid _ ?_)
    rw [mem_range] at hj
    unfold offeredAt
    dsimp only
    omega
  exact nn

theorem panelByCell (hi : n ≤ 28) (h : Tagged 7 g w) (hp : Paired.weight g (Event.width i) 7 p ≠ 0)
    {F : Stack}
    (a : ValidCell n (Event.width i) d incoming first (Paired.load p false+Paired.load p true)
      (pickFrequency d g p) F) :
    terminalPanel (Event.width i) 26 d (netComputed guide i n d) incoming first g p ≤
      billEnd (Event.width i) w.k (Paired.load p) d incoming first F := by
  apply radiusStackBound hi h hp
  intro m hm
  obtain ⟨_,le⟩ := tightReceipt (i:=i) (p:=p) (d:=d) (incoming:=incoming)
    (first:=first) h.fit.ready m hm
  constructor
  · exact fun t s => (a m hm t s).1
  intro x l z y eq low
  exact (le x z y eq low).trans (fitsQuote a hm _ _)

theorem packedBill {u s μ b A : ℕ} (ok : Possible n d w E L freq) (hi : n ≤ 28)
    (lim : s+b ≤ n) (eb : mass freq (fun _ => 1) = b)
    (ea : mass freq (fun c => c.2.2.2) = A)
    (W : ℕ → ℕ) (S R : ℕ) (hs : 0 < S) (hr : 0 < R)
    (safe : (∑ i ∈ range (29*b+1), W i)*2^128 ≤ R)
    (pay : ∀ i ∈ range (29*b+1),
      coldWeights b A (hotGroups freq) (quietGroups freq)
        (sharedTable n u d m s μ b A (tableDefault n d m s μ b A)) i * S ≤ (W i:ℚ)) :
    histTotal n u d m freq s μ ≤ (readPrice b W freq R : ℚ) / S := by
  rw [shareTable ok hi u m s μ b A eb ea lim (tableDefault n d m s μ b A)]
  exact transfer b A freq (by omega) _ S R hs hr W safe pay

theorem numericBill {u s b A : ℕ} (ok : Possible n d w E L freq) (lo : 3 ≤ n) (hi : n ≤ 28)
    (hl : m ∈ Bands.first d) (lim : s+b ≤ n) (ha : A ≤ b)
    (eb : mass freq (fun _ => 1) = b)
    (ea : mass freq (fun c => c.2.2.2) = A)
    (W : ℕ → ℕ) (S R unit : ℕ) (hs : 0 < S) (hr : 0 < R) (hu : 0 < unit)
    (safe : (∑ i ∈ range (29*b+1), W i)*2^128 ≤ R)
    (pay : ∀ i ∈ range (29*b+1),
      coldWeights b A (hotGroups freq) (quietGroups freq)
        (numericTable unit n d m s b A) i * S ≤ (W i:ℚ)) :
    histTotal n u d m freq s 0 ≤ (readPrice b W freq R : ℚ) / S := by
  refine packedBill ok hi lim eb ea W S R hs hr safe fun j hj => ?_
  exact (mul_le_mul_of_nonneg_right
    (numericUpper hu lo hi hl u s b A lim ha freq (by omega) _ j) (Nat.cast_nonneg _)).trans (pay j hj)

#print axioms panelByCell
#print axioms numericBill
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
