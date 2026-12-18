import Uniform2754ChainWarmProofFiveTightCore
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

namespace FiveTightPool

def scalar (i : ℕ) (f : ℕ → ℚ) :=
  match i with
  | 0 => f 0
  | n+1 => f (n+1)

theorem scalar_eq (i : ℕ) (f : ℕ → ℚ) : scalar i f = f i := by cases i <;> rfl

def compact (c v f : ℕ) :=
  ∑ w : Mask, banded (5-c) (min (5-c) 2) fun n =>
    if 3 < c+n then 0 else scalar n fun n => ∑ j ∈ range (v+n+1),
      peak n (fun t => D3 w v n t j) *
      max 0 (scalar j fun j => scalar w.card fun g => bound c v n j f g)

theorem compact_eq (c v f : ℕ) : tail c v f = compact c v f := by
  simp only [tail,compact,scalar_eq]

theorem panel00At1 : tail 0 0 1 ≤ panel 0 0 1 := by rw [compact_eq]; decide +kernel
theorem panel00At2 : tail 0 0 2 ≤ panel 0 0 2 := by rw [compact_eq]; decide +kernel
theorem panel00At3 : tail 0 0 3 ≤ panel 0 0 3 := by rw [compact_eq]; decide +kernel
theorem panel00At4 : tail 0 0 4 ≤ panel 0 0 4 := by rw [compact_eq]; decide +kernel
theorem panel00 : ∀ f : Fin 4, tail 0 0 (f.val+1) ≤ panel 0 0 (f.val+1) := by
  intro f
  fin_cases f
  · exact panel00At1
  · exact panel00At2
  · exact panel00At3
  · exact panel00At4


theorem panel10At1 : tail 1 0 1 ≤ panel 1 0 1 := by rw [compact_eq]; decide +kernel
theorem panel10At2 : tail 1 0 2 ≤ panel 1 0 2 := by rw [compact_eq]; decide +kernel
theorem panel10At3 : tail 1 0 3 ≤ panel 1 0 3 := by rw [compact_eq]; decide +kernel
theorem panel10At4 : tail 1 0 4 ≤ panel 1 0 4 := by rw [compact_eq]; decide +kernel
theorem panel10 : ∀ f : Fin 4, tail 1 0 (f.val+1) ≤ panel 1 0 (f.val+1) := by
  intro f
  fin_cases f
  · exact panel10At1
  · exact panel10At2
  · exact panel10At3
  · exact panel10At4

theorem panel11At1 : tail 1 1 1 ≤ panel 1 1 1 := by rw [compact_eq]; decide +kernel
theorem panel11At2 : tail 1 1 2 ≤ panel 1 1 2 := by rw [compact_eq]; decide +kernel
theorem panel11At3 : tail 1 1 3 ≤ panel 1 1 3 := by rw [compact_eq]; decide +kernel
theorem panel11At4 : tail 1 1 4 ≤ panel 1 1 4 := by rw [compact_eq]; decide +kernel
theorem panel11 : ∀ f : Fin 4, tail 1 1 (f.val+1) ≤ panel 1 1 (f.val+1) := by
  intro f
  fin_cases f
  · exact panel11At1
  · exact panel11At2
  · exact panel11At3
  · exact panel11At4


theorem panel20At1 : tail 2 0 1 ≤ panel 2 0 1 := by rw [compact_eq]; decide +kernel
theorem panel20At2 : tail 2 0 2 ≤ panel 2 0 2 := by rw [compact_eq]; decide +kernel
theorem panel20At3 : tail 2 0 3 ≤ panel 2 0 3 := by rw [compact_eq]; decide +kernel
theorem panel20At4 : tail 2 0 4 ≤ panel 2 0 4 := by rw [compact_eq]; decide +kernel
theorem panel20 : ∀ f : Fin 4, tail 2 0 (f.val+1) ≤ panel 2 0 (f.val+1) := by
  intro f
  fin_cases f
  · exact panel20At1
  · exact panel20At2
  · exact panel20At3
  · exact panel20At4

theorem panel21At1 : tail 2 1 1 ≤ panel 2 1 1 := by rw [compact_eq]; decide +kernel
theorem panel21At2 : tail 2 1 2 ≤ panel 2 1 2 := by rw [compact_eq]; decide +kernel
theorem panel21At3 : tail 2 1 3 ≤ panel 2 1 3 := by rw [compact_eq]; decide +kernel
theorem panel21At4 : tail 2 1 4 ≤ panel 2 1 4 := by rw [compact_eq]; decide +kernel
theorem panel21 : ∀ f : Fin 4, tail 2 1 (f.val+1) ≤ panel 2 1 (f.val+1) := by
  intro f
  fin_cases f
  · exact panel21At1
  · exact panel21At2
  · exact panel21At3
  · exact panel21At4

theorem panel22At1 : tail 2 2 1 ≤ panel 2 2 1 := by rw [compact_eq]; decide +kernel
theorem panel22At2 : tail 2 2 2 ≤ panel 2 2 2 := by rw [compact_eq]; decide +kernel
theorem panel22At3 : tail 2 2 3 ≤ panel 2 2 3 := by rw [compact_eq]; decide +kernel
theorem panel22At4 : tail 2 2 4 ≤ panel 2 2 4 := by rw [compact_eq]; decide +kernel
theorem panel22 : ∀ f : Fin 4, tail 2 2 (f.val+1) ≤ panel 2 2 (f.val+1) := by
  intro f
  fin_cases f
  · exact panel22At1
  · exact panel22At2
  · exact panel22At3
  · exact panel22At4


theorem panel30At1 : tail 3 0 1 ≤ panel 3 0 1 := by rw [compact_eq]; decide +kernel
theorem panel30At2 : tail 3 0 2 ≤ panel 3 0 2 := by rw [compact_eq]; decide +kernel
theorem panel30At3 : tail 3 0 3 ≤ panel 3 0 3 := by rw [compact_eq]; decide +kernel
theorem panel30At4 : tail 3 0 4 ≤ panel 3 0 4 := by rw [compact_eq]; decide +kernel
theorem panel30 : ∀ f : Fin 4, tail 3 0 (f.val+1) ≤ panel 3 0 (f.val+1) := by
  intro f
  fin_cases f
  · exact panel30At1
  · exact panel30At2
  · exact panel30At3
  · exact panel30At4

theorem panel31At1 : tail 3 1 1 ≤ panel 3 1 1 := by rw [compact_eq]; decide +kernel
theorem panel31At2 : tail 3 1 2 ≤ panel 3 1 2 := by rw [compact_eq]; decide +kernel
theorem panel31At3 : tail 3 1 3 ≤ panel 3 1 3 := by rw [compact_eq]; decide +kernel
theorem panel31At4 : tail 3 1 4 ≤ panel 3 1 4 := by rw [compact_eq]; decide +kernel
theorem panel31 : ∀ f : Fin 4, tail 3 1 (f.val+1) ≤ panel 3 1 (f.val+1) := by
  intro f
  fin_cases f
  · exact panel31At1
  · exact panel31At2
  · exact panel31At3
  · exact panel31At4

theorem panel32At1 : tail 3 2 1 ≤ panel 3 2 1 := by rw [compact_eq]; decide +kernel
theorem panel32At2 : tail 3 2 2 ≤ panel 3 2 2 := by rw [compact_eq]; decide +kernel
theorem panel32At3 : tail 3 2 3 ≤ panel 3 2 3 := by rw [compact_eq]; decide +kernel
theorem panel32At4 : tail 3 2 4 ≤ panel 3 2 4 := by rw [compact_eq]; decide +kernel
theorem panel32 : ∀ f : Fin 4, tail 3 2 (f.val+1) ≤ panel 3 2 (f.val+1) := by
  intro f
  fin_cases f
  · exact panel32At1
  · exact panel32At2
  · exact panel32At3
  · exact panel32At4

theorem panel33At1 : tail 3 3 1 ≤ panel 3 3 1 := by rw [compact_eq]; decide +kernel
theorem panel33At2 : tail 3 3 2 ≤ panel 3 3 2 := by rw [compact_eq]; decide +kernel
theorem panel33At3 : tail 3 3 3 ≤ panel 3 3 3 := by rw [compact_eq]; decide +kernel
theorem panel33At4 : tail 3 3 4 ≤ panel 3 3 4 := by rw [compact_eq]; decide +kernel
theorem panel33 : ∀ f : Fin 4, tail 3 3 (f.val+1) ≤ panel 3 3 (f.val+1) := by
  intro f
  fin_cases f
  · exact panel33At1
  · exact panel33At2
  · exact panel33At3
  · exact panel33At4


theorem panelChecks : PanelChecks := by
  intro c hc v hv f lf hf
  let x : Fin 4 := ⟨f-1,by omega⟩
  have fx : f = x.val+1 := by dsimp [x]; omega
  rw [fx]
  by_cases h : 3 < c
  · have z : tail c v (x.val+1) = 0 := by
      unfold tail banded lift scan
      have e : ∀ n, 3 < c+n := fun _ => by omega
      simp only [if_pos (e _),mul_zero,sum_const_zero]
    rw [z]
    interval_cases c <;> simp [panel]
  interval_cases c
  · have : v = 0 := by omega
    subst v
    exact panel00 x
  · interval_cases v
    · exact panel10 x
    · exact panel11 x
  · interval_cases v
    · exact panel20 x
    · exact panel21 x
    · exact panel22 x
  interval_cases v
  · exact panel30 x
  · exact panel31 x
  · exact panel32 x
  · exact panel33 x


