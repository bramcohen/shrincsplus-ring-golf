import Uniform2754IncompleteD1WordTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

open Forest

structure SweepIndex (g : ℤ) (b : ℕ) where
  low : ℤ → ℤ
  pick : ℤ → Option Spot
  lower : ∀ z ∈ slotsHere g b, low ((arcs g b).right z) ≤ (arcs g b).left z
  complete : ∀ z ∈ slotsHere g b, 0 < (arcs g b).left z →
    pick ((arcs g b).left z) = some z
  sound : ∀ i z, pick i = some z → z ∈ slotsHere g b ∧ (arcs g b).left z = i

namespace SweepIndex
variable {g : ℤ} {b : ℕ} (I : SweepIndex g b)

def live (d l y : ℤ) :=
  0 < y ∧ y ≤ g*size b ∧ d ≤ l ∧ I.low y ≤ l ∧ l < y+d

theorem next {d l y : ℤ} (hy : 0 ≤ y) {z : Spot} (hz : z ∈ moves g b d l y) :
    I.live d (y+d) ((arcs g b).right z) := by
  obtain ⟨mem,_,_,le,lt⟩ := mem_filter.mp hz
  exact ⟨hy.trans_lt lt,min_le_left _ _,by omega,(I.lower z mem).trans le,by omega⟩

def hit (d i y : ℤ) : Option Spot :=
  if y+d < g*size b then
    (I.pick (i+1)).filter (fun z => decide (y < (arcs g b).right z))
  else none

theorem hitIff {d l y i : ℤ} (pos : 0 ≤ l) (lo : l ≤ i) (hi : i < y+d) (z : Spot) :
    I.hit d i y = some z ↔ z ∈ moves g b d l y ∧ (arcs g b).left z = i+1 := by
  simp only [hit,sweepMoves,mem_filter]
  split
  · rename_i reach
    have pickEq : (I.pick (i+1)).filter (fun x => decide (y < (arcs g b).right x)) = some z ↔
        I.pick (i+1) = some z ∧ y < (arcs g b).right z := by
      cases I.pick (i+1) with
      | none => simp
      | some x =>
        by_cases e : x = z
        · subst x
          simp [Option.filter]
        · simp [Option.filter,e]
    rw [pickEq]
    constructor
    · rintro ⟨pick,lt⟩
      obtain ⟨mem,e⟩ := I.sound _ _ pick
      exact ⟨⟨mem,reach,by omega,by omega,lt⟩,e⟩
    · rintro ⟨⟨mem,_,_,_,lt⟩,e⟩
      exact ⟨e ▸ I.complete z mem (by omega),lt⟩
  · rename_i off
    simp [off]

#print axioms next
#print axioms hitIff
end SweepIndex
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
