import ReaderPMInstall2752
import Uniform2752ReaderExchange

/-! ReaderPM2752. Keep every replica, including unusable copies. -/
namespace Uniform2752.Reader.PM
open ShrincsGolf Alias29.U2754.Images
open Alias29.U2752.Coupled (Adaptive destFull fillFree exchange_sum Cells)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Calls.Wire (Ring)
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

section swap
variable {Q A I Z : Type} [Fintype I] [Fintype Z] [Fintype A]
    {n : ℕ} (N : I → Finset Q) (S : ∀ i, Adaptive (A := A) (N i) n)
    (O : I → Q → A) (copies : I → ℚ) (usable : I → Prop)

def block (G : I → (Q → A) → ℚ) (i : I) (after : Prop) : ℚ :=
  copies i * ∑ w : Cells (N i) → A, ∑ u : Fin n → A,
    G i (if after ∧ usable i then destFull (S i) (fillFree (O i) w) u else fillFree (O i) w)

theorem all_blocks (G : I → (Q → A) → ℚ) :
    (∑ i, block N S O copies usable G i True) =
      ∑ i, block N S O copies usable G i False := by
  refine sum_congr rfl fun i _ => ?_
  by_cases h : usable i
  · simp only [block,h,and_self,if_true,false_and,if_false]
    rw [exchange_sum]
  · simp [block,h]

end swap

section transfer
variable {D : Finset Query} {J Z B : Type} [Fintype J] [Fintype Z] [Fintype B]
    (slots : J ↪ Ring) (inside : ∀ j, ringQuery (slots j) ∈ D)
    (sd : B → BitVec 128) (cover : ∀ b a, request (sd b) a ∈ D) (r : B → RawTable)

/-- B includes the fixed raw table, key, coins and independent replica indices.
The statistic may retain B. For each t the caller chooses its own slots. -/
theorem nonce_pm (π : Z → Prop) (v : Z → J → BitVec 256)
    (P : B → (↥D → BitVec 256) → Prop)
    (keep : ∀ b f g, P b f → (∀ q, (¬ ∃ j, ringCells slots inside j = q) → g q = f q) → P b g)
    (bOf : Z → B) (table : Z → ↥D → BitVec 256)
    (test : ∀ z, π z ↔ P (bOf z) (table z))
    (read : ∀ z, π z → v z = table z ∘ ringCells slots inside)
    (law : ∀ G : B → (↥D → BitVec 256) → ℚ,
      (∑ z, G (bOf z) (table z)) =
      ∑ b, ∑ f, G b (install (sd b) D (cover b) (r b) f))
    (g : (J → BitVec 256) → ℚ) :
    (∑ z ∈ univ.filter π, g (v z)) =
      ((univ.filter (fun z => π z ∧ v z = 0)).card : ℚ) * ∑ x, g x := by
  let count (x : J → BitVec 256) (b : B) (f : ↥D → BitVec 256) : ℚ :=
    if P b f ∧ f ∘ ringCells slots inside = x then 1 else 0
  have transport (x : J → BitVec 256) :
      (∑ z, if π z ∧ v z = x then (1 : ℚ) else 0) =
      ∑ b, ∑ f, count x b (install (sd b) D (cover b) (r b) f) := by
    rw [← law (count x)]
    refine sum_congr rfl fun z _ => ?_
    by_cases h : π z
    · simp only [count,← test z,h,read z h]
    · simp [count,← test z,h]
  apply weighted
  intro x
  rw [transport x]
  calc
    _ = ∑ b, ∑ f, count 0 b (install (sd b) D (cover b) (r b) f) :=
      sum_congr rfl fun b _ => installed_flat slots inside (sd b) (cover b) (r b) (P b) (keep b) x 0
    _ = _ := by
      rw [← transport 0, ← sum_filter]
      simp

end transfer

#print axioms all_blocks
#print axioms nonce_pm
end
end Uniform2752.Reader.PM
