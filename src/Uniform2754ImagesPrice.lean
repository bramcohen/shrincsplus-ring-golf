import Uniform2754ImagesStage
namespace Alias29.U2754.Images.Bank
open ShrincsGolf OracleComp OracleSpec
open Uniform2754.Calls (Width)
open Alias29.Images.Ring
open Alias29.Images.FieldTree (Node)
open Alias29.Shortage.Final (table)
open Alias29.U2754.Digest (Place)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6500
set_option exponentiation.threshold 600
attribute [local irreducible] book table initialData
open Uniform2754.Calls
def fixedPrice (h : ℕ) := (((List.range 46).drop 2).map (Plan.countAt h)).sum
theorem fullPrice (w : Width) : fixedPrice (ht w) = Uniform2754.Calls.cost (fixed w) := by
  have o : 2^ht w = w.owners := by cases w <;> decide
  unfold fixedPrice Uniform2754.Calls.cost fixed
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply,Layer.cost,mul_one,Plan.countAt,Alias29.Images.Ring.width,
    Nat.add_assoc,Nat.pow_add 2 (ht w),o]
  rfl
theorem visitedPrice (w : Width) (p : Wire.Place) (x : Wire.Bases) (r : Request)
    (h : Wire.Draw) : (Wire.examined w p x r h).base.calls.length = fixedPrice (ht w) := by
  rw [fullPrice]
  exact full_len _ (fixed_unique w)
theorem rowPrice (p : Plan) (j : ℕ) (hj : j < 46) (d : ℕ → Node) :
    (p.stage j d).visits = Plan.countAt p.h j := by
  simp only [Batch.visits,Plan.stage,Plan.normLayer hj,Plan.countAt]
theorem splitPrice (w : Width) :
    Plan.blocks (ht w) 45 = fixedPrice (ht w) + Plan.blocks (ht w) 1 := by
  cases w <;> decide +kernel
#print axioms visitedPrice
#print axioms rowPrice
#print axioms splitPrice
end
end Alias29.U2754.Images.Bank
