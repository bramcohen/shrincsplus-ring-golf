import Uniform2754OrdinaryHistoryProbePickAdjParts
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum
open Assignment Signed
def reserveAt (n : ℕ) (first : Bool) (i : ℕ) : ℕ :=
  if first ∧ i=0 then 12 else 32+6*(n-i)

def protectedCost (n : ℕ) (first : Bool) (i : ℕ) (fee : Bool → ℚ) : Cost :=
  (max (fee false) ((reserveAt n first i:ℚ)*fee true),fee true)

theorem indexedNet {n : ℕ} (first : Bool) (fee : Fin n → Bool → ℚ) :
    netList first fee =
      List.ofFn (fun i : Fin n => protectedCost n first i.val (fee i)) := by
  induction n generalizing first with
  | zero => simp [netList]
  | succ n ih =>
    rw [netList,List.ofFn_succ,ih]
    congr 1
    · simp only [protectedCost,reserveAt,Fin.val_zero,Nat.sub_zero,and_true]
      cases first <;> norm_num
    apply congrArg List.ofFn
    funext i
    simp [protectedCost,reserveAt]

theorem indexedCover {n : ℕ} (fee : Fin n → Bool → ℚ) (K : Fin n → ℚ × Cost)
    (ok : ∀ i,Covers (protectedCost n true i.val (fee i)) (K i)) :
    List.Forall₂ Covers (netList true fee) (List.ofFn K) := by
  rw [indexedNet]
  suffices ∀ (k : ℕ) (f : Fin k → Cost) (g : Fin k → ℚ × Cost),
      (∀ i,Covers (f i) (g i)) → List.Forall₂ Covers (List.ofFn f) (List.ofFn g)
    from this _ _ _ ok
  intro k
  induction k with
  | zero => intro f g _;simp
  | succ k ih =>
    intro f g covers
    rw [List.ofFn_succ,List.ofFn_succ]
    exact .cons (covers 0) (ih _ _ fun i => covers i.succ)

#print axioms indexedCover
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
