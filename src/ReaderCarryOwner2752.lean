import ReaderOwnerFirstExit2752
import Uniform2752ReaderCarryLog

noncomputable section
namespace Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open ShrincsGolf RiscvZkvm.Rv64
open Alias29.Shortage (Ans)
open Alias29.SignRetry (exhausted)
open Alias29.U2752 (legacy2752)
open Alias29.U2752.LogCap.OwnerPass (FirstOne)
open Alias29.U2752.Signer.Scan.Attached.Route (height)
open Alias29.U2752.SignerLog.Scan.TargetStages.Isolated (Starts starts zeroInputs)
open Uniform2752.CountScreen (data newCT)
open Uniform2752.Digest (Place)
open Uniform2752.Reuse.Mask (layoutDeep upperHiLeaf OwnerFacts unitPolicy)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

open Alias29.U2752.MaskClasses (row2752)
open Uniform2752.Reuse.Mask (Classes deepAt deep_classes_none upperHiLeaf_le install_off)
open Uniform2752.Reuse.Mask.LogRows

variable {D : Finset Query}
    (hb : Alias29.U2754.Images.Bank.book ⊆ D) (C : Calls D)
    (σ : ∀ p, Fin (newCT 0) → Equiv.Perm (J D p))
    (input : ShrincsGolf.Input legacy2752.sizes .sign)

def carryBasis : OwnerR1 D where
  carry := ownerCarry hb C
  high := ownerCarry_hi hb C
  rho p x := σ p (ownerCarry hb C p x)
  exterior := by
    intro p x y same
    apply congrArg (σ p)
    apply ownerCarry_hi
    intro d hd
    apply same d (upperHiLeaf_le _ p hd)
    intro j eq
    exact Uniform2752.Reuse.Mask.Classes.hoff_leaf Alias29.U2752.MaskClasses.classes2752 D deepAt
      deep_classes_none p j (eq.symm ▸ hd)

def rowHash (p : Place) (c : Fin (newCT 0)) (v : J D p → Ans) : Hash := fun q =>
  if mem : q ∈ D then
    if row : row2752 q = some (.leaf p) then v (σ p c (Basis.coord mem row))
    else 0
  else 0

def orderCalls : Calls D :=
  { C with ownerExitOne := fun p c v =>
      FirstOne (rowHash σ p c v) ((starts input).start p c) }

theorem carryRead (p : Place) (x : D → Ans) (v : J D p → Ans) :
    ((carryBasis hb C σ).basis input).read p (((layoutDeep D).leaf.place p).install x v) =
      rowHash σ p (ownerCarry hb C p x) v := by
  have perm := (carryBasis hb C σ).exterior p (((layoutDeep D).leaf.place p).install x v) x
    (fun d _ away => install_off _ p x v d away)
  funext q
  unfold Basis.read rowHash
  by_cases mem : q ∈ D
  · rw [dif_pos mem, dif_pos mem]
    by_cases row : row2752 q = some (.leaf p)
    · rw [dif_pos row, dif_pos row]
      change (((layoutDeep D).leaf.place p).install x v)
        ((layoutDeep D).leaf.block p ((carryBasis hb C σ).rho p
          (((layoutDeep D).leaf.place p).install x v) (Basis.coord mem row))) = _
      rw [perm]
      exact ((layoutDeep D).leaf.place p).fresh x v _
    · rw [dif_neg row, dif_neg row]
  · rw [dif_neg mem, dif_neg mem]

def orderOwner (one : ∀ q : Query, q.1 = 0 → q ∈ D)
    (p : Place) (x : D → Ans) :
    OwnerFacts (Uo₀ hb (orderCalls C σ input)) p x := by
  let R := carryBasis hb C σ
  let F := R.facts input one p x
  refine ⟨F.sp, F.short, F.pairs, F.carry, F.loss, ?_⟩
  intro v good win
  have h := R.firstExit input one p x v good win
  rw [nb_install hb (orderCalls C σ input) p x v]
  rw [carryRead hb C σ input p x v] at h
  exact ⟨rfl, h⟩

#print axioms carryBasis
#print axioms carryRead
#print axioms orderOwner
end Uniform2752.GiveUp.LogRows.Orders.OwnerModel
end
