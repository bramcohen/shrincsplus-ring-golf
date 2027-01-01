import Uniform2752InteriorJointTailFits

/-! JointOccurrenceCover2752. -/
namespace Uniform2752InteriorBandCore.Exact
open Uniform2752InteriorBandMatrix
noncomputable section
set_option autoImplicit false

abbrev Occ := Nat × Nat × Nat × TailRow

def occurrences (K : Consts) (T : TailIn) (M : MaskIn) : List Occ :=
  (List.range (min (T.before+1) 29)).flatMap fun c =>
    (List.range (if M.support ≠ 0 then 15 - forced M else 1)).flatMap fun m =>
      if T.k ≤ c ∨ K.small ≤ m then
        (List.range (min (T.after+1) (tailPoly M c m).length)).filterMap fun h =>
          (emitted K T M c m h).map fun r => (c,m,h,r)
      else []

theorem occurrencesRows (K : Consts) (T : TailIn) (M : MaskIn)
    (s : T.support = M.support) (f : T.force = M.force) :
    (occurrences K T M).map (fun a => a.2.2.2) = tail K T := by
  rw [emitTail K T M s f]
  simp only [occurrences,List.map_flatMap,emitCell]
  apply congrArg (List.flatMap · _)
  funext c
  apply congrArg (List.flatMap · _)
  funext m
  split
  · rw [List.map_filterMap]
    apply congrArg (List.filterMap · _)
    funext h
    cases emitted K T M c m h <;> rfl
  · rfl

#print axioms occurrencesRows
end
end Uniform2752InteriorBandCore.Exact

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated
open Uniform2752InteriorBandMatrix Uniform2752InteriorBandValue
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem crossOccurrences {α β : Type} (den n h : ℕ) (m : Bool) (M : MatIn) (S : Finset Pair)
    (xs : List α) (ys : List β) (C : α → CoreRow) (T : β → TailRow)
    (cx : xs.map C = M.core) (ty : ys.map T = M.tail)
    (P : α → Pair) (Q : β → Pair)
    (core : ∀ x ∈ xs, Fits (P x) (localFee den n h m (coreParts mk M (C x))))
    (tail : ∀ y ∈ ys, Fits (Q y) (localFee den n h m (tailParts mk M (matrixCap M) (T y))))
    (cover : ∀ p ∈ S, p.Below (addPair (sumPairs P xs) (sumPairs Q ys)))
    (empty : ¬ (n < Gather.size M ∧ h ≤ M.l) → ∀ p ∈ S, p.Below ⟨0,0⟩) :
    Cross S (rawFee den h m M n) := by
  intro p hp q hq
  unfold rawFee
  split
  · change Fits _ (localFee den n h m (M.core.flatMap (coreParts mk M) ++
      M.tail.flatMap (tailParts mk M (matrixCap M))))
    rw [localAppend,← cx,← ty,List.flatMap_map,List.flatMap_map]
    have pay := addFits (sumFits den n h m xs P (fun x => coreParts mk M (C x)) core)
      (sumFits den n h m ys Q (fun y => tailParts mk M (matrixCap M) (T y)) tail)
    exact fitsBelow ⟨(cover p hp).1,(cover q hq).2⟩ pay
  · rename_i bad
    have z : Fits ⟨0,0⟩ ⟨0,0,0⟩ := by constructor <;> simp
    exact fitsBelow ⟨(empty bad p hp).1,(empty bad q hq).2⟩ z

#print axioms crossOccurrences
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated
