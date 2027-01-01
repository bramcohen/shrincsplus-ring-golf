import Uniform2752InteriorJointCross

/-! JointCrossSum2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated
open Uniform2752InteriorBandMatrix Uniform2752InteriorBandValue
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
def localFee (den n h : ℕ) (m : Bool) (xs : List (ℕ × Entry)) :=
  fees den h m ((xs.filter fun p => p.1 == n).map Prod.snd)

def addPair (p q : Pair) : Pair := ⟨p.left+q.left,p.right+q.right⟩

def sumPairs {α : Type} (f : α → Pair) : List α → Pair
  | [] => ⟨0,0⟩
  | x::xs => addPair (f x) (sumPairs f xs)

theorem addFits {a b : Allowance} {p q : Pair} (hp : Fits p a) (hq : Fits q b) :
    Fits (addPair p q) (plus a b) := by
  rcases hp with ⟨l,r,t⟩
  rcases hq with ⟨l',r',t'⟩
  constructor <;> simp only [addPair,plus] <;> linarith

private theorem feeAppend (den h : ℕ) (m : Bool) (xs ys : List Entry) :
    fees den h m (xs ++ ys) = plus (fees den h m xs) (fees den h m ys) := by
  induction xs with
  | nil => cases e : fees den h m ys <;> simp [fees,plus,e]
  | cons x xs ih =>
    rw [List.cons_append,fees,fees den h m (x::xs),ih]
    split
    · exact (Gather.plusAssoc ..).symm
    · rfl

theorem localAppend (den n h : ℕ) (m : Bool) (xs ys : List (ℕ × Entry)) :
    localFee den n h m (xs ++ ys) =
      plus (localFee den n h m xs) (localFee den n h m ys) := by
  simp only [localFee,List.filter_append,List.map_append,feeAppend]

theorem sumFits {α : Type} (den n h : ℕ) (m : Bool) (xs : List α)
    (f : α → Pair) (parts : α → List (ℕ × Entry))
    (each : ∀ x ∈ xs, Fits (f x) (localFee den n h m (parts x))) :
    Fits (sumPairs f xs) (localFee den n h m (xs.flatMap parts)) := by
  induction xs with
  | nil => constructor <;> simp [sumPairs,localFee,fees]
  | cons x xs ih =>
    rw [sumPairs,List.flatMap_cons,localAppend]
    exact addFits (each x (by simp)) (ih (fun y hy => each y (by simp [hy])))

def matrixCap (M : MatIn) := M.slots.foldl (fun p s => p * max mk.cost s.fee) 1

theorem crossSum (den n h : ℕ) (m : Bool) (M : MatIn) (S : Finset Pair)
    (C : CoreRow → Pair) (T : TailRow → Pair)
    (core : n < Gather.size M ∧ h ≤ M.l → ∀ r ∈ M.core, Fits (C r) (localFee den n h m (coreParts mk M r)))
    (tail : n < Gather.size M ∧ h ≤ M.l → ∀ r ∈ M.tail, Fits (T r) (localFee den n h m (tailParts mk M (matrixCap M) r)))
    (cover : n < Gather.size M ∧ h ≤ M.l → ∀ p ∈ S, p.Below (addPair (sumPairs C M.core) (sumPairs T M.tail)))
    (empty : ¬ (n < Gather.size M ∧ h ≤ M.l) → ∀ p ∈ S, p.Below ⟨0,0⟩) :
    Cross S (rawFee den h m M n) := by
  intro p hp q hq
  unfold rawFee
  split
  · rename_i good
    specialize cover good
    change Fits _ (localFee den n h m (M.core.flatMap (coreParts mk M) ++
      M.tail.flatMap (tailParts mk M (matrixCap M))))
    rw [localAppend]
    have pay := addFits (sumFits den n h m M.core C (coreParts mk M) (core good))
      (sumFits den n h m M.tail T (tailParts mk M (matrixCap M)) (tail good))
    exact fitsBelow ⟨(cover p hp).1,(cover q hq).2⟩ pay
  · rename_i bad
    have z : Fits ⟨0,0⟩ ⟨0,0,0⟩ := by constructor <;> simp
    exact fitsBelow ⟨(empty bad p hp).1,(empty bad q hq).2⟩ z

#print axioms addFits
#print axioms localAppend
#print axioms sumFits
#print axioms crossSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated
