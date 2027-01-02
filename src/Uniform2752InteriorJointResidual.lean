import Uniform2752InteriorJointRecur
import Uniform2752InteriorBandMatrix

/-! One-bit success criterion. See JointResidual2752. -/
namespace Uniform2752InteriorBandTargets
open Uniform2752InteriorBandValue
set_option autoImplicit false
set_option maxHeartbeats 1500000

def cleanStep (clean : Bool) (B : BlockIn) :=
  B.first || B.flags.all (fun fi => clean && fi.locals.isEmpty)

def cleanSource (clean : Bool) (B : Uniform2752InteriorBandMatrix.BlockSrc) :=
  B.first || B.flags.all (fun fi => clean && fi.locals.isEmpty)

namespace Residual

theorem mapEmpty {A B : Type} (f : A → B) (xs : List A) :
    (xs.map f).isEmpty = xs.isEmpty := by cases xs <;> rfl

theorem appEmpty {A : Type} (xs ys : List A) :
    (xs ++ ys).isEmpty = (xs.isEmpty && ys.isEmpty) := by
  cases xs <;> simp

theorem insertDirty (z : Changes) (d f : Nat) (v : Vec) :
    (addChange z d f v).isEmpty = false := by
  cases z with
  | nil => rfl
  | cons x xs => unfold addChange; split <;> rfl

theorem changesEmpty (l : List (Nat × Vec)) (z : Changes) (f : Nat) :
    (l.foldl (fun acc dv => addChange acc dv.1 f dv.2) z).isEmpty =
      (z.isEmpty && l.isEmpty) := by
  induction l generalizing z with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih, insertDirty]; simp

theorem emits (den front : Nat) (st : Flags × Changes) (first : Bool) (fi : FlagIn) :
    (flagStep den front st.1 st.2 first fi).2.isEmpty =
      (first || (st.2.isEmpty && fi.locals.isEmpty)) := by
  cases first
  · simp [flagStep, mapEmpty, appEmpty]
  · rfl

def update (den front : Nat) (st : Flags × Changes) (first : Bool)
    (acc : Flags × Changes) (fi : FlagIn) : Flags × Changes :=
  let r := flagStep den front st.1 st.2 first fi
  (acc.1 ++ [(fi.f, r.1)], r.2.foldl (fun Z dv => addChange Z dv.1 fi.f dv.2) acc.2)

theorem updateEmpty (den front : Nat) (st : Flags × Changes) (first : Bool)
    (acc : Flags × Changes) (fi : FlagIn) :
    (update den front st first acc fi).2.isEmpty =
      (acc.2.isEmpty && (first || (st.2.isEmpty && fi.locals.isEmpty))) := by
  simp only [update, changesEmpty, emits]

theorem flagsEmpty (den front : Nat) (st : Flags × Changes) (first : Bool)
    (acc : Flags × Changes) (l : List FlagIn) :
    (l.foldl (update den front st first) acc).2.isEmpty =
      (acc.2.isEmpty && (first || l.all (fun fi => st.2.isEmpty && fi.locals.isEmpty))) := by
  induction l generalizing acc with
  | nil => simp
  | cons fi l ih =>
    rw [List.foldl_cons, ih, updateEmpty]
    cases first <;> simp [Bool.and_assoc]

theorem blockEmpty (den front : Nat) (st : Flags × Changes) (B : BlockIn) :
    (blockStep den front st B).2.isEmpty = cleanStep st.2.isEmpty B := by
  exact (flagsEmpty den front st B.first ([],[]) B.flags).trans (by simp [cleanStep])

theorem blocksEmpty (den front : Nat) (st : Flags × Changes) (l : List BlockIn) :
    (l.foldl (blockStep den front) st).2.isEmpty = l.foldl cleanStep st.2.isEmpty := by
  induction l generalizing st with
  | nil => rfl
  | cons B l ih => rw [List.foldl_cons, List.foldl_cons, ih, blockEmpty]

theorem transfer (K : Uniform2752InteriorBandMatrix.Consts)
    (b : Bool) (B : Uniform2752InteriorBandMatrix.BlockSrc) :
    cleanStep b (Uniform2752InteriorBandMatrix.toBlock K B) = cleanSource b B := by
  simp only [cleanStep, cleanSource, Uniform2752InteriorBandMatrix.toBlock,
    List.all_map, Function.comp_def, mapEmpty]

theorem transfers (K : Uniform2752InteriorBandMatrix.Consts)
    (b : Bool) (l : List Uniform2752InteriorBandMatrix.BlockSrc) :
    (l.map (Uniform2752InteriorBandMatrix.toBlock K)).foldl cleanStep b =
      l.foldl cleanSource b := by
  induction l generalizing b with
  | nil => rfl
  | cons B l ih => rw [List.map_cons, List.foldl_cons, List.foldl_cons, transfer, ih]

#print axioms mapEmpty
#print axioms appEmpty
#print axioms insertDirty
#print axioms changesEmpty
#print axioms emits
#print axioms updateEmpty
#print axioms flagsEmpty
#print axioms blockEmpty
#print axioms blocksEmpty
#print axioms transfer
#print axioms transfers
end Residual

theorem success (den front : Nat) (T0 T4 : Vec) (blocks : List BlockIn)
    (initial : List Nat) :
    (value den front T0 T4 blocks initial).isSome = blocks.foldl cleanStep true := by
  have test (b : Bool) (n : Nat) : (if b then some n else none).isSome = b := by
    cases b <;> rfl
  simp only [value, test]
  exact Residual.blocksEmpty den front ([(0,T0),(4,T4)],[]) blocks

theorem sourceRecur (K : Uniform2752InteriorBandMatrix.Consts) (den front : Nat)
    (T0 T4 : Vec) (blocks : List Uniform2752InteriorBandMatrix.BlockSrc)
    (initial : List Nat) :
    RecurTarget den front T0 T4
      (blocks.map (Uniform2752InteriorBandMatrix.toBlock K)) initial ↔
        blocks.foldl cleanSource true = true := by
  rw [recurTarget_iff, success, Residual.transfers]

theorem reset (before after : List BlockIn) (B : BlockIn) (first : B.first = true)
    (ok : ∀ b ∈ after, ∀ f ∈ b.flags, f.locals.isEmpty = true) :
    (before ++ B :: after).foldl cleanStep true = true := by
  rw [List.foldl_append, List.foldl_cons]
  have clean (b : Bool) : cleanStep b B = true := by simp [cleanStep, first]
  rw [clean]
  induction after with
  | nil => rfl
  | cons C cs ih =>
    have h : C.flags.all (fun f => f.locals.isEmpty) = true :=
      List.all_eq_true.mpr (ok C (by simp))
    have step : cleanStep true C = true := by simp only [cleanStep, Bool.true_and, h, Bool.or_true]
    rw [List.foldl_cons, step]
    exact ih (fun b hb => ok b (List.mem_cons_of_mem _ hb))

#print axioms success
#print axioms sourceRecur
#print axioms reset
end Uniform2752InteriorBandTargets
