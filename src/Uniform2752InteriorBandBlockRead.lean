import Uniform2752InteriorBandChangeRead

/-! Read the plain flag table and each carried change of a
block directly from the input flag order. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
set_option autoImplicit false

def atChange (e f : ℕ) (xs : List (ℕ × QVec)) : QFlags :=
  xs.flatMap fun p => if e = p.1 then [(f,p.2)] else []

theorem carried_fold (Z : QChanges) (e f : ℕ) (xs : List (ℕ × QVec)) :
    carried (xs.foldl (fun z p => qaddChange z p.1 f p.2) Z) e =
      carried Z e ++ atChange e f xs := by
  induction xs generalizing Z with
  | nil => simp [atChange]
  | cons p xs ih =>
    rw [List.foldl_cons,ih,carried_add,List.append_assoc]
    rfl

abbrev FlagStepFn := FlagIn → QVec × List (ℕ × QVec)

def appendFlag (r : FlagStepFn) (st : QFlags × QChanges) (fi : FlagIn) : QFlags × QChanges :=
  (st.1 ++ [(fi.f,(r fi).1)],
    (r fi).2.foldl (fun z p => qaddChange z p.1 fi.f p.2) st.2)

theorem plain_fold (r : FlagStepFn) (st : QFlags × QChanges) (fs : List FlagIn) :
    (fs.foldl (appendFlag r) st).1 =
      st.1 ++ fs.map (fun fi => (fi.f,(r fi).1)) := by
  induction fs generalizing st with
  | nil => simp
  | cons fi fs ih => rw [List.foldl_cons,ih,appendFlag]; simp

theorem change_fold (r : FlagStepFn) (st : QFlags × QChanges) (fs : List FlagIn) (e : ℕ) :
    carried (fs.foldl (appendFlag r) st).2 e =
      carried st.2 e ++ fs.flatMap (fun fi => atChange e fi.f (r fi).2) := by
  induction fs generalizing st with
  | nil => simp
  | cons fi fs ih =>
    rw [List.foldl_cons,ih,appendFlag]
    simp only [carried_fold,List.flatMap_cons,List.append_assoc]

variable (den front : ℕ) (st : QFlags × QChanges) (B : BlockIn)

def flagResult := qflagStep den front st.1 st.2 B.first

theorem plain_block :
    (qblockStep den front st B).1 =
      B.flags.map (fun fi => (fi.f,(flagResult den front st B fi).1)) :=
  plain_fold (flagResult den front st B) ([],[]) B.flags

theorem change_block (e : ℕ) :
    carried (qblockStep den front st B).2 e =
      B.flags.flatMap (fun fi => atChange e fi.f (flagResult den front st B fi).2) :=
  change_fold (flagResult den front st B) ([],[]) B.flags e

#print axioms plain_block
#print axioms change_block
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
