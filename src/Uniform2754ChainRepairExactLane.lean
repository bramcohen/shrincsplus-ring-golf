import Uniform2754ChainRepairLaneAdd
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
namespace Visits
open _root_.Uniform2754.Transition (centeredMenu arrivalMenu byRuns byVisits many bucket
   uncovered started charge bucketHit StatePrice)
variable {A K U : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {f : StatePrice}

abbrev Word4 := Fin 4 → ℕ
abbrev Set4 := Finset (Fin 4)

def stripMask (x y : Word4) (z : Run) (M : Set4) :=
  M.filter fun d => ¬x d < (z.atSlot d.val).bid (x d) (y d)
def skip (x : Word4) (y : Fin n → Word4) (A : Finset (Fin n)) (r : Fin n → Run) : Set4 :=
  univ.filter fun d => ¬∃ i∈A, x d < ((r i).atSlot d.val).bid (x d) (y i d)

theorem skipEq (s : ℕ) (v : DrawRanks n) (A : Finset (Fin n)) (r : Fin n → Run) :
    (holes s v A r).toFinset=skip (quad s v.1) (fun i => quad s (v.2 i)) A r := by
  ext d
  have m : d∈([0,1,2,3]:List (Fin 4)) := by fin_cases d <;> decide
  rw [skip,mem_filter]
  simp only [holes,List.mem_toFinset,List.mem_filter,m,true_and,decide_eq_true_eq,
    mem_univ,quad]

theorem skipAdd (a : i∉A) (x : Word4) (y : Fin n → Word4) (b : Word4) (z : Run) :
    skip x (Function.update y i b) (insert i A) (Function.update r i z) =
    stripMask x b z (skip x y A r) := by
  ext d
  simp only [skip,stripMask,mem_filter,mem_univ,true_and,exists_mem_insert,not_or,
    Function.update_self]
  rw [and_comm]
  refine and_congr ?_ Iff.rfl
  apply not_congr
  apply exists_congr
  intro j
  refine and_congr_right fun v => ?_
  have ne : j≠i := fun t => a (t ▸ v)
  rw [Function.update_of_ne ne,Function.update_of_ne ne]

theorem sharesAdd (a : i∉A) (r : Fin n → Run) (z : Run) :
    shares (insert i A) (Function.update r i z) = shares A r * directMass z 1 := by
  rw [shares,prod_insert a,Function.update_self,shares,mul_comm]
  refine congrArg (· * _) (prod_congr rfl fun j e => ?_)
  rw [Function.update_of_ne (show j≠i from fun b => a (b ▸ e))]

def liveBit (z : Run) := if (z.atSlot 3).live then 1 else 0

theorem survivorAdd (a : i∉A) (m : r∈traces A) (z : Run) :
    (final (Function.update r i z)).card=(final r).card+liveBit z := by
  have e : r i=.dark := not_not.mp (mt (traced m).2.mp a)
  have absent : i∉final r := by simp [finalTrue,e,Run.atSlot,Reentry.Event.live]
  have eq : final (Function.update r i z) = if (z.atSlot 3).live then insert i (final r) else final r := by
    ext j
    by_cases ne : j=i
    · subst j
      split <;> simp [finalTrue, *]
    split <;> simp [finalTrue,ne]
  rw [eq,liveBit]
  split
  · exact card_insert_of_notMem absent
  rfl
#print axioms survivorAdd
end Visits
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

