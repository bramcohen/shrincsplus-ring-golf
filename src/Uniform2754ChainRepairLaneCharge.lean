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

def openMask (A : Finset (Fin n)) (r : Fin n → Run) :=
  uncovered (fun j : ↥A => r j.val)

theorem atInsert (a : i∉A) (m : r∈traces A) {z : Run} {fresh : Bool} (q : z∈lane fresh)
    (f : StatePrice) :
    f (final (Function.update r i z)).card (openMask (insert i A) (Function.update r i z)) =
      _root_.Uniform2754.Transition.move f (final r).card (openMask A r) (bucket z) := by
  have v := ((laneTraits fresh _).mp q).1
  have e : r i=.dark := not_not.mp (mt (traced m).2.mp a)
  have absent : i∉final r := by simp [finalTrue,e,Run.atSlot,Reentry.Event.live]
  have alive := laneSurvive fresh z q
  have eq : final (Function.update r i z) = if bucket z=5 then insert i (final r) else final r := by
    ext j
    by_cases ne : j=i
    · subst j
      split <;> simp [finalTrue,alive,absent, *]
    split <;> simp [finalTrue,ne]
  have value (d : Fin 4) : d∈openMask (insert i A) (Function.update r i z) ↔
      d∈openMask A r ∧ bucket z≠d.val := by
    simp only [openMask,uncovered,BlockCut.Correction.misses,mem_filter,mem_univ,true_and,Subtype.exists,
      exists_prop,not_exists,not_and]
    rw [forall_mem_insert]
    have u : (∀ j∈A,¬BlockCut.automatic
        ((Function.update r i z j).atSlot d.val)) ↔
        (∀ j∈A,¬BlockCut.automatic ((r j).atSlot d.val)) := by
      apply forall_congr'
      intro j
      apply forall_congr'
      intro g
      rw [Function.update_of_ne (show j≠i from fun b => a (b ▸ g))]
    rw [u,Function.update_self,bucketHit z v]
    tauto
  rw [eq]
  unfold _root_.Uniform2754.Transition.move
  by_cases h : bucket z<4
  · rw [dif_pos h,if_neg (by omega : bucket z≠5)]
    apply congrArg (f _)
    ext d
    rw [value,mem_erase]
    simp [Fin.ext_iff,eq_comm,and_comm]
  rw [dif_neg h]
  have o : openMask (insert i A) (Function.update r i z)=openMask A r := by
    ext d
    rw [value,and_iff_left (by omega : bucket z≠d.val)]
  rw [o]
  split
  · rw [card_insert_of_notMem absent]
  rfl
#print axioms atInsert
end Visits
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

