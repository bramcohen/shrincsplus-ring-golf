import Uniform2752InteriorParamOffset

/-! A paid guard uses the same word as the strict terminal count. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Contacts Contacts.GuardMask Paths Batch Sites PhysicalRanks
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

theorem score_map {X Y : Type} (m : X → ℕ) (n : Y → ℕ) (f : X → Y)
    (l : List X) (i : ℕ) (same : ∀ x ∈ l, m x = n (f x)) :
    score m i l = score n i (l.map f) := by
  induction l generalizing i with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons,score,score,same x List.mem_cons_self]
    exact congrArg (fun t => if (i ||| n (f x)) = i then 0 else t)
      (ih _ (fun y hy => same y (List.mem_cons_of_mem _ hy)))

theorem mask_tuple {H X : Type} (a : H → Contacts.End) (b : Contacts.End)
    (m : X → ℕ) (f : H → X) {c : ℕ} (v : Fin c → H)
    (same : ∀ i, mask (a (v i)) b = m (f (v i))) :
    GuardMask.union a b (List.ofFn v) = orTuple m (f ∘ v) := by
  induction c with
  | zero => simp [GuardMask.union,orTuple]
  | succ c ih =>
    rw [List.ofFn_succ,orTuple]
    change (mask (a (v 0)) b ||| GuardMask.union a b (List.ofFn (fun i : Fin c => v i.succ))) = _
    rw [same 0,ih (fun i => v i.succ) (fun i => same i.succ)] <;> rfl

def colAt (k : Fin 3) (r : Ticket) := (draw k r).2.2.1

theorem mask_at {k : Fin 3} {r x : Ticket} {d : Fin 2049}
    (atSite : endPos k r + d = endPos k x) :
    endMask k r x = mask (realize d (colAt k x)) (realize 0 (colAt k r)) := by
  have hx : liftBy (endPos k r) (realize d (colAt k x)) = Event.terminal k x := by
    change realize (endPos k r + d) (colAt k x) = _
    rw [atSite]
    rfl
  have hr : liftBy (endPos k r) (realize 0 (colAt k r)) = Event.terminal k r := by
    change realize (endPos k r + 0) (colAt k r) = _
    rw [add_zero]
    rfl
  rw [endMask,← hx,← hr]
  simp only [mask,suppliesAdd]

variable {k : Fin 3} {q : ℕ} {S : Source k q} {x : Desc k q} {a : Bucket q} {r : Ticket}

theorem Source.actualScore (nz : S.family.mass x a r ≠ 0) :
    let C := (centersAt k a r 44).toList
    let tag := fun i => (offsets k a r i,colAt k (a i))
    score (outerMask (colAt k r))
      (orTuple (centerMask (colAt k r)) ((colAt k ∘ a) ∘ C.get))
      (List.ofFn (tag ∘ x.guardPerm.2.1)) = 1 := by
  let C := (centersAt k a r 44).toList
  let tag := fun i => (offsets k a r i,colAt k (a i))
  obtain ⟨g,paid⟩ := Source.paidOrder nz
  have grow := guardGrowth _ _ g _ paid
  have start := mask_tuple (Event.terminal k ∘ a) (Event.terminal k r)
    (centerMask (colAt k r)) (colAt k ∘ a) C.get (by
      intro i
      refine mask_at (k := k) (r := r) (x := a (C.get i)) (d := 0) ?_
      rw [add_zero]
      have mem : C.get i ∈ centersAt k a r 44 := mem_toList.mp (List.get_mem C i)
      exact Fin.ext (mem_filter.mp mem).2.symm)
  rw [List.ofFn_get] at start
  have move := score_map (endMask k r ∘ a) (outerMask (colAt k r)) tag
    x.guardPerm.toList (GuardMask.union (Event.terminal k ∘ a) (Event.terminal k r) C)
    (fun i hi => mask_at (Source.supportedOffset nz i hi))
  have done := move.symm.trans grow
  rw [start,InjTuple.toList,List.map_ofFn] at done
  exact done

#print axioms score_map
#print axioms mask_tuple
#print axioms mask_at
#print axioms Source.actualScore
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
