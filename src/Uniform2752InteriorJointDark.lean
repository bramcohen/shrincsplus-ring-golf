import Uniform2752InteriorJointFloor

/-! JointDark2752. Every live order actually contributes to orderedCount. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts Contacts.GuardMask PhysicalRanks
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch InteriorFoldRecur Sites
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000
variable {k : Fin 3} {q : ℕ} {c : Case} {a : Bucket q} {r : Ticket}

def actualColumn (k : Fin 3) (x : Ticket) : Column :=
  ⟨(Event.path k x).dir 44,(Event.path k x).dir 45,
    rankEquiv.symm (Paths.splitRanks x.2).2⟩

theorem actualEnd (k : Fin 3) (x : Ticket) :
    realize (endPos k x) (actualColumn k x) = Event.terminal k x := rfl

theorem maskMove (k : Fin 3) (r x : Ticket) (d : Fin 2049)
    (eq : endPos k r + d = endPos k x) :
    mask (realize d (actualColumn k x)) (realize 0 (actualColumn k r)) = endMask k r x := by
  have a : liftBy (endPos k r) (realize d (actualColumn k x)) = Event.terminal k x := by
    rw [← actualEnd k x]
    simp [liftBy,realize,eq]
  have b : liftBy (endPos k r) (realize 0 (actualColumn k r)) = Event.terminal k r := by
    rw [← actualEnd k r]
    simp [liftBy,realize]
  unfold endMask
  rw [← a,← b]
  simp only [mask,suppliesAdd]

theorem tupleUnion (k : Fin 3) (a : Bucket q) (r : Ticket) (l : List (Fin q))
    (central : ∀ i ∈ l, endPos k (a i) = endPos k r) :
    ∃ v : Fin l.length → Column, orTuple (centerMask (actualColumn k r)) v =
      GuardMask.union (Event.terminal k ∘ a) (Event.terminal k r) l := by
  induction l with
  | nil => exact ⟨Fin.elim0,rfl⟩
  | cons i l ih =>
    obtain ⟨v,hv⟩ := ih fun j hj => central j (List.mem_cons_of_mem _ hj)
    have h : centerMask (actualColumn k r) (actualColumn k (a i)) = endMask k r (a i) :=
      maskMove _ _ _ _ ((add_zero _).trans (central i List.mem_cons_self).symm)
    refine ⟨Fin.cons (actualColumn k (a i)) v,?_⟩
    change orTuple (centerMask (actualColumn k r)) (n := l.length+1) (Fin.cons (actualColumn k (a i)) v) =
      (endMask k r (a i) ||| GuardMask.union (Event.terminal k ∘ a) (Event.terminal k r) l)
    simp only [orTuple,Fin.cons_zero,Fin.cons_succ,h,hv]

theorem scoreMap {X Y : Type} (m : X → ℕ) (n : Y → ℕ) (f : X → Y)
    (l : List X) (eq : ∀ x ∈ l, n (f x) = m x) (i : ℕ) :
    score n i (l.map f) = score m i l := by
  induction l generalizing i with
  | nil => rfl
  | cons x l ih =>
    have tail := ih (fun y hy => eq y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,score,eq x List.mem_cons_self,tail]

theorem countWitness {n : ℕ} (o : Offsets) (t : Column) (v : Fin n → Column)
    (w : Fin o.1.val → Column)
    (h : score (outerMask t) (orTuple (centerMask t) v)
      (List.ofFn (fun i => (o.2 i,w i))) = 1) :
    0 < orderedCount n o.2 := by
  unfold orderedCount
  refine lt_of_lt_of_le ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ t))
  refine lt_of_lt_of_le ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ v))
  refine lt_of_lt_of_le ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ w))
  rw [h]
  decide

theorem orderPositive (S : Source k q) {x : Desc k q} {a : Bucket q} {r : Ticket}
    (nz : S.family.mass x a r ≠ 0) :
    0 < orderedCount (finalState (trace c x)).2.2.1.val (pairOf (offsets k) x a r).2.2 := by
  let C := (centersAt k a r 44).toList
  let o := (pairOf (offsets k) x a r).2
  have len : (finalState (trace c x)).2.2.1.val = C.length := by
    rw [(support_fields nz c).2.2]
    unfold finalState
    rw [(trace_vertex _ c (Fin.last 11)).2.2]
    change (centersAt k a r 44).card = (centersAt k a r 44).toList.length
    simp
  rw [len]
  obtain ⟨v,hv⟩ := tupleUnion k a r C (by
    intro i hi
    exact Fin.ext (mem_filter.mp (Finset.mem_toList.mp hi)).2)
  let f := fun i => (offsets k a r i,actualColumn k (a i))
  let w := fun i => actualColumn k (a (x.guardPerm.2.1 i))
  have e : x.guardPerm.toList.map f = List.ofFn (fun i => (o.2 i,w i)) := by
    rw [InjTuple.toList,List.map_ofFn]
    rfl
  refine countWitness o (actualColumn k r) v w ?_
  rw [← e,hv]
  have eq : ∀ i ∈ x.guardPerm.toList, outerMask (actualColumn k r) (f i) = endMask k r (a i) :=
    fun i hi => maskMove _ _ _ _ (Source.supportedOffset nz i hi)
  rw [scoreMap _ _ _ _ eq]
  obtain ⟨guard,paid⟩ := Source.paidOrder nz
  exact guardGrowth _ _ guard _ paid

theorem noDark (S : Source k q) (c : Case) (u : Trace11) (g : ℕ → ℚ)
    (pos : ∀ f, 0 < g f) : DarkOK S c u g := by
  intro z _ zero
  have empty : ∀ a r, pairDraw S.family c u z a r = 0 := by
    intro a r
    unfold pairDraw
    refine sum_eq_zero fun x hx => ?_
    obtain ⟨mem,pair⟩ := mem_filter.mp hx
    obtain ⟨member,nz⟩ := mem_filter.mp mem
    have h := orderPositive (c := c) S nz
    rw [(mem_filter.mp member).2,pair] at h
    have p := pos (finalState u).2.1.val
    have pow : 0 < (2:ℕ)^k.val := by positivity
    have base : 0 < 16*2^k.val-1 := by omega
    have price : 0 < allowance k q u g z.2 := by
      unfold allowance guardCost guardUnit
      positivity
    exact (price.ne' zero).elim
  simp only [massAt,normalized,avg,empty,sum_const_zero,zero_div,zero_mul,le_refl]

#print axioms maskMove
#print axioms tupleUnion
#print axioms scoreMap
#print axioms countWitness
#print axioms orderPositive
#print axioms noDark
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
