import Uniform2752InteriorJointDark

/-! JointColumns2752. Split the actual draw by terminal columns. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts Contacts.GuardMask PhysicalRanks
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch InteriorFoldRecur Sites
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 26000
variable {k : Fin 3} {q : ℕ} {c : Case} {a : Bucket q} {r : Ticket} {u : Trace11}

abbrev Columns (n : ℕ) (o : Offsets) :=
  Column × (Fin n → Column) × (Fin o.1.val → Column)

def accepts {n : ℕ} (o : Offsets) (t : Columns n o) :=
  score (outerMask t.1) (orTuple (centerMask t.1) t.2.1)
    (List.ofFn fun i => (o.2 i,t.2.2 i))

theorem sumAccepts (n : ℕ) (o : Offsets) :
    ∑ t : Columns n o, accepts o t = orderedCount n o.2 := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun t _ => by rw [Fintype.sum_prod_type]; rfl

def listed (k : Fin 3) (a : Bucket q) (r : Ticket) (l : List (Fin q)) (n : ℕ) :
    Fin n → Column := fun i =>
  (l.map fun j => actualColumn k (a j)).getD i.val (actualColumn k r)

theorem listedUnion (k : Fin 3) (a : Bucket q) (r : Ticket) (l : List (Fin q))
    (central : ∀ i ∈ l, endPos k (a i) = endPos k r) :
    orTuple (centerMask (actualColumn k r)) (listed k a r l l.length) =
      GuardMask.union (Event.terminal k ∘ a) (Event.terminal k r) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have tail := ih fun j hj => central j (List.mem_cons_of_mem _ hj)
    have h : centerMask (actualColumn k r) (actualColumn k (a i)) = endMask k r (a i) :=
      maskMove _ _ _ _ ((add_zero _).trans (central i List.mem_cons_self).symm)
    change (centerMask (actualColumn k r) (actualColumn k (a i)) |||
      orTuple (centerMask (actualColumn k r)) (listed k a r l l.length)) =
      (endMask k r (a i) ||| GuardMask.union (Event.terminal k ∘ a) (Event.terminal k r) l)
    rw [h,tail]

def tagAt (n : ℕ) (o : Offsets) (x : Desc k q) (a : Bucket q) (r : Ticket) : Columns n o :=
  (actualColumn k r,listed k a r (centersAt k a r 44).toList n,
    listed k a r x.guardPerm.toList o.1.val)

theorem acceptedAt (S : Source k q) {x : Desc k q} (nz : S.family.mass x a r ≠ 0) :
    accepts (pairOf (offsets k) x a r).2 (tagAt (finalState (trace c x)).2.2.1.val
      (pairOf (offsets k) x a r).2 x a r) = 1 := by
  let C := (centersAt k a r 44).toList
  let o := (pairOf (offsets k) x a r).2
  have len : (finalState (trace c x)).2.2.1.val = C.length := by
    rw [(support_fields nz c).2.2]
    unfold finalState
    rw [(trace_vertex _ c (Fin.last 11)).2.2]
    change (centersAt k a r 44).card = (centersAt k a r 44).toList.length
    simp
  rw [len]
  have hv := listedUnion k a r C (by
    intro i hi
    exact Fin.ext (mem_filter.mp (Finset.mem_toList.mp hi)).2)
  let f := fun i => (offsets k a r i,actualColumn k (a i))
  have e : x.guardPerm.toList.map f = List.ofFn (fun i : Fin o.1.val =>
      (o.2 i,listed k a r x.guardPerm.toList o.1.val i)) := by
    rw [InjTuple.toList,List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    unfold listed
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_map,List.length_ofFn]; exact i.isLt),
      List.getElem_map,List.getElem_ofFn]
    rfl
  change score (outerMask (actualColumn k r))
    (orTuple (centerMask (actualColumn k r)) (listed k a r C C.length))
    (List.ofFn fun i : Fin o.1.val => (o.2 i,listed k a r x.guardPerm.toList o.1.val i)) = 1
  rw [← e,hv]
  have eq : ∀ i ∈ x.guardPerm.toList, outerMask (actualColumn k r) (f i) = endMask k r (a i) :=
    fun i hi => maskMove _ _ _ _ (Source.supportedOffset nz i hi)
  rw [scoreMap _ _ _ _ eq]
  obtain ⟨guard,paid⟩ := Source.paidOrder nz
  exact guardGrowth _ _ guard _ paid

def preGuard (S : Source k q) (x : Desc k q) (a : Bucket q) (r : Ticket) :=
  let D := S.family.data a r
  D.g1 x.smallSeq * (∏ t, D.g2 t (x.ordChoice t)) * (∏ i, D.g3 i (x.extraArr i))

theorem orderFactor (S : Source k q) {x : Desc k q} (nz : S.family.mass x a r ≠ 0) :
    S.family.mass x a r = preGuard S x a r / (x.guardPerm.1.val.factorial : ℚ) := by
  let D := S.family.data a r
  let E := guardMin (Event.terminal k ∘ a) (Event.terminal k r) (centersAt k a r 44).toList
  have g4 : D.g4 x.guardPerm = 1 / (x.guardPerm.1.val.factorial : ℚ) := by
    have paid : orderMass E x.guardPerm ≠ 0 := (Source.paidOrder nz).2
    change orderMass E x.guardPerm = _
    unfold orderMass at *
    split
    · rename_i h
      rw [h.1]
    · rename_i h
      exact (paid (if_neg h)).elim
  have event := (support_fields nz (false,0,0)).1
  rw [Family.mass,if_pos event] at nz ⊢
  obtain ⟨p,_,hp⟩ := exists_ne_zero_of_sum_ne_zero nz
  have eq : fill D.base D.wit p = x := by
    by_contra no
    exact hp (if_neg no)
  subst x
  change D.mass (fill D.base D.wit p) = _
  rw [DrawData.mass_fill]
  change preGuard S (fill D.base D.wit p) a r * D.g4 (fill D.base D.wit p).guardPerm = _
  rw [g4,mul_one_div]

def cellMembers (S : Source k q) (c : Case) (u : Trace11)
    (z : Finset (Fin q) × Offsets) (a : Bucket q) (r : Ticket) :=
  ((members S.family c u).filter (fun x => S.family.mass x a r ≠ 0)).filter
    (fun x => pairOf (offsets k) x a r = z)

def columnDraw (S : Source k q) (c : Case) (u : Trace11) (z : Finset (Fin q) × Offsets)
    (t : Columns (finalState u).2.2.1.val z.2) : Draw q := fun a r =>
  ∑ x ∈ cellMembers S c u z a r with tagAt (finalState u).2.2.1.val z.2 x a r = t,
    preGuard S x a r

theorem columnSplit (S : Source k q) (c : Case) (u : Trace11)
    (z : Finset (Fin q) × Offsets) (a : Bucket q) (r : Ticket) :
    pairDraw S.family c u z a r =
      ∑ t, columnDraw S c u z t a r / (z.2.1.val.factorial : ℚ) := by
  let tag := fun x : Desc k q => tagAt (finalState u).2.2.1.val z.2 x a r
  have maps : ∀ x ∈ cellMembers S c u z a r, tag x ∈ univ := fun _ _ => mem_univ _
  change (∑ x ∈ cellMembers S c u z a r, S.family.mass x a r) = _
  rw [sum_fiberwise_of_maps_to maps (fun x => S.family.mass x a r)]
  refine sum_congr rfl fun t _ => ?_
  unfold columnDraw
  rw [Finset.sum_div]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨mem,pair⟩ := mem_filter.mp (mem_filter.mp hx).1
  rw [orderFactor S (mem_filter.mp mem).2,← pair]
  rfl

theorem rejectedColumn (S : Source k q) (c : Case) (u : Trace11)
    (z : Finset (Fin q) × Offsets) (t : Columns (finalState u).2.2.1.val z.2)
    (miss : accepts z.2 t ≠ 1) : normalized k (columnDraw S c u z t) = 0 := by
  have zero : ∀ a r, columnDraw S c u z t a r = 0 := by
    intro a r
    refine sum_eq_zero fun x hx => ?_
    obtain ⟨mem,tag⟩ := mem_filter.mp hx
    obtain ⟨hm,pair⟩ := mem_filter.mp mem
    obtain ⟨hu,nz⟩ := mem_filter.mp hm
    have ok := acceptedAt (c := c) S nz
    rw [(mem_filter.mp hu).2,pair,tag] at ok
    exact (miss ok).elim
  simp only [normalized,avg,zero,sum_const_zero,zero_div,zero_mul]

#print axioms sumAccepts
#print axioms listedUnion
#print axioms acceptedAt
#print axioms orderFactor
#print axioms columnSplit
#print axioms rejectedColumn
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
