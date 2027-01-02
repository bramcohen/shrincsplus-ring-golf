import Uniform2752InteriorJointGuardMean

/-! JointLabels2752. Tag the draw with the actual center and guard labels. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts PhysicalRanks
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch InteriorFoldRecur Sites
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 26000
variable {k : Fin 3} {q n h : ℕ} {c : Case} {a : Bucket q} {r : Ticket} {u : Trace11}

def roster (C G : List (Fin q)) : Fin C.length ⊕ Fin G.length → Fin q :=
  Sum.elim C.get G.get

theorem rosterInj (C G : List (Fin q)) (nc : C.Nodup) (ng : G.Nodup)
    (dis : ∀ i ∈ G, i ∉ C) : Function.Injective (roster C G) := by
  rintro (i|i) (j|j) eq
  · exact congrArg Sum.inl (List.nodup_iff_injective_get.mp nc eq)
  · change C.get i = G.get j at eq
    exact (dis _ (List.get_mem G j) (eq ▸ List.get_mem C i)).elim
  · change G.get i = C.get j at eq
    exact (dis _ (List.get_mem G i) (eq.symm ▸ List.get_mem C j)).elim
  · exact congrArg Sum.inr (List.nodup_iff_injective_get.mp ng eq)

abbrev Assignment (q n h : ℕ) := (Fin n ⊕ Fin h) ↪ Fin q

def Records (f : Assignment q n h) (C G : List (Fin q)) : Prop :=
  List.ofFn (fun i => f (.inl i)) = C ∧ List.ofFn (fun i => f (.inr i)) = G

private theorem sameFn {f g : Fin n → Fin q} (eq : List.ofFn f = List.ofFn g) (i : Fin n) :
    f i = g i := by
  have e : (List.ofFn f)[i.val]? = (List.ofFn g)[i.val]? :=
    congrArg (fun l : List (Fin q) => l[i.val]?) eq
  rw [List.getElem?_eq_getElem (by simpa using i.isLt),
    List.getElem?_eq_getElem (by simpa using i.isLt),List.getElem_ofFn,List.getElem_ofFn] at e
  exact Option.some.inj e

theorem recordsUnique {C G : List (Fin q)} {f g : Assignment q n h}
    (a : Records f C G) (b : Records g C G) : f = g := by
  ext i : 1
  cases i with
  | inl j => exact sameFn (a.1.trans b.1.symm) j
  | inr j => exact sameFn (a.2.trans b.2.symm) j

theorem recordLists (k : Fin 3) (a : Bucket q) (r : Ticket) (C G : List (Fin q))
    (nc : C.Nodup) (ng : G.Nodup) (dis : ∀ i ∈ G, i ∉ C)
    (lc : n = C.length) (lg : h = G.length) :
    ∃ f : Assignment q n h, Records f C G ∧ ∀ i,
      Sum.elim (listed k a r C n) (listed k a r G h) i = actualColumn k (a (f i)) := by
  subst n
  subst h
  refine ⟨⟨roster C G,rosterInj C G nc ng dis⟩,⟨List.ofFn_get _,List.ofFn_get _⟩,?_⟩
  have get (l : List (Fin q)) (i : Fin l.length) :
      listed k a r l l.length i = actualColumn k (a (l.get i)) := by
    unfold listed
    rw [List.getD_eq_getElem _ _ (by simpa using i.isLt),List.getElem_map]
    rfl
  rintro (i|i)
  · exact get C i
  · exact get G i

theorem guardAway (S : Source k q) {x : Desc k q} (nz : S.family.mass x a r ≠ 0) :
    ∀ i ∈ x.guardPerm.toList, i ∉ (centersAt k a r 44).toList := by
  obtain ⟨g,paid⟩ := Source.paidOrder nz
  have valid := (guardMin_card _ _ (C := (centersAt k a r 44).toList) g).1
  unfold orderMass at paid
  split at paid
  · rename_i enabled
    intro i hi
    rw [InjTuple.toList,List.mem_ofFn] at hi
    obtain ⟨j,rfl⟩ := hi
    exact (mem_filter.mp valid).2.1 _ (enabled.2 j)
  · exact (paid rfl).elim

abbrev RosterFor (q : ℕ) (u : Trace11) (o : Offsets) :=
  Assignment q (finalState u).2.2.1.val o.1.val

def colSet (S : Source k q) (c : Case) (u : Trace11) (z : Finset (Fin q) × Offsets)
    (t : Columns (finalState u).2.2.1.val z.2) (a : Bucket q) (r : Ticket) :=
  (cellMembers S c u z a r).filter (fun x => tagAt (finalState u).2.2.1.val z.2 x a r = t)

theorem recordActual (S : Source k q) {z : Finset (Fin q) × Offsets}
    {t : Columns (finalState u).2.2.1.val z.2} {x : Desc k q}
    (hx : x ∈ colSet S c u z t a r) :
    ∃ f : RosterFor q u z.2, Records f (centersAt k a r 44).toList x.guardPerm.toList ∧
      t.1 = actualColumn k r ∧ ∀ i, Sum.elim t.2.1 t.2.2 i = actualColumn k (a (f i)) := by
  obtain ⟨mem,tag⟩ := mem_filter.mp hx
  obtain ⟨hm,pair⟩ := mem_filter.mp mem
  obtain ⟨hu,nz⟩ := mem_filter.mp hm
  have lc : (finalState u).2.2.1.val = (centersAt k a r 44).toList.length := by
    rw [← (mem_filter.mp hu).2,(support_fields nz c).2.2]
    unfold finalState
    rw [(trace_vertex _ c (Fin.last 11)).2.2]
    change (centersAt k a r 44).card = (centersAt k a r 44).toList.length
    simp
  have lg : z.2.1.val = x.guardPerm.toList.length := by
    rw [← pair,InjTuple.toList,List.length_ofFn]
    rfl
  obtain ⟨f,recF,cols⟩ := recordLists k a r _ _ (nodup_toList _) x.guardPerm.nodup
    (guardAway S nz) lc lg
  subst t
  exact ⟨f,recF,rfl,cols⟩

def fixedDraw (S : Source k q) (c : Case) (u : Trace11) (z : Finset (Fin q) × Offsets)
    (t : Columns (finalState u).2.2.1.val z.2) (f : RosterFor q u z.2) : Draw q :=
  fun a r => ∑ x ∈ colSet S c u z t a r,
    if Records f (centersAt k a r 44).toList x.guardPerm.toList then preGuard S x a r else 0

theorem fixedSplit (S : Source k q) (c : Case) (u : Trace11) (z : Finset (Fin q) × Offsets)
    (t : Columns (finalState u).2.2.1.val z.2) (a : Bucket q) (r : Ticket) :
    columnDraw S c u z t a r = ∑ f, fixedDraw S c u z t f a r := by
  unfold fixedDraw
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨f,recF,_⟩ := recordActual S (c := c) (u := u) (z := z) (t := t)
    (a := a) (r := r) hx
  rw [sum_eq_single_of_mem f (mem_univ _) (fun f' _ ne =>
    if_neg fun h => ne (recordsUnique h recF)),if_pos recF]

theorem fixedPins (S : Source k q) {z : Finset (Fin q) × Offsets}
    {t : Columns (finalState u).2.2.1.val z.2} {f : RosterFor q u z.2}
    (nz : fixedDraw S c u z t f a r ≠ 0) :
    t.1 = actualColumn k r ∧ ∀ i, Sum.elim t.2.1 t.2.2 i = actualColumn k (a (f i)) := by
  obtain ⟨x,hx,term⟩ := exists_ne_zero_of_sum_ne_zero nz
  obtain ⟨f',recF,pins⟩ := recordActual S hx
  split at term
  · rename_i h
    rw [recordsUnique h recF]
    exact pins
  · exact (term rfl).elim

#print axioms rosterInj
#print axioms recordsUnique
#print axioms recordLists
#print axioms guardAway
#print axioms recordActual
#print axioms fixedSplit
#print axioms fixedPins
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
