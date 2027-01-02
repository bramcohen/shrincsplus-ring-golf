import Uniform2752InteriorJointPinned

/-! JointRoster2752. At fixed labels the guard order is unique. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts PhysicalRanks
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch InteriorFoldRecur Sites
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 26000
variable {k : Fin 3} {q : ℕ}

abbrev GuardTuple (q : ℕ) := InjTuple 4 (Fin q)

def tagGuard (k : Fin 3) (n : ℕ) (o : Offsets) (a : Bucket q) (r : Ticket)
    (b : GuardTuple q) : Columns n o :=
  (actualColumn k r,listed k a r (centersAt k a r 44).toList n,
    listed k a r b.toList o.1.val)

def rosterOK (k : Fin 3) (u : Trace11) (z : Finset (Fin q) × Offsets)
    (t : Columns (finalState u).2.2.1.val z.2) (f : RosterFor q u z.2)
    (a : Bucket q) (r : Ticket) (b : GuardTuple q) : Prop :=
  offsetWord (offsets k a r) b = z.2 ∧ tagGuard k (finalState u).2.2.1.val z.2 a r b = t ∧
    Records f (centersAt k a r 44).toList b.toList

theorem tupleListInj {b b' : GuardTuple q} (e : b.toList = b'.toList) : b = b' := by
  obtain ⟨i,x⟩ := b
  obtain ⟨j,y⟩ := b'
  have h : i = j := Fin.ext (by simpa [InjTuple.toList] using congrArg List.length e)
  subst j
  have hxy : List.ofFn x.1 = List.ofFn y.1 := e
  have xy : x = y := by
    refine Subtype.ext (funext fun a => ?_)
    have he := congrArg (fun l : List (Fin q) => l[a.val]?) hxy
    simp only [List.getElem?_eq_getElem (by simpa using a.isLt),
      List.getElem?_eq_getElem (by simpa using a.isLt),List.getElem_ofFn] at he
    exact Option.some.inj he
  rw [xy]

theorem rosterUnique {u : Trace11} {z : Finset (Fin q) × Offsets}
    {t : Columns (finalState u).2.2.1.val z.2} {f : RosterFor q u z.2}
    {a : Bucket q} {r : Ticket} {b b' : GuardTuple q}
    (h : rosterOK k u z t f a r b) (h' : rosterOK k u z t f a r b') : b = b' :=
  tupleListInj (h.2.2.2.symm.trans h'.2.2.2)

def rosterTest (c : Case) (u : Trace11) (z : Finset (Fin q) × Offsets)
    (t : Columns (finalState u).2.2.1.val z.2) (f : RosterFor q u z.2)
    (a : Bucket q) (r : Ticket) (x : Desc k q) : Prop :=
  admitted c u z (offsets k a r) x ∧ tagAt (finalState u).2.2.1.val z.2 x a r = t ∧
    Records f (centersAt k a r 44).toList x.guardPerm.toList

theorem fixedExpand (S : Source k q) (c : Case) (u : Trace11)
    (z : Finset (Fin q) × Offsets) (t : Columns (finalState u).2.2.1.val z.2)
    (f : RosterFor q u z.2) (a : Bucket q) (r : Ticket) :
    fixedDraw S c u z t f a r =
      (∑ x, if rosterTest c u z t f a r x then S.family.mass x a r else 0) *
        (z.2.1.val.factorial : ℚ) := by
  unfold fixedDraw
  rw [← sum_filter,← sum_filter,sum_mul]
  let T := (colSet S c u z t a r).filter fun x =>
    Records f (centersAt k a r 44).toList x.guardPerm.toList
  calc
    _ = ∑ x ∈ T, S.family.mass x a r * (z.2.1.val.factorial : ℚ) := by
      refine sum_congr rfl fun x hx => ?_
      obtain ⟨cell,_⟩ := mem_filter.mp (mem_filter.mp hx).1
      obtain ⟨hm,pair⟩ := mem_filter.mp cell
      rw [orderFactor S (mem_filter.mp hm).2,← pair]
      exact (div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).symm
    _ = _ := by
      apply sum_subset
      · intro x hx
        obtain ⟨col,recF⟩ := mem_filter.mp hx
        obtain ⟨cell,tag⟩ := mem_filter.mp col
        obtain ⟨hm,pair⟩ := mem_filter.mp cell
        obtain ⟨hk,ht⟩ := mem_filter.mp (mem_filter.mp hm).1
        exact mem_filter.mpr ⟨mem_univ _,⟨(mem_filter.mp hk).2,ht,pair⟩,tag,recF⟩
      · intro x hx miss
        obtain ⟨⟨hk,ht,hp⟩,tag,recF⟩ := (mem_filter.mp hx).2
        have zero : S.family.mass x a r = 0 := by
          by_contra nz
          have hm : x ∈ members S.family c u :=
            mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hk⟩,ht⟩
          exact miss (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
            ⟨mem_filter.mpr ⟨hm,nz⟩,hp⟩,tag⟩,recF⟩)
        rw [zero,zero_mul]

theorem rosterChoice (D : DrawData k q) (P : GuardTuple q → Prop)
    (arr : ∀ i, ∑ x, D.g3 i x = 1) :
    (∑ y : Choice q, if P y.2.2.2 then D.weight y else 0) =
      (∑ x, D.g1 x) * (∏ i, ∑ x, D.g2 i x) * (∑ b, if P b then D.g4 b else 0) := by
  let O := fun b : Fin 44 → OrdTerm => ∏ i, D.g2 i (b i)
  let A := fun e : Fin 44 → InjTuple 14 (Fin q) => ∏ i, D.g3 i (e i)
  have ha : ∑ e, A e = 1 := by
    unfold A
    rw [← Fintype.prod_sum]
    simp [arr]
  have ho : ∑ b, O b = ∏ i, ∑ x, D.g2 i x := by
    unfold O
    rw [Fintype.prod_sum]
  calc
    _ = ∑ s, ∑ b, ∑ e, ∑ g, D.g1 s * O b * A e *
        (if P g then D.g4 g else 0) := by
      simp only [Choice,Fintype.sum_prod_type,DrawData.weight,O,A,mul_ite,mul_zero]
    _ = _ := by
      simp only [← Finset.mul_sum,← Finset.sum_mul,ha,ho,mul_one]

def rosterHit (S : Source k q) (u : Trace11) (z : Finset (Fin q) × Offsets)
    (t : Columns (finalState u).2.2.1.val z.2) (f : RosterFor q u z.2)
    (a : Bucket q) (r : Ticket) : Prop :=
  ∃ b, rosterOK k u z t f a r b ∧ (S.family.data a r).g4 b ≠ 0

theorem rosterFee (S : Source k q) (u : Trace11) (z : Finset (Fin q) × Offsets)
    (t : Columns (finalState u).2.2.1.val z.2) (f : RosterFor q u z.2)
    (a : Bucket q) (r : Ticket) :
    (∑ b, if rosterOK k u z t f a r b then (S.family.data a r).g4 b else 0) *
      (z.2.1.val.factorial : ℚ) = if rosterHit S u z t f a r then 1 else 0 := by
  by_cases h : rosterHit S u z t f a r
  · rw [if_pos h]
    obtain ⟨b,hb,nz⟩ := h
    rw [sum_eq_single_of_mem b (mem_univ _) (fun y _ ne =>
      if_neg fun hy => ne (rosterUnique hy hb)),if_pos hb]
    have len : z.2.1.val = b.1.val := congrArg (fun o : Offsets => o.1.val) hb.1.symm
    let E := guardMin (Event.terminal k ∘ a) (Event.terminal k r) (centersAt k a r 44).toList
    change orderMass E b ≠ 0 at nz
    change orderMass E b * _ = _
    unfold orderMass at nz ⊢
    split at nz
    · rename_i good
      rw [if_pos good,len,good.1,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr
        (Nat.factorial_ne_zero _))]
    · exact (nz rfl).elim
  · rw [if_neg h,sum_eq_zero,mul_zero]
    intro b _
    split
    · rename_i ok
      exact of_not_not fun nz => h ⟨b,ok,nz⟩
    · rfl

def plainBill (d : Recipe k q) (a : Bucket q) (r : Ticket) :=
  firstBill d a * ∏ i : Fin 44, slotBill (Event.tapes k a) (Event.path k r)
    (Event.digits ∘ a) (Event.digits r) (d.slot i) i.val

theorem plainExact (S : Source k q) (a : Bucket q) (r : Ticket) (event : S.family.E a r) :
    (∑ x, (S.family.data a r).g1 x) * (∏ i, ∑ x, (S.family.data a r).g2 i x) =
      plainBill (S.get a r) a r := by
  have facts := S.facts a r event.1 event.2
  refine congrArg₂ (· * ·) (firstExact (S.get a r) a r facts.first) ?_
  exact prod_congr rfl fun i _ => slotExact (Event.tapes k a) (Event.path k r)
    (Event.digits ∘ a) (Event.digits r) ((S.get a r).slot i) i.val i.isLt (facts.slots i).bit

def rosterBill (S : Source k q) (c : Case) (u : Trace11)
    (z : Finset (Fin q) × Offsets) (t : Columns (finalState u).2.2.1.val z.2)
    (f : RosterFor q u z.2) (a : Bucket q) (r : Ticket) :=
  if matchBase S c u z a r ∧ rosterHit S u z t f a r then plainBill (S.get a r) a r else 0

theorem fixedProjected (S : Source k q) (c : Case) (u : Trace11)
    (z : Finset (Fin q) × Offsets) (t : Columns (finalState u).2.2.1.val z.2)
    (f : RosterFor q u z.2) (a : Bucket q) (r : Ticket) :
    fixedDraw S c u z t f a r = rosterBill S c u z t f a r := by
  rw [fixedExpand]
  by_cases event : S.family.E a r
  · let D := S.family.data a r
    simp only [Family.mass,if_pos event]
    rw [sumFills]
    have eq (y : Choice q) :
        rosterTest c u z t f a r (fill D.base D.wit y) ↔
          matchBase S c u z a r ∧ rosterOK k u z t f a r y.2.2.2 := by
      unfold rosterTest admitted
      rw [trace_fill]
      change ((descKey D.base).Matches selected k q c ∧ trace c D.base = u ∧
        (D.base.initCenters,offsetWord (offsets k a r) y.2.2.2) = z) ∧
          tagGuard k (finalState u).2.2.1.val z.2 a r y.2.2.2 = t ∧
          Records f (centersAt k a r 44).toList y.2.2.2.toList ↔ _
      rw [Prod.ext_iff]
      simp only [matchBase,rosterOK,event,true_and,D,and_assoc]
    by_cases h : matchBase S c u z a r
    · simp only [eq,h,true_and,rosterBill]
      rw [rosterChoice _ _ (arrivalExact S a r event),plainExact S a r event,
        mul_assoc _ (∑ b, if rosterOK k u z t f a r b then D.g4 b else 0),rosterFee]
      split <;> simp
    · simp [eq,h,rosterBill]
  · simp [rosterBill,matchBase,Family.mass,event]

#print axioms tupleListInj
#print axioms rosterUnique
#print axioms fixedExpand
#print axioms rosterChoice
#print axioms rosterFee
#print axioms plainExact
#print axioms fixedProjected
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
