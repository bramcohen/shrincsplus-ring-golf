import Uniform2752InteriorJointPolynomial
import Uniform2752InteriorJointHistogram

/-! JointOccupied2752. Restrict each ordinary sum to occupied terms. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Contacts Contacts.Cover
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch InteriorFoldRecur Sites
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
attribute [local irreducible] lateTerms EndTree.forest EndTree.tree

abbrev GridPiece := { s : Finset GridKey // s.card ≤ 4 }

def readTerm : Fin 3 ⊕ GridPiece ⊕ LateTerm → OrdTerm
  | .inl i => if i = 0 then .unit else if i = 1 then .direct else .outer
  | .inr (.inl m) => .earlyPoly m
  | .inr (.inr m) => .lateTree m

def termEquiv : OrdTerm ≃ Fin 3 ⊕ GridPiece ⊕ LateTerm where
  toFun := OrdTerm.code
  invFun := readTerm
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with i | m | m
    · fin_cases i <;> rfl
    · rfl
    · rfl

theorem termSplit (f : OrdTerm → ℚ) :
    (∑ x, f x) = f .unit + f .direct + f .outer +
      ((∑ m : GridPiece, f (.earlyPoly m)) + ∑ m : LateTerm, f (.lateTree m)) := by
  have e : (∑ x, f x) = ∑ i, f (readTerm i) :=
    Fintype.sum_equiv termEquiv _ _ fun x => congrArg f (termEquiv.left_inv x).symm
  rw [e,Fintype.sum_sum_type,Fintype.sum_sum_type,Fin.sum_univ_three]
  rfl

theorem projectTerms {α : Type} {P : α → Prop} [Fintype {x // P x}]
    (Q : α → Prop) (T : Finset α) (f : α → ℚ)
    (mem : ∀ x, x ∈ T ↔ P x ∧ Q x) :
    (∑ x : {x // P x}, if Q x.1 then f x.1 else 0) = ∑ x ∈ T, f x := by
  rw [← sum_filter]
  refine sum_bij (fun x _ => x.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun x hx => (mem _).mpr ⟨x.property,(mem_filter.mp hx).2⟩
  · exact fun _ _ _ _ eq => Subtype.ext eq
  · intro x hx
    obtain ⟨hp,hq⟩ := (mem x).mp hx
    exact ⟨⟨x,hp⟩,mem_filter.mpr ⟨mem_univ _,hq⟩,rfl⟩

variable {q : ℕ} (p : Tapes (Fin q)) (w : Path) (u : Fin q → ℕ → ℕ) (v : ℕ → ℕ)

def liveSlot (S : SlotData) (t : ℕ) : Prop :=
  ¬ (t = S.j ∨ S.free ∨ ¬ Unres p w u v t) ∧ S.j < t ∧
    ¬ Visited p t (siteD w t) ∧ ¬ Visited p (t+1) (siteO w t)

def gridBill (S : SlotData) (t : ℕ) : ℚ :=
  if liveSlot p w u v S t ∧ t < 36 then
    ∑ m ∈ (Sieve.Later.Grid.occupied S.frame p t).powerset.filter (fun m => m.card ≤ 4),
      earlyCoeff S.K q S.left m
  else 0

def seenTree (S : SlotData) (t : ℕ) (m : EndTree.Term) : Prop :=
  ∀ a ∈ m, ∃ l, S.frame.marker p (t+2) a.1 a.2 l

def forestBill (S : SlotData) (t : ℕ) : ℚ :=
  if liveSlot p w u v S t ∧ 36 ≤ t then
    ((EndTree.forest (44-t) S.side).filter (seenTree p S t)).card
  else 0

theorem gridExact (S : SlotData) (t : ℕ) :
    (∑ m : GridPiece, slotMass p w u v S t (.earlyPoly m)) = gridBill p w u v S t := by
  unfold gridBill
  split
  · rename_i h
    obtain ⟨⟨a,b,c,d⟩,e⟩ := h
    let G := Sieve.Later.Grid.occupied S.frame p t
    have tr := projectTerms (P := fun m : Finset GridKey => m.card ≤ 4)
      (fun m => m ⊆ G) (G.powerset.filter fun m => m.card ≤ 4)
      (earlyCoeff S.K q S.left) (by intro m; rw [mem_filter,mem_powerset,and_comm])
    simpa only [slotMass,a,b,c,d,e,not_false_eq_true,true_and,G] using tr
  · rename_i h
    apply sum_eq_zero
    intro m _
    unfold slotMass
    exact if_neg fun ⟨a,b,e,c,d,_⟩ => h ⟨⟨a,b,c,d⟩,e⟩

theorem forestExact (S : SlotData) (t : ℕ) (ht : t < 44) (bit : S.side ≤ 1) :
    (∑ m : LateTerm, slotMass p w u v S t (.lateTree m)) = forestBill p w u v S t := by
  unfold forestBill
  split
  · rename_i h
    obtain ⟨⟨a,b,c,d⟩,e⟩ := h
    let F := EndTree.forest (44-t) S.side
    have tr := projectTerms (P := fun m => m ∈ lateTerms)
      (fun m => m ∈ F ∧ seenTree p S t m) (F.filter (seenTree p S t))
      (fun _ => 1) (by
        intro m
        rw [mem_filter]
        exact ⟨fun z => ⟨late_mem e ht bit z.1,z⟩,fun z => z.2⟩)
    simpa only [slotMass,a,b,c,d,e,not_false_eq_true,true_and,seenTree,F,sum_const,nsmul_eq_mul,
      mul_one] using tr
  · rename_i h
    apply sum_eq_zero
    intro m _
    unfold slotMass
    exact if_neg fun ⟨a,b,e,c,d,_⟩ => h ⟨⟨a,b,c,d⟩,e⟩

def slotBill (S : SlotData) (t : ℕ) : ℚ :=
  let f := slotMass p w u v S t
  f .unit + f .direct + f .outer + (gridBill p w u v S t + forestBill p w u v S t)

theorem slotExact (S : SlotData) (t : ℕ) (ht : t < 44) (bit : S.side ≤ 1) :
    (∑ x, slotMass p w u v S t x) = slotBill p w u v S t := by
  rw [termSplit,gridExact,forestExact _ _ _ _ _ _ ht bit]
  rfl

variable {k : Fin 3}

def occupiedBill (S : Source k q) (c : Case) (u : Trace11)
    (z : Finset (Fin q) × Offsets) (a : Bucket q) (r : Ticket) : ℚ :=
  if matchBase S c u z a r then
    firstBill (S.get a r) a *
      (∏ i : Fin 44, slotBill (Event.tapes k a) (Event.path k r)
        (Event.digits ∘ a) (Event.digits r) ((S.get a r).slot i) i.val) *
      histogram (guardMin (Event.terminal k ∘ a) (Event.terminal k r)
        (centersAt k a r 44).toList) (offsets k a r) z.2
  else 0

theorem pairOccupied (S : Source k q) (c : Case) (u : Trace11)
    (z : Finset (Fin q) × Offsets) (a : Bucket q) (r : Ticket) :
    pairDraw S.family c u z a r = occupiedBill S c u z a r := by
  rw [pairHistogram]
  unfold occupiedBill
  by_cases h : matchBase S c u z a r
  · rw [if_pos h,if_pos h]
    have ev : S.family.E a r := h.1
    have facts := S.facts a r ev.1 ev.2
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (firstExact (S.get a r) a r facts.first) ?_) rfl
    exact prod_congr rfl fun i _ => slotExact (Event.tapes k a) (Event.path k r)
      (Event.digits ∘ a) (Event.digits r) ((S.get a r).slot i) i.val i.isLt (facts.slots i).bit
  · rw [if_neg h,if_neg h]

#print axioms termSplit
#print axioms projectTerms
#print axioms gridExact
#print axioms forestExact
#print axioms slotExact
#print axioms pairOccupied
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
