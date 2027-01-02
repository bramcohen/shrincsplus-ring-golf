import Uniform2752InteriorJointScalar

/-! JointMarginal2752. Sum away all arrival permutations on the actual event. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch InteriorFoldRecur Sites
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 26000
variable {k : Fin 3} {q : ℕ}

theorem orderExact {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}
    (E : Finset α) (hE : E.card ≤ n) :
    ∑ x : InjTuple n α, orderMass E x = 1 := by
  let emb : (Fin E.card ≃ E) → InjTuple n α := fun e =>
    ⟨⟨E.card,by omega⟩,⟨fun i => (e i).1,fun _ _ h => e.injective (Subtype.ext h)⟩⟩
  have inj : Function.Injective emb := by
    intro e e' h
    simp only [emb,Sigma.mk.injEq,heq_eq_eq,true_and] at h
    refine Equiv.ext fun i => Subtype.ext ?_
    simpa using congrArg (fun f => f.1 i) h
  have cover (x : InjTuple n α) (nz : orderMass E x ≠ 0) : x ∈ univ.image emb := by
    rcases x with ⟨⟨j,hj⟩,p⟩
    unfold orderMass at nz
    split at nz
    · rename_i test
      obtain ⟨len,mem⟩ := test
      change j = E.card at len
      subst j
      let lift : Fin E.card → E := fun i => ⟨p.1 i,mem i⟩
      have bij : Function.Bijective lift :=
        (Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun _ _ eq => p.2 (congrArg Subtype.val eq),by simp⟩
      exact mem_image.mpr ⟨Equiv.ofBijective lift bij,mem_univ _,rfl⟩
    · exact (nz rfl).elim
  have val (e : Fin E.card ≃ E) : orderMass E (emb e) = 1 / (E.card.factorial : ℚ) := by
    unfold orderMass
    rw [if_pos ⟨rfl,fun i => (e i).2⟩]
  have card : Fintype.card (Fin E.card ≃ E) = E.card.factorial := by
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp)),Fintype.card_fin]
  have pos : (0 : ℚ) < E.card.factorial := by exact_mod_cast Nat.factorial_pos E.card
  calc
    _ = ∑ x ∈ univ.image emb, orderMass E x := by
      symm
      exact sum_subset (subset_univ _) fun x _ miss => by
        by_contra nz
        exact miss (cover x nz)
    _ = ∑ e : Fin E.card ≃ E, orderMass E (emb e) := sum_image inj.injOn
    _ = 1 := by
      simp only [val,sum_const,card_univ,card,nsmul_eq_mul]
      field_simp

theorem arrivalExact (S : Source k q) (a : Bucket q) (r : Ticket)
    (event : S.family.E a r) (i : Fin 44) : ∑ x, (S.family.data a r).g3 i x = 1 :=
  orderExact (n := 14) _ (extra_limit event.2 i ((S.get a r).removeAt i))

def offsetWord (p : Fin q → Fin 6) (g : InjTuple 4 (Fin q)) : Offsets :=
  ⟨g.1,fun i => p (g.2.1 i)⟩

def guardPiece (D : DrawData k q) (p : Fin q → Fin 6) (o : Offsets) :=
  ∑ x, if offsetWord p x = o then D.g4 x else 0

def matchBase (S : Source k q) (c : Case) (u : Trace11)
    (z : Finset (Fin q) × Offsets) (a : Bucket q) (r : Ticket) :=
  let y := (S.family.data a r).base
  S.family.E a r ∧ (descKey y).Matches selected k q c ∧ trace c y = u ∧ y.initCenters = z.1

theorem choiceSum (D : DrawData k q) (p : Fin q → Fin 6) (o : Offsets)
    (arr : ∀ i, ∑ x, D.g3 i x = 1) :
    (∑ y : Choice q, if offsetWord p y.2.2.2 = o then D.weight y else 0) =
      (∑ x, D.g1 x) * (∏ i, ∑ x, D.g2 i x) * guardPiece D p o := by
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
        (if offsetWord p g = o then D.g4 g else 0) := by
      simp only [Choice,Fintype.sum_prod_type,DrawData.weight,O,A,mul_ite,mul_zero]
    _ = _ := by
      unfold guardPiece
      simp only [← Finset.mul_sum,← Finset.sum_mul,ha,ho,mul_one]

def admitted (c : Case) (u : Trace11) (z : Finset (Fin q) × Offsets)
    (p : Fin q → Fin 6) (x : Desc k q) : Prop :=
  (descKey x).Matches selected k q c ∧ trace c x = u ∧ (x.initCenters,offsetWord p x.guardPerm) = z

theorem dropFilter (S : Source k q) (c : Case) (u : Trace11)
    (z : Finset (Fin q) × Offsets) (a : Bucket q) (r : Ticket) :
    pairDraw S.family c u z a r =
      ∑ x, if admitted c u z (offsets k a r) x then S.family.mass x a r else 0 := by
  let T := ((members S.family c u).filter fun x => S.family.mass x a r ≠ 0).filter
    fun x => pairOf (offsets k a r) x a r = z
  change (∑ x ∈ T, S.family.mass x a r) = _
  rw [← Finset.sum_filter]
  apply sum_subset
  · intro x hx
    obtain ⟨hm,hp⟩ := mem_filter.mp hx
    obtain ⟨hu,_⟩ := mem_filter.mp hm
    obtain ⟨hk,ht⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2,ht,hp⟩
  · intro x hx miss
    obtain ⟨hk,ht,hp⟩ := (mem_filter.mp hx).2
    by_contra nz
    have hm : x ∈ members S.family c u :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hk⟩,ht⟩
    exact miss (mem_filter.mpr ⟨mem_filter.mpr ⟨hm,nz⟩,hp⟩)

theorem sumFills (D : DrawData k q) (P : Desc k q → Prop) :
    (∑ x, if P x then D.mass x else 0) =
    ∑ y, if P (fill D.base D.wit y) then D.weight y else 0 := by
  calc
    _ = ∑ x, ∑ y, if fill D.base D.wit y = x then
        (if P x then D.weight y else 0) else 0 := by
      refine sum_congr rfl fun x _ => ?_
      by_cases h : P x <;> simp [h,DrawData.mass]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_eq_single_of_mem (fill D.base D.wit y) (mem_univ _)
        (fun x _ ne => if_neg (Ne.symm ne)),if_pos rfl]

theorem pairMarginal (S : Source k q) (c : Case) (u : Trace11)
    (z : Finset (Fin q) × Offsets) (a : Bucket q) (r : Ticket) :
    pairDraw S.family c u z a r =
      if matchBase S c u z a r then
        (∑ x, (S.family.data a r).g1 x) *
        (∏ i, ∑ x, (S.family.data a r).g2 i x) *
        guardPiece (S.family.data a r) (offsets k a r) z.2
      else 0 := by
  rw [dropFilter]
  by_cases event : S.family.E a r
  · let D := S.family.data a r
    simp only [Family.mass,if_pos event]
    rw [sumFills,← choiceSum _ _ _ (arrivalExact S a r event)]
    have eq (y : Choice q) :
        admitted c u z (offsets k a r) (fill D.base D.wit y) ↔
          matchBase S c u z a r ∧ offsetWord (offsets k a r) y.2.2.2 = z.2 := by
      unfold admitted
      rw [trace_fill]
      change ((descKey D.base).Matches selected k q c ∧ trace c D.base = u ∧
        (D.base.initCenters,offsetWord (offsets k a r) y.2.2.2) = z) ↔ _
      rw [Prod.ext_iff]
      simp only [matchBase,event,true_and,D,and_assoc]
    by_cases h : matchBase S c u z a r
    · rw [if_pos h]
      refine sum_congr rfl fun y _ => ?_
      simp only [eq y,h,true_and]
    · rw [if_neg h]
      exact sum_eq_zero fun y _ => if_neg (fun hit => h ((eq y).mp hit).1)
  · simp [matchBase,Family.mass,event]

#print axioms orderExact
#print axioms arrivalExact
#print axioms choiceSum
#print axioms dropFilter
#print axioms sumFills
#print axioms pairMarginal
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
