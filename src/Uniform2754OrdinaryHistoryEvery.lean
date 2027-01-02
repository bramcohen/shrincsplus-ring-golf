import Uniform2754OrdinaryHistorySlot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
open Contacts Cover PhysicalRanks Finset Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2150000
set_option maxRecDepth 14500

section
set_option maxHeartbeats 2100000
set_option maxRecDepth 15000
variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {r : H → Run} {x : Row H 8}

abbrev Duo (H : Type) := (Plan H × ℚ) × (Plan H × ℚ)

def unionOf (v : Duo H) : Plan H := fun j =>
  match v.1.1 j with
  | some t => some t
  | none => v.2.1 j

def agree (v : Duo H) := subplan v.2.1 (unionOf v)
def payOf (v : Duo H) := v.1.2 * v.2.2

omit [Fintype H] [DecidableEq H] in
theorem meetOf (v : Duo H) (o : Plan H) :
    subplan v.1.1 o ∧ subplan v.2.1 o ↔ agree v ∧ subplan (unionOf v) o := by
  constructor
  · rintro ⟨a,b⟩
    constructor
    · intro j t h
      unfold unionOf
      split
      · rename_i t' ht
        exact (a j t' ht).symm.trans (b j t h)
      exact h
    intro j t h
    unfold unionOf at h
    split at h
    · rename_i t' ht
      exact (a j t' ht).trans h
    exact b j t h
  rintro ⟨a,b⟩
  exact ⟨fun j t h => b j t (by simp [unionOf,h]),fun j t h => b j t (a j t h)⟩

def duos (A B : Menu q z r x) := (A.choices ×ˢ B.choices).filter agree
def pool (s : Finset (Duo H)) (o : Plan H) : Plan H × ℚ :=
  (o,∑ v ∈ s.filter (fun v => unionOf v = o), payOf v)

omit [DecidableEq H] in
theorem aggregate (s : Finset (Duo H)) (F : Plan H → ℚ) :
    (∑ i ∈ (s.image unionOf).image (pool s),i.2 * F i.1) =
    ∑ v ∈ s,payOf v * F (unionOf v) := by
  have inj : Function.Injective (pool s) := fun _ _ h => congrArg Prod.fst h
  rw [sum_image inj.injOn]
  conv_rhs =>
    rw [←sum_fiberwise_of_maps_to (show ∀ v ∈ s,unionOf v ∈ s.image unionOf from
      fun v hv => mem_image_of_mem unionOf hv)]
  apply sum_congr rfl
  intro i _
  simp only [pool,sum_mul]
  apply sum_congr rfl
  intro v hv
  rw [(mem_filter.mp hv).2]

def mergeMenus (A B : Menu q z r x) : Menu q z r x where
  choices := ((duos A B).image unionOf).image (pool (duos A B))
  low := by
    intro i hi
    obtain ⟨o,_,rfl⟩ := mem_image.mp hi
    apply sum_nonneg
    intro v hv
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hv).1).1
    exact mul_nonneg (A.low _ ha) (B.low _ hb)
  dark := by
    intro i hi
    obtain ⟨o,ho,rfl⟩ := mem_image.mp hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ho
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hv).1
    intro j t h
    change unionOf v j = some t at h
    unfold unionOf at h
    split at h
    · rename_i y hy
      exact A.dark _ ha j y hy
    exact B.dark _ hb j t h
  cover := by
    intro o ho
    refine (one_le_mul_of_one_le_of_one_le (A.cover o ho) (B.cover o ho)).trans_eq ?_
    have h := aggregate (duos A B) (fun i => if subplan i o then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero] at h
    rw [h,duos,sum_filter,sum_product]
    rw [sum_mul]
    simp only [mul_sum]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    have m := meetOf (a,b) o
    simp only at m
    unfold payOf
    split_ifs <;> simp_all
end

variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {r : H → Run} {x : Row H 8}

omit [Fintype H] in
theorem findSlot {D : Fin 4 → Prop} {d : Fin 4} (hd : D d) (ds : List (Fin 4))
    (mem : d ∈ ds) {A : Finset H} {o : Plan H} (h : requests 32 q z D ds A o) :
    ∃ B V : Finset H, ∃ t, Part 32 q z d B.card V t ∧
      ∀ j ∈ V,j ∉ A ∧ o j = some (t j) := by
  induction ds generalizing A o with
  | nil => simp at mem
  | cons i ds ih =>
    rw [requests] at h
    by_cases a : D i
    · rw [if_pos a] at h
      obtain ⟨V,t,b,dis,p,rest,rfl⟩ := h
      rcases List.mem_cons.mp mem with e|m
      · subst i
        exact ⟨A,V,t,p,fun j hj => ⟨fun k => disjoint_left.mp dis k hj,if_pos hj⟩⟩
      obtain ⟨B,W,u,s,hit⟩ := ih m rest
      refine ⟨B,W,u,s,fun j hj => ?_⟩
      obtain ⟨no,yes⟩ := hit j hj
      exact ⟨fun k => no (mem_union_left _ k),
        (if_neg (fun k => no (mem_union_right _ k))).trans yes⟩
    rw [if_neg a] at h
    exact ih ((List.mem_cons.mp mem).resolve_left (fun e => a (e ▸ hd))) h

/-- Every previous duty can consume owners. Minimize the invoice over
    all previous counts, then increase the credit to a common depth. -/
def floorDue (q z : ℕ) (d : Fin 4) (n : ℕ) :=
  (univ : Finset (Fin (n+1))).inf' univ_nonempty (fun i => invoice q z 32 d i.val)
def ceilingDepth (d : Fin 4) : ℕ := if 32+d.val+1 ≤ 34 then 8 else 7

omit [DecidableEq H] in
theorem fromPart (B V : Finset H) (t : H → Wide.Ticket) (d : Fin 4)
    (p : Part 32 q z d B.card V t) :
    floorDue q z d (Fintype.card H) ≤ ∑ j ∈ V,(t j).credit (ceilingDepth d) ∧
    ∀ j ∈ V,t j ∈ catalogue d (ceilingDepth d) := by
  have l : depth 32 d B.card ≤ ceilingDepth d := by
    unfold depth ceilingDepth
    split <;> omega
  constructor
  · have h : floorDue q z d (Fintype.card H) ≤ invoice q z 32 d B.card :=
      Finset.inf'_le _ (mem_univ (⟨B.card,Nat.lt_succ_of_le (card_le_univ B)⟩ :
        Fin (Fintype.card H+1)))
    refine h.trans (p.1.trans (sum_le_sum (fun j _ => ?_)))
    exact Nat.sub_le_sub_left (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.sub_le_sub_left l 9)) _
  intro j hj
  obtain ⟨a,b,c,_⟩ := p.2 j hj
  exact listed _ _ _ a (b.trans l) c

def anySlot (q z : ℕ) (r : H → Run) (x : Row H 8) (d : Fin 4)
    (bad : deficient r 8 x d) (pos : 0 < floorDue q z d (Fintype.card H)) :
    Menu q z r x where
  choices := offers (ceilingDepth d) (floorDue q z d (Fintype.card H)) r d
  low := by
    intro i hi
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hi
    obtain ⟨u,_,rfl⟩ := mem_image.mp hj
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  dark := by
    intro i hi
    obtain ⟨j,hj,ha⟩ := mem_biUnion.mp hi
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    intro l t he
    simp only [takeOne] at he
    split at he
    · rename_i h; exact h.symm ▸ (mem_filter.mp hj).2
    contradiction
  cover := by
    intro o ho
    obtain ⟨B,V,t,p,h⟩ := findSlot bad [0,1,2,3] (by fin_cases d <;> simp) ho.1
    obtain ⟨cost,member⟩ := fromPart B V t d p
    apply fraction _ _ pos cost _ (fun j hj => (h j hj).2)
    intro j hj
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,ho.2 j _ (h j hj).2⟩,
      mem_image.mpr ⟨t j,member j hj,rfl⟩⟩

def retain (q z : ℕ) (r : H → Run) (x : Row H 8) : List (Fin 4) → Menu q z r x
  | [] => grant q z r x
  | d::ds =>
    if h : deficient r 8 x d ∧ 0 < floorDue q z d (Fintype.card H) then
      mergeMenus (anySlot q z r x d h.1 h.2) (retain q z r x ds)
    else retain q z r x ds
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
