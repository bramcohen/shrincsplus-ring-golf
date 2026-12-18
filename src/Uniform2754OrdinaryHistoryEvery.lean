import Uniform2754OrdinaryHistoryMerge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
open Contacts Cover PhysicalRanks Finset Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2150000
set_option maxRecDepth 14500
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

#print axioms retain
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
