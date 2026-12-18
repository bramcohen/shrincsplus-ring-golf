import Uniform2754OrdinaryHistoryAll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
open Contacts Cover PhysicalRanks Finset Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2150000
set_option maxRecDepth 14500
variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {r : H → Choice} {b : H → Run} {m : Paired.Mask}


namespace Early
structure Menu7 (q z : ℕ) (r : H → Choice) (b : H → Run) (m : Paired.Mask) where
  choices : Finset (Plan H × ℚ)
  low : ∀ e ∈ choices, 0 ≤ e.2
  dark : ∀ e ∈ choices, ∀ j t, e.1 j = some t → r j = .plain .dark ∧ b j = .dark
  cover : ∀ A o, Roster 28 q z (fun j => j ∈ m) A o →
    (∀ j t, o j = some t → r j = .plain .dark ∧ b j = .dark) →
    1 ≤ ∑ e ∈ choices, if subplan e.1 o then e.2 else 0

def grant7 (q z : ℕ) (r : H → Choice) (b : H → Run) (m : Paired.Mask) :
    Menu7 q z r b m where
  choices := {(fun _ => none,1)}
  low := by simp
  dark := by simp
  cover := by intro _ _ _ _; simp [subplan]

def candidates7 (A B : Menu7 q z r b m) := (A.choices ×ˢ B.choices).filter agree
def mergeMenus (A B : Menu7 q z r b m) : Menu7 q z r b m where
  choices := ((candidates7 A B).image unionOf).image (pool (candidates7 A B))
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
    intro V o ho hd
    refine (one_le_mul_of_one_le_of_one_le (A.cover V o ho hd) (B.cover V o ho hd)).trans_eq ?_
    have h := aggregate (candidates7 A B) (fun i => if subplan i o then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero] at h
    rw [h,candidates7,sum_filter,sum_product]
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

omit [Fintype H] in
theorem findSlot {D : Fin 4 → Prop} {d : Fin 4} (hd : D d) (ds : List (Fin 4))
    (mem : d ∈ ds) {A : Finset H} {o : Plan H} (h : requests 28 q z D ds A o) :
    ∃ B V : Finset H, ∃ t, Part 28 q z d B.card V t ∧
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
  (univ : Finset (Fin (n+1))).inf' univ_nonempty (fun i => invoice q z 28 d i.val)
def ceilingDepth (d : Fin 4) : ℕ := if 28+d.val+1 ≤ 34 then 8 else 7

omit [DecidableEq H] in
theorem fromPart (B V : Finset H) (t : H → Wide.Ticket) (d : Fin 4)
    (p : Part 28 q z d B.card V t) :
    floorDue q z d (Fintype.card H) ≤ ∑ j ∈ V,(t j).credit (ceilingDepth d) ∧
    ∀ j ∈ V,t j ∈ catalogue d (ceilingDepth d) := by
  have l : depth 28 d B.card ≤ ceilingDepth d := by
    unfold depth ceilingDepth
    split <;> omega
  constructor
  · have h : floorDue q z d (Fintype.card H) ≤ invoice q z 28 d B.card :=
      Finset.inf'_le _ (mem_univ (⟨B.card,Nat.lt_succ_of_le (card_le_univ B)⟩ :
        Fin (Fintype.card H+1)))
    refine h.trans (p.1.trans (sum_le_sum (fun j _ => ?_)))
    exact Nat.sub_le_sub_left (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.sub_le_sub_left l 9)) _
  intro j hj
  obtain ⟨a,b,c,_⟩ := p.2 j hj
  exact listed _ _ _ a (b.trans l) c


def anySlot (q z : ℕ) (r : H → Choice) (b : H → Run) (m : Paired.Mask) (d : Fin 4)
    (bad : d ∈ m) (pos : 0 < floorDue q z d (Fintype.card H)) : Menu7 q z r b m where
  choices := offers (ceilingDepth d) (floorDue q z d (Fintype.card H)) (bothDark r b) d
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
    · rename_i h
      subst l
      have h := (mem_filter.mp hj).2
      unfold bothDark at h
      split at h
      · exact ⟨by assumption,h⟩
      contradiction
    contradiction
  cover := by
    intro A o ho hd
    obtain ⟨B,V,t,p,h⟩ := findSlot (D:=fun j => j ∈ m) bad [0,1,2,3]
      (by fin_cases d <;> simp) ho
    obtain ⟨cost,member⟩ := fromPart B V t d p
    apply fraction _ _ pos cost _ (fun j hj => (h j hj).2)
    intro j hj
    obtain ⟨a,c⟩ := hd j _ (h j hj).2
    have g : bothDark r b j = .dark := by rw [bothDark,if_pos a,c]
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,g⟩,mem_image.mpr ⟨t j,member j hj,rfl⟩⟩

def retain (q z : ℕ) (r : H → Choice) (b : H → Run) (m : Paired.Mask) :
    List (Fin 4) → Menu7 q z r b m
  | [] => grant7 q z r b m
  | d::ds =>
    if h : d ∈ m ∧ 0 < floorDue q z d (Fintype.card H) then
      mergeMenus (anySlot q z r b m d h.1 h.2) (retain q z r b m ds)
    else retain q z r b m ds
#print axioms retain
end Early
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754

namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Early
open Contacts Cover PhysicalRanks Finset Paired Paths
open scoped Classical
noncomputable section
variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {a : H → Path} {w : Path}
    {r : H → Choice} {b : H → Run} {m : Paired.Mask}

def start (q z : ℕ) (r : H → Choice) (b : H → Run) (m : Paired.Mask) :=
  if ∀ j,r j = .plain ((r j).run) then retain q z r b m [0,1,2,3]
  else grant7 q z r b m

theorem support (p : permits a w 28 q z (fun j => j ∈ m))
    (hx : ∀ j,Choice.Matches (a j) w 28 (r j))
    (hy : ∀ j,Models (a j) w 32 (b j)) :
    ∃ o : Plan H, (∀ j t,o j=some t → t.keeps 28 (a j) w) ∧
      1 ≤ ∑ f ∈ (start q z r b m).choices, if subplan f.1 o then f.2 else 0 := by
  obtain ⟨o,req,hit⟩ := p
  refine ⟨o,fun j t h => (hit j t h).2,?_⟩
  unfold start
  split
  · rename_i plain
    apply Menu7.cover _ _ o req
    intro j t ht
    obtain ⟨dark,h⟩ := hit j t ht
    refine ⟨(plain j).trans (congrArg Choice.plain ?_),quietNext (hy j) h⟩
    by_contra ne
    obtain ⟨_,x,y⟩ := Run.span (hx j).1.1 ne
    exact Run.definite (hx j).1.1 le_rfl x (((hx j).1.2 _ (x.trans_le y)).symm.trans
      (dark.2 _ (x.trans_le y)))
  simp [grant7,subplan]
#print axioms support
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Early
