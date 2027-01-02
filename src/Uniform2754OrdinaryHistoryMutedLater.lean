import Uniform2754OrdinaryHistoryBudget
import Uniform2754OrdinaryShiftRoster
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness
open Contacts Cover Finset Paired Paths Ordinary2754
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
section
variable {H : Type} [Fintype H] [DecidableEq H] {a : H → Path} {w : Path} {d : Fin 4}
  {r : H → Choice} {b : H → Run} {q z : ℕ}

theorem adjustedRoster (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    (e : possible a w d) (hx : ∀ i,Choice.Matches (a i) w 28 (r i))
    (prior : ∀ i,before (r i) d) (hy : ∀ i,Models (a i) w 32 (b i)) :
    (∃ s : H → ℕ, Second.need q z (28+d.val+1) 512 - (∑ i,withheld d (r i)) ≤
      ∑ i ∈ openOwners r b,s i ∧
      ∀ i,0 < s i → ∃ j,1 ≤ j ∧ j ≤ 8 ∧ ∃ x,markAt (a i) w (28+d.val) j x ∧
        x < size j ∧ s i = Wave.amount 512 10 j x - 2) ∨
    (∃ h ∈ openOwners r b,markAt (a h) w (28+d.val) 0 0 ∧ ∃ s : H → ℕ,
      256-Wave.window q z (36-(28+d.val+1)) 256-q*2 - (∑ i,withheld d (r i)) ≤
        ∑ i ∈ (openOwners r b).erase h,s i ∧
      ∀ i,0 < s i → i ≠ h ∧ ∃ j,1 ≤ j ∧ j ≤ 8 ∧ ∃ x,markAt (a i) w (28+d.val) j x ∧
        0 < x ∧ x < size j ∧ s i = Second.fee j x - 2) := by
  rcases Second.obtainRoster hq v e with ⟨s,pay,hit⟩|⟨h,root,s,pay,hit⟩
  · refine Or.inl ⟨s,availableCredit hx prior hy pay ?_,hit⟩
    intro i hi
    obtain ⟨j,_,u,x,m,bx,eq⟩ := hit i hi
    exact ⟨j,u,x,m,bx,512,eq.le⟩
  have mem := rootOpen root (hx h) (prior h) (hy h)
  have zero : s h=0 := Nat.eq_zero_of_not_pos fun t => (hit h t).1 rfl
  refine Or.inr ⟨h,mem,root,s,?_,hit⟩
  suffices g : 256-Wave.window q z (36-(28+d.val+1)) 256-q*2 - (∑ i,withheld d (r i)) ≤
      ∑ i ∈ openOwners r b,s i by
    rw [←add_sum_erase _ _ mem,zero,zero_add] at g
    exact g
  refine availableCredit hx prior hy pay ?_
  intro i hi
  obtain ⟨j,_,u,x,m,_,bx,eq⟩ := (hit i hi).2
  refine ⟨j,u,x,m,bx,768,?_⟩
  rw [eq]
  apply Nat.sub_le_sub_right
  unfold Second.fee Wave.amount
  dsimp only
  omega
end

variable {H : Type} [Fintype H] [DecidableEq H] {a : H → Path} {w : Path} {d : Fin 4}
  {r : H → Choice} {b : H → Run} {q z : ℕ}

omit [Fintype H] in
theorem findSeparate {D : Fin 4 → Prop} {d : Fin 4} (hd : D d) (ds : List (Fin 4))
    (mem : d ∈ ds) {A : Finset H} {o : Plan H} (h : requests 28 q z D ds A o) :
    ∃ B V : Finset H, ∃ t, Part 28 q z d B.card V t ∧ Disjoint B V ∧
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
        exact ⟨A,V,t,p,dis,fun j hj => ⟨fun k => disjoint_left.mp dis k hj,if_pos hj⟩⟩
      obtain ⟨B,W,u,s,sep,hit⟩ := ih m rest
      refine ⟨B,W,u,s,sep,fun j hj => ?_⟩
      obtain ⟨no,yes⟩ := hit j hj
      exact ⟨fun k => no (mem_union_left _ k),
        (if_neg (fun k => no (mem_union_right _ k))).trans yes⟩
    rw [if_neg a] at h
    exact ih ((List.mem_cons.mp mem).resolve_left (fun e => a (e ▸ hd))) h

def mutedSet (r : H → Choice) := univ.filter fun i => r i ≠ .plain ((r i).run)

def laterDue (q z : ℕ) (d : Fin 4) (r : H → Choice) :=
  demand q z 28 d 8 - Fintype.card H * (2^(d.val+1)-2) - (mutedSet r).card*2^(d.val+1)

theorem ticketBound {a : Path} {c : Choice} {t : Wide.Ticket} (e : Choice.Matches a w 28 c)
    (early : before c d) (used : c ≠ .plain .dark)
    (hit : t.keeps 28 a w) (slot : t.d=d) :
    t.credit 8 ≤ 2^(d.val+2)-2 := by
  unfold Wide.Ticket.keeps at hit
  rw [slot] at hit
  obtain ⟨x,hx,eq⟩ := hit
  obtain ⟨loc,credit⟩ := mem_filter.mp hx
  obtain ⟨l,u⟩ := mem_Icc.mp loc
  have := size_pos t.j
  have m : markAt a w (28+d.val) t.j x := by
    refine ⟨l,by omega,?_⟩
    change (frame w (28+d.val)).atSite t.j (a.site (28+d.val+1+t.j)) (1024+x)
    rw [eq]
    exact atTarget ..
  have cap := mutedCap e early used m t.small (by omega) 512
  change Wave.amount 512 10 t.j x - 2 = t.n at credit
  change t.n+2-2 ≤ _
  omega

theorem laterPayment {B V : Finset H} {t : H → Wide.Ticket}
    (p : Part 28 q z d B.card V t) (dis : Disjoint B V)
    (hx : ∀ i,Choice.Matches (a i) w 28 (r i))
    (prior : ∀ i,before (r i) d)
    (hit : ∀ i ∈ V, Models (a i) w 28 .dark ∧ (t i).keeps 28 (a i) w) :
    laterDue q z d r ≤ ∑ i ∈ V.filter (fun i => r i=.plain .dark),(t i).credit 8 := by
  let W := V.filter fun i => ¬r i=.plain .dark
  have sub : W ⊆ mutedSet r := by
    intro i hi
    obtain ⟨v,n⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem_univ _,fun eq => ?_⟩
    apply n
    refine eq.trans (congrArg Choice.plain ?_)
    by_contra ne
    obtain ⟨_,x,y⟩ := Run.span (hx i).1.1 ne
    exact Run.definite (hx i).1.1 le_rfl x (((hx i).1.2 _ (x.trans_le y)).symm.trans
      ((hit i v).1.2 _ (x.trans_le y)))
  have ub : ∑ i ∈ W,(t i).credit 8 ≤ W.card*((2^(d.val+1)-2)+2^(d.val+1)) := by
    rw [←smul_eq_mul,←sum_const]
    apply sum_le_sum
    intro i hi
    obtain ⟨v,n⟩ := mem_filter.mp hi
    exact (ticketBound (hx i) (prior i) n (hit i v).2 (p.2 i v).1).trans
      (by fin_cases d <;> decide)
  have dis' : Disjoint B W := dis.mono_right (filter_subset _ _)
  have count := card_le_univ (B ∪ W)
  rw [card_union_of_disjoint dis'] at count
  have c := Nat.mul_le_mul_right (2^(d.val+1)-2) count
  have m := Nat.mul_le_mul_right (2^(d.val+1)) (card_le_card sub)
  rw [Nat.add_mul] at c
  rw [Nat.mul_add] at ub
  have pay := p.1
  have dep : depth 28 d B.card = 8 := if_pos (by omega)
  simp only [invoice,dep] at pay
  change demand q z 28 d 8 - B.card*(2^(d.val+1)-2) ≤ ∑ i ∈ V,(t i).credit 8 at pay
  rw [← sum_filter_add_sum_filter_not V (fun i => r i=.plain .dark)] at pay
  unfold laterDue
  unfold W at ub c m
  omega
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness
