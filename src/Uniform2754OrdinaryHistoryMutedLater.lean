import Uniform2754OrdinaryHistoryJoint
import Uniform2754OrdinaryShiftRoster
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 15000
section
open Contacts Cover Finset Paired Paths Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
variable {H : Type} [Fintype H] [DecidableEq H] {a w : Path} {i l j : ℕ} {x : ℤ}

theorem sameRelease (rel : Released a w (i+1) 4)
    (m : markAt a w i j x) : 8 ≤ j := by
  by_contra! lt
  obtain ⟨d,k,_,u,v⟩ := rel
  have r := origin w i
  obtain ⟨z,e,lo,hi⟩ : ∃ z : ℤ, (frame w i).atSite 0 (a.site (i+1)) z ∧
      -5 ≤ z ∧ z ≤ 5 := by
    cases b : (frame w i).reverse
    · refine ⟨1+d,?_,by omega,by omega⟩
      simp only [FrameOf.atSite,orient,b,Geometry.same,Bool.false_eq_true,↓reduceIte,size,pow_zero,one_mul] at r k ⊢
      omega
    refine ⟨1-d,?_,by omega,by omega⟩
    simp only [FrameOf.atSite,orient,b,Geometry.same,↓reduceIte,size,pow_zero,one_mul] at r k ⊢
    omega
  have y := FrameOf.advanceSite (p:=unitTape a) (a:=()) (t:=i+1) e j
  rw [Nat.zero_add] at y
  have h := size_mono (show j≤7 by omega)
  change size j ≤ 128 at h
  exact excludeMark (r:=5) (n:=0) (by change -6*1 < z;omega) (by change z < 6*1;omega)
    y ⟨x,m.1,m.2.1,m.2.2.symm⟩ (by rw [Nat.zero_add];omega)

theorem mutedAge {outer bit : Bool} {d : Fin 4} (early : i ≤ d.val)
    (e : Choice.Matches a w 28 (.muted i outer bit))
    (m : markAt a w (28+d.val) j x) : 8+i ≤ d.val+j := by
  have rel := Choice.released e (by simp [Choice.shape]) (by
    simp only [Choice.shape,Run.atSlot];split <;> decide)
  have rr : Released a w (28+i+1) 4 := by
    rw [Nat.add_assoc]
    obtain ⟨y,h,p,lo,hi⟩ := rel
    refine ⟨y,h,p,?_,?_⟩ <;> simp only [Choice.radius] at lo hi <;> split at lo <;>
      split at hi <;> omega
  rcases early.eq_or_lt with eq|lt
  · subst i
    have := sameRelease rr m
    omega
  have := (limits (i:=28+d.val) (j:=j) (x:=x) (rev:= !w.dir (28+d.val))
    (by omega) rr m).1 (by decide)
  omega

def before (r : Choice) (d : Fin 4) := ∀ i o b,r=.muted i o b → i ≤ d.val

theorem notFreeAge {r : Choice} {d : Fin 4}
    (e : Choice.Matches a w 28 r) (early : before r d) (used : r ≠ .plain .dark)
    (m : markAt a w (28+d.val) j x) (small : j ≤ 8) (nx : x < size j) : 8 ≤ d.val+j := by
  cases r with
  | muted i o b => exact (Nat.le_add_right 8 i).trans (mutedAge (early i o b rfl) e m)
  | plain r =>
    have ex : exposed a w 28 d := by
      left
      intro dark
      have ne : r ≠ .dark := fun h => used (congrArg Choice.plain h)
      obtain ⟨_,x,y⟩ := Run.span (r:=r) e.1.1 ne
      exact Run.definite (r:=r) e.1.1 le_rfl x (((e.1.2 _ (x.trans_le y)).symm.trans
        (dark.2 _ (x.trans_le y))))
    have := clash ex m nx small
    omega

theorem mutedCap {r : Choice} {d : Fin 4}
    (e : Choice.Matches a w 28 r) (early : before r d) (used : r ≠ .plain .dark)
    (m : markAt a w (28+d.val) j x) (small : j ≤ 8) (nx : x < size j) (width : ℕ) :
    Wave.amount width 10 j x - 2 ≤ 2^(d.val+2)-2 := by
  have := notFreeAge e early used m small nx
  exact Nat.sub_le_sub_right ((Wave.widthLimit _ _ _ _ (by omega : j<10)).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))) _

omit [Fintype H] [DecidableEq H] in
theorem pickedBefore {g : H → Status} {u b : ℕ} {f : Fin 4 → Bool} {d : Fin 4}
    {m : Paired.Mask} {incoming : Bool} (e : Labeling (Partial.due incoming d m) H)
    (t : Paired.Choices g u b f (Paired.role e)) (j : H) : before (Paired.picked t j) d := by
  intro i o c eq
  have h : Choice.muted i o c ∈ Paired.offers (g j) u b f (Paired.role e j) :=
    eq ▸ List.get_mem _ _
  unfold Paired.role at h
  split at h
  · rename_i x
    let l := x.choose.1
    have v : l.val.val ≤ d.val := Partial.cutoff incoming d m l.val l.property
    have k : ∀ (z y : Bool),Choice.muted i o c ∈ Choice.reserved l.val.val z y → i=l.val.val := by
      intro z y n
      unfold Choice.reserved at n
      split at n
      · simp at n;tauto
      obtain ⟨r,_,a⟩ := List.mem_map.mp n
      split at a
      · cases a; rfl
      contradiction
    change Choice.muted i o c ∈ Paired.offers (g j) u b f (some (l.val,x.choose.2)) at h
    simp only [Paired.offers] at h
    split at h
    · contradiction
    rw [k _ _ h]
    exact v
  simp [Paired.offers] at h

#print axioms pickedBefore
#print axioms mutedCap
end

section
open Contacts Cover Finset Paired Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
variable {H : Type} [Fintype H] [DecidableEq H] {a : H → Path} {w : Path} {d : Fin 4}
  {r : H → Choice} {b : H → Run} {s : H → ℕ} {K : ℕ}

def withheld (d : Fin 4) : Choice → ℕ
  | .plain .dark => 0
  | .plain _ => 2^(d.val+1)-2
  | .muted .. => 2^(d.val+2)-2

def openOwners (r : H → Choice) (b : H → Run) :=
  univ.filter fun i => r i=.plain .dark ∧ b i=.dark

theorem idleNext {a : Path} {b : Run} {j : ℕ} {x : ℤ}
    (h : markAt a w (28+d.val) j x) (l : j ≤ 8) (u : x < size j)
    (m : Models a w 32 b) : b=.dark := by
  by_contra ne
  obtain ⟨_,lo,hi⟩ := Run.span m.1 ne
  exact Run.definite m.1 le_rfl lo (((m.2 _ (lo.trans_le hi)).symm).trans
    (afterSilent h l u (by omega : 28+d.val<32+b.first) (by omega)))

omit [DecidableEq H] in
theorem rootOpen {i : H} (h : markAt (a i) w (28+d.val) 0 0)
    (e : Choice.Matches (a i) w 28 (r i)) (early : before (r i) d)
    (m : Models (a i) w 32 (b i)) : i ∈ openOwners r b := by
  refine mem_filter.mpr ⟨mem_univ _,?_,idleNext h (by decide) (by decide) m⟩
  by_contra bad
  have := notFreeAge e early bad h (by decide) (by decide)
  omega

omit [DecidableEq H] in
theorem costLimit {i : H} {j : ℕ} {x : ℤ} (e : Choice.Matches (a i) w 28 (r i))
    (early : before (r i) d) (m : Models (a i) w 32 (b i)) (unavailable : i ∉ openOwners r b)
    (l : j ≤ 8) (h : markAt (a i) w (28+d.val) j x) (u : x < size j) (width : ℕ) :
    Wave.amount width 10 j x - 2 ≤ withheld d (r i) := by
  have used : r i ≠ .plain .dark := fun p =>
    unavailable (mem_filter.mpr ⟨mem_univ _,p,idleNext h l u m⟩)
  have upper := mutedCap e early used h l u width
  cases c : r i with
  | muted => exact upper
  | plain z =>
    rw [c] at e used
    have ne : z ≠ .dark := fun t => used (congrArg Choice.plain t)
    have ex : exposed (a i) w 28 d := by
      left
      intro dark
      obtain ⟨_,lo,hi⟩ := Run.span (r:=z) e.1.1 ne
      exact Run.definite (r:=z) e.1.1 le_rfl lo (((e.1.2 _ (lo.trans_le hi)).symm.trans
        (dark.2 _ (lo.trans_le hi))))
    have := clash ex h u l
    have eq : withheld d (.plain z) = 2^(d.val+1)-2 := by cases z <;> first | rfl | contradiction
    rw [eq]
    exact Nat.sub_le_sub_right ((Wave.widthLimit _ _ _ _ (by omega : j<10)).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))) _

theorem availableCredit (e : ∀ i,Choice.Matches (a i) w 28 (r i))
    (early : ∀ i,before (r i) d) (m : ∀ i,Models (a i) w 32 (b i))
    (paid : K ≤ ∑ i,s i)
    (hits : ∀ i, 0<s i → ∃ j ≤ 8,∃ x,markAt (a i) w (28+d.val) j x ∧
      x < size j ∧ ∃ width,s i ≤ Wave.amount width 10 j x-2) :
    K - (∑ i,withheld d (r i)) ≤ ∑ i ∈ openOwners r b,s i := by
  have h : K ≤ ∑ i,((if i ∈ openOwners r b then s i else 0)+withheld d (r i)) := by
    refine paid.trans (sum_le_sum (fun i _ => ?_))
    split
    · exact Nat.le_add_right _ _
    rename_i bad
    rw [zero_add]
    by_cases p : 0<s i
    · obtain ⟨j,l,x,h,u,t,v⟩ := hits i p
      exact v.trans (costLimit (e i) (early i) (m i) bad l h u t)
    omega
  rw [sum_add_distrib,←sum_filter,filter_mem_eq_inter,univ_inter] at h
  omega

#print axioms rootOpen
#print axioms availableCredit
end

open Contacts Cover Finset Paired Paths Ordinary2754
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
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
