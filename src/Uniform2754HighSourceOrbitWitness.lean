import Uniform2754HighSourceOrbitLateBook
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Twin
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000
section
abbrev OrderTag (n m : ℕ) := Finset (Fin n) × Fin m.factorial
abbrev Voucher (n m : ℕ) := OrderTag n m ⊕ OrderTag n m ⊕ (Fin m × OrderTag n (m-1))
variable {n m : ℕ} (k : Fin 3) (y : Ticket)
def credit (c : ℕ) (v : Permit k y n m) (b : Bucket n) (F : OrderTag n m → ℚ) (u : OrderTag n m) :=
  if u.1∈((survivors (survivor k y) b)ᶜ).powersetCard m then
    Masks.ind ((survivors (survivor k y) b).card=c)* (F u *
      ∏ j ∈ u.1,Masks.ind ((v.plan u.1 u.2 j).hit k (b j)))
  else 0

theorem creditSum (c : ℕ) (v : Permit k y n m) (b : Bucket n) (F : OrderTag n m → ℚ) :
    (∑ u,credit k y c v b F u) =
    Masks.ind ((survivors (survivor k y) b).card=c)*
      ∑ T ∈ ((survivors (survivor k y) b)ᶜ).powersetCard m,
        ∑ l : Fin m.factorial,F (T,l)* ∏ j ∈ T,Masks.ind ((v.plan T l j).hit k (b j)) := by
  rw [Fintype.sum_prod_type,mul_sum]
  let D := ((survivors (survivor k y) b)ᶜ).powersetCard m
  rw [←sum_subset (subset_univ D) (f:=fun T => ∑ l,credit k y c v b F (T,l))
    (by intro T _ h;unfold D at h;simp [credit,h])]
  apply sum_congr rfl
  intro T h
  unfold D at h
  simp only [credit,h,if_true,mul_sum]

theorem flatCredit (c : ℕ) (v : Permit k y n m) (b : Bucket n) (w : ℚ) :
    (∑ u,credit k y c v b (fun _ => w) u)=routeCost k y c m v.plan b*w := by
  rw [creditSum,routeCost]
  simp only [←mul_sum]
  ring

variable (p : Ticket → Path) (c : ℕ) (v : Allocation k y n m) (b : Bucket n) (z : Ticket)
def stamp : Voucher n m → ℚ
  | .inl u => credit k y (c-1) v.same b
      (fun _ => Masks.ind (0<c)*Masks.ind (Twin.centered p (Event.path k y) z)) u
  | .inr (.inl u) => credit k y c v.absent b
      (fun _ => Masks.ind (¬Twin.centered p (Event.path k y) z)) u
  | .inr (.inr (j,u)) => credit k y c (v.used j) b
      (fun r => Masks.ind (¬Twin.centered p (Event.path k y) z ∧
        (p z).site (v.seat j r.1 r.2).val.t=(v.seat j r.1 r.2).val.u)) u

theorem stampSum : (∑ u,stamp k y p c v b z u)=admission k y p c v b z := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [stamp]
  rw [flatCredit,flatCredit,Fintype.sum_prod_type]
  simp only [creditSum,admission,occupied]
  ring

theorem stampPos (u : Voucher n m) : 0 ≤ stamp k y p c v b z u := by
  rcases u with u|u|⟨j,u⟩ <;> simp only [stamp,credit] <;> split
  all_goals first | exact le_rfl | apply mul_nonneg (indPos _);apply mul_nonneg
  all_goals first | exact indPos _ | exact mul_nonneg (indPos _) (indPos _) |
    exact prod_nonneg fun _ _ => indPos _
#print axioms stampSum
#print axioms stampPos
end

section
variable {n m : ℕ} (k : Fin 3) (y : Ticket)
    (p : Ticket → Path) (c : ℕ) (v : Allocation k y n m)

private theorem collectLines {I A : Type} [Fintype I] [Fintype A] [DecidableEq A] (P : I → Prop)
    (code : I → A) (amount : A → ℚ)
    (nn : ∀ a,0≤amount a) (ok : ∀ i,P i → 1≤amount (code i))
    (uniq : ∀ i,P i → ∀ j,P j → code i=code j → i=j) :
    ∑ i,Masks.ind (P i) ≤ ∑ a,amount a := by
  let S := univ.filter P
  have h : Set.InjOn code S := by
    intro i hi j hj
    exact uniq i (mem_filter.mp hi).2 j (mem_filter.mp hj).2
  have t := sum_le_sum_of_subset_of_nonneg (subset_univ (S.image code))
    (f:=amount) (fun a _ _ => nn a)
  rw [sum_image h] at t
  have eq : ∑ i,Masks.ind (P i)=∑ _ ∈ S,(1:ℚ) := by simp [Masks.ind,S]
  rw [eq]
  exact le_trans (sum_le_sum fun i hi => ok i (mem_filter.mp hi).2) t

variable (u : Joint.Query) (a d : ℕ) (S : Split n u a d)
def includesLine (q : Labels n → Ticket) (j : Fin S.count) :=
   ∀ l,(S.lines j).H l (q l)

theorem separate (D : Finset (Bucket n)) (q : Labels n → Ticket)
    (code : Fin S.count → Voucher n m)
    (inside : ∀ j,includesLine u a d S q j → (pairDraw n q).1∈D)
    (valid : ∀ j,includesLine u a d S q j →
       1 ≤ stamp k y p c v (pairDraw n q).1 (pairDraw n q).2 (code j))
    (uniq : ∀ j,includesLine u a d S q j → ∀ l,includesLine u a d S q l →
      code j=code l → j=l) :
    beforeLate u a d S q ≤ onSection D (admission k y p c v) q := by
  have e (j : Fin S.count) :
      poolMask (S.lines j).H q = Masks.ind (includesLine u a d S q j) := by
    by_cases h : includesLine u a d S q j
    · rw [show Masks.ind (includesLine u a d S q j)=1 by simp [Masks.ind,h]]
      exact prod_eq_one (fun l _ => by simp [Masks.ind,h l])
    rw [show Masks.ind (includesLine u a d S q j)=0 by simp [Masks.ind,h]]
    unfold includesLine at h
    push Not at h
    obtain ⟨l,nl⟩ := h
    exact prod_eq_zero (mem_univ l) (by simp [Masks.ind,nl])
  unfold beforeLate onSection
  simp_rw [e]
  split
  · rw [←stampSum]
    exact collectLines _ code _ (stampPos _ _ _ _ _ _ _) valid uniq
  next h =>
    exact le_of_eq (sum_eq_zero fun j _ => by
      simp [Masks.ind,show ¬includesLine u a d S q j from fun z => h (inside j z)])
#print axioms separate
end

variable {n : ℕ} (k : Fin 3) (i : ℕ) (y : Ticket) (hn : 3≤n) (hi : i<44)
    {J : Type} [Fintype J] (W : J → LateBook k i y n) (early : i<8)

def witness := ∀ x s b v z,0 < detached k i hn hi y s (fixedCut k i hi y s) x b v z →
  ∃ (j : J) (a d : ℕ),a+d≤(W j).u.total ∧
    ∃ o : Owners (tight s (firstFrame k y i) k (i+1)) (W j).u.lag,
      contacts o x ∧ supplied o ((W j).C a d s (layout o.labels))
        (signedRoutes k i y hi (W j) x v z a d s (layout o.labels)) (orbitLeftover b) 1

theorem fromWitness (live : witness k i y hn hi W) : lateSupply k i y hn hi W early := by
  intro x s b v z h
  obtain ⟨j,a,d,r,o,c,p⟩ := live x s b v z h
  let e := layout o.labels
  let costs : J → Parts := fun l A D E => Masks.ind (l=j ∧ A=a ∧ D=d ∧ E=e)
  refine ⟨costs,?_,?_⟩
  · have upper : detached k i hn hi y s (fixedCut k i hi y s) x b v z ≤ 1 := by
      unfold detached Masks.ind
      dsimp only
      split_ifs <;> norm_num
    refine upper.trans ?_
    unfold partialSum
    refine le_trans ?_ (single_le_sum (fun l _ => sum_nonneg fun A _ =>
      sum_nonneg fun D _ => sum_nonneg fun E _ => indPos _) (mem_univ j))
    refine le_trans ?_ (single_le_sum (fun A _ => sum_nonneg fun D _ =>
      sum_nonneg fun E _ => indPos _) (mem_range.mpr (by omega : a<(W j).u.total+1)))
    refine le_trans ?_ (single_le_sum (fun D _ => sum_nonneg fun E _ =>
      indPos _) (mem_range.mpr (by omega : d<(W j).u.total-a+1)))
    refine le_trans ?_ (single_le_sum (fun E _ => indPos _)
      (List.mem_toFinset.mpr (arrange o.labels).1))
    simp [costs,Masks.ind,e]
  intro l A D _ E _ pos
  have eq : l=j ∧ A=a ∧ D=d ∧ E=e := by
    by_contra m
    simp [costs,Masks.ind,m] at pos
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  refine ⟨o,rfl,c,?_⟩
  simpa only [costs,Masks.ind,if_true,and_self] using p
#print axioms fromWitness
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
