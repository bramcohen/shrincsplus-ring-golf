import Uniform2754HighSourceOrbitLast
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000
section
section
open Finset
open scoped Classical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
def cone (D : ℕ) (u : ℤ) := (0 ≤ u ∧ u < D) ∨ (1024 ≤ u ∧ u ≤ 1024+D)

theorem smallGap (lo : ℤ) (N C D : ℕ)
    (sep : (D:ℤ) ≤ lo ∨ lo+N ≤ 0)
    (left : (D:ℤ) - C ≤ lo) (right : lo+N ≤ C)
    (tiny : C≤1024) {u : ℤ} (p : cone D u)
    (j : ℕ) (small : j<N) : ¬Geometry.same (lo+j) u := by
  unfold Geometry.same
  unfold cone at p
  omega

theorem interval (lo : ℤ) (N C D : ℕ) (s : ℕ) (pow : C=2^s)
    (le : N≤C) (sep : (D:ℤ) ≤ lo ∨ lo+N ≤ 0)
    (left : (D:ℤ) - C ≤ lo) (right : lo+N ≤ C) {u : ℤ} (p : cone D u) :
    ((range N).filter fun (j : ℕ) => Geometry.same (lo+j) u).card * 2048 ≤ C := by
  by_cases small : s≤10
  · have tiny : C≤1024 := pow.le.trans (Nat.pow_le_pow_right (by decide) small)
    have z : ((range N).filter fun (j : ℕ) => Geometry.same (lo+j) u)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j m
      obtain ⟨h,q⟩ := mem_filter.mp m
      exact smallGap lo N C D sep left right tiny p j (mem_range.mp h) q
    rw [z]; simp
  have d : C = 2^(s-11)*2048 := by
    rw [pow,show (2048:ℕ)=2^11 by decide,←pow_add,Nat.sub_add_cancel (by omega)]
  have b : ((range N).filter fun (j : ℕ) => Geometry.same (lo+j) u).card ≤ (range (2^(s-11))).card := by
    apply card_le_card_of_injOn (fun j => j/2048)
    · intro j m
      have h := mem_range.mp (mem_filter.mp m).1
      apply mem_range.mpr
      change j/2048 < 2^(s-11)
      omega
    intro i mi j mj e
    have a := (mem_filter.mp mi).2
    have b := (mem_filter.mp mj).2
    unfold Geometry.same at *
    change i/2048=j/2048 at e
    omega
  rw [card_range] at b
  omega

theorem scaled (a : ℤ) (L B D : ℕ) (s : ℕ) (pow : L*D*B=2^s)
    (pos : 0<B) (sep : 1 ≤ a ∨ a+L ≤ 0)
    (left : 1 - (L:ℤ)*B ≤ a) (right : a+L ≤ (L:ℤ)*B)
    {u : ℤ} (p : cone D u) :
    ((range (L*D)).filter fun (j : ℕ) => Geometry.same (a*D+j) u).card * 2048 ≤ L*D*B := by
  apply interval (a*D) (L*D) _ D s pow (Nat.le_mul_of_pos_right _ pos) _ _ _ p
  · rcases sep with h|h
    · left
      simpa using mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (D:ℤ))
    right
    push_cast
    simpa [add_mul] using mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (D:ℤ))
  · push_cast
    simpa [sub_mul,mul_right_comm (L:ℤ) (B:ℤ) (D:ℤ)] using
      mul_le_mul_of_nonneg_right left (by positivity : 0 ≤ (D:ℤ))
  push_cast
  simpa [add_mul,mul_right_comm (L:ℤ) (B:ℤ) (D:ℤ)] using
    mul_le_mul_of_nonneg_right right (by positivity : 0 ≤ (D:ℤ))
#print axioms scaled
end

open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable (k : Fin 3) (i : ℕ) (y : Ticket)

def quiet (a : Ticket) :=
  Event.owner k a ≠ Event.owner k y ∧
  (Event.path k a).site 8 ≠ (Event.path k y).site 8 ∧
  signature k i y a=silent i

theorem silentCost (I G : Test) (only : ∀ a,I a → signature k i y a=silent i)
    (fee : probability G≤1/2048) (key : Key i) :
    (∑ a : Ticket,if signature k i y a=key then Masks.ind (I a ∧ G a) else 0) ≤
    ∑ a : Ticket,if signature k i y a=key then silentFee I a else 0 := by
  by_cases live : ∃ a,I a
  · obtain ⟨a,t⟩ := live
    have pos : 0 < probability I := by
      unfold probability avg
      apply div_pos _ (by positivity)
      apply sum_pos' _ ⟨a,mem_univ _,by simp [Masks.ind,t]⟩
      intro j _
      unfold Masks.ind
      split <;> norm_num
    by_cases eq : key=silent i
    · subst key
      have z (a : Ticket) : (if signature k i y a=silent i then silentFee I a else 0) =
          Masks.ind (I a) * ((1/2048:ℚ)/probability I) := by
        by_cases h : I a <;> simp [silentFee,Masks.ind,h,show I a → signature k i y a=silent i from only a]
      simp_rw [z]
      rw [←sum_mul]
      have div : (0:ℚ)<Fintype.card Ticket := by positivity
      apply (div_le_div_iff_of_pos_right div).mp
      rw [mul_div_right_comm]
      change _ ≤ probability I * _
      rw [mul_div_cancel₀ _ pos.ne']
      apply le_trans _ fee
      unfold probability avg
      apply div_le_div_of_nonneg_right _ div.le
      apply sum_le_sum
      intro b _
      by_cases h : G b <;> simp [Masks.ind,h]; split_ifs <;> norm_num
    apply sum_le_sum
    intro b _
    by_cases h : I b
    · simp [only b h,Ne.symm eq]
    simp [Masks.ind,silentFee,h]
  simp [not_exists.mp live,Masks.ind,silentFee]

theorem silentSite (t : ℕ) (lo : 8 ≤ t) (hi : t≤44) (u : Site) (key : Key i) :
    (∑ a : Ticket,if signature k i y a=key then
      Masks.ind (quiet k i y a ∧ (Event.path k a).site t=u) else 0) ≤
    ∑ a : Ticket,if signature k i y a=key then silentFee (quiet k i y) a else 0 := by
  apply silentCost k i y _ (fun a => (Event.path k a).site t=u) (fun _ h => h.2.2)
  apply earlyPoint k t _ hi u
  exact lt_of_lt_of_le (by fin_cases k <;> decide : 1024 < Event.width k*2^8)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) lo))
#print axioms silentSite
open _root_.Short2755.Primary.RootGame.Alias29.Geometry

/-- Each suffix index has the same number of copies after lifting to natural labels. -/
theorem activeSite {X : Type} (S : Finset X) (a : ℤ) (L B D s m : ℕ)
    (pow : L*D*B=2^s) (pos : 0<B) (sep : 1 ≤ a ∨ a+L ≤ 0)
    (left : 1 - (L:ℤ)*B ≤ a) (right : a+L ≤ (L:ℤ)*B)
    {u : ℤ} (p : cone D u) (count : S.card=L*D*m)
    (idx tag : X → ℕ) (rangeIdx : ∀ x ∈ S,idx x<L*D)
    (rangeTag : ∀ x ∈ S,tag x < m)
    (inj : Set.InjOn (fun x => (idx x,tag x)) S) (hit : X → Prop)
    (site : ∀ x ∈ S,hit x → Geometry.same (a*D+idx x) u) :
    (S.filter hit).card*2048 ≤ S.card*B := by
  let R := (range (L*D)).filter fun (j : ℕ) => Geometry.same (a*D+j) u
  have q : (S.filter hit).card ≤ (R ×ˢ range m).card := by
    apply card_le_card_of_injOn (fun x => (idx x,tag x))
    · intro x h
      obtain ⟨j,w⟩ := mem_filter.mp h
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (rangeIdx x j),site x j w⟩,
        mem_range.mpr (rangeTag x j)⟩
    intro x h y f
    exact inj (mem_filter.mp h).1 (mem_filter.mp f).1
  rw [card_product,card_range] at q
  apply le_trans (Nat.mul_le_mul_right _ q)
  rw [count,mul_right_comm R.card,mul_right_comm (L*D)]
  exact Nat.mul_le_mul_right _ (scaled a L B D s pow pos sep left right p)
#print axioms activeSite
end

open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
section
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
structure Slice (S : Finset Ticket) (B : Ticket → ℕ) (hit : Test) where
  a : ℤ
  L : ℕ
  D : ℕ
  rate : ℕ
  s : ℕ
  m : ℕ
  u : ℤ
  idx : Ticket → ℕ
  tag : Ticket → ℕ
  pricing : ∀ x ∈ S,B x=rate
  pow : L*D*rate=2^s
  pos : 0<rate
  sep : 1 ≤ a ∨ a+L ≤ 0
  left : 1 - (L:ℤ)*rate ≤ a
  right : a+L ≤ (L:ℤ)*rate
  p : cone D u
  count : S.card=L*D*m
  rangeIdx : ∀ x ∈ S,idx x<L*D
  rangeTag : ∀ x ∈ S,tag x < m
  inj : Set.InjOn (fun x => (idx x,tag x)) S
  site : ∀ x ∈ S,hit x → Geometry.same (a*D+idx x) u

theorem Slice.sumBound {S : Finset Ticket} {B : Ticket → ℕ} {hit : Test} (h : Slice S B hit) :
    (∑ a ∈ S,Masks.ind (hit a)) ≤ ∑ a ∈ S,(B a:ℚ)/2048 := by
  have r := activeSite S h.a h.L h.rate h.D h.s h.m h.pow h.pos h.sep h.left h.right h.p
    h.count h.idx h.tag h.rangeIdx h.rangeTag h.inj hit h.site
  have l : (∑ a ∈ S,Masks.ind (hit a)) = ((S.filter hit).card:ℚ) := by
    simp [Masks.ind]
  rw [l,sum_congr rfl (fun x hx => show (B x:ℚ)/2048=(h.rate:ℚ)/2048 by rw [h.pricing x hx]),
    sum_const,nsmul_eq_mul,←mul_div_assoc,le_div_iff₀ (by norm_num)]
  exact_mod_cast r

theorem sliceCover (S : Finset Ticket) (B : Ticket → ℕ) (hit : Test) (cls : Ticket → ℕ)
    (slices : ∀ j ∈ S.image cls,Slice (S.filter fun x => cls x=j) B hit) :
    (∑ a ∈ S,Masks.ind (hit a)) ≤ ∑ a ∈ S,(B a:ℚ)/2048 := by
  have d : ∀ a ∈ S,cls a ∈ S.image cls := fun a m => mem_image_of_mem _ m
  rw [←sum_fiberwise_of_maps_to d,←sum_fiberwise_of_maps_to d]
  exact sum_le_sum fun j h => (slices j h).sumBound

variable (k : Fin 3) (i : ℕ) (y : Ticket) (B : Ticket → ℕ)

def survivor (x : Ticket) := (Event.path k x).site 8 = (Event.path k y).site 8
def live (key : Key i) := univ.filter fun x : Ticket =>
  signature k i y x=key ∧ ¬survivor k y x ∧ ¬quiet k i y x
def charge (x : Ticket) :=
  silentFee (quiet k i y) x + if ¬survivor k y x ∧ ¬quiet k i y x then (B x:ℚ)/2048 else 0

theorem chargeBound (key : Key i) (t : ℕ) (lo : 8 ≤ t) (hi : t≤44) (u : Site)
    (cls : Ticket → ℕ) (slices : ∀ j ∈ (live k i y key).image cls,
      Slice ((live k i y key).filter fun x => cls x=j) B (fun x => (Event.path k x).site t=u)) :
    (∑ x : Ticket,if signature k i y x=key then
      Masks.ind (¬survivor k y x ∧ (Event.path k x).site t=u) else 0) ≤
    ∑ x : Ticket,if signature k i y x=key then no (survivor k y) x * charge k i y B x else 0 := by
  have q := silentSite k i y t lo hi u key
  have h := sliceCover (live k i y key) B (fun x => (Event.path k x).site t=u) cls slices
  unfold live at h
  rw [sum_filter,sum_filter] at h
  have b := add_le_add q h
  rw [←sum_add_distrib,←sum_add_distrib] at b
  refine le_trans (le_of_eq ?_) (le_trans b (le_of_eq ?_))
  · apply sum_congr rfl
    intro x _
    by_cases w : quiet k i y x
    · have g : ¬survivor k y x := w.2.1
      simp [w,g]
    by_cases z : survivor k y x <;> by_cases e : signature k i y x=key <;> simp [w,Masks.ind,z,e]
  apply sum_congr rfl
  intro x _
  by_cases w : quiet k i y x
  · have g : ¬survivor k y x := w.2.1
    simp [charge,no,Masks.ind,w,g]
  by_cases z : survivor k y x <;> by_cases e : signature k i y x=key <;> simp [charge,silentFee,no,Masks.ind,w,z,e]
#print axioms chargeBound
end

open scoped Classical
variable {n : ℕ} (k : Fin 3) (i : ℕ) (y : Ticket) (B : Ticket → ℕ)
structure Slot where
  t : ℕ
  u : Site

def Slot.hit (v : Slot) (k : Fin 3) (a : Ticket) := (Event.path k a).site v.t=v.u

def Support (key : Key i) (v : Slot) :=
    (∑ x : Ticket,if signature k i y x=key then
      Masks.ind (¬survivor k y x ∧ (Event.path k x).site v.t=v.u) else 0) ≤
    ∑ x : Ticket,if signature k i y x=key then no (survivor k y) x * charge k i y B x else 0

theorem supported (key : Key i) (v : Slot) (lo : 8 ≤ v.t) (hi : v.t≤44)
    (cls : Ticket → ℕ) (slices : ∀ j ∈ (live k i y key).image cls,
      Slice ((live k i y key).filter fun x => cls x=j) B (fun x => (Event.path k x).site v.t=v.u)) :
    Support k i y B key v :=
  chargeBound k i y B key v.t lo hi v.u cls slices

variable (x : Fin n → Key i)

def scheduled (S T : Finset (Fin n)) (v : Fin n → Slot) (j : Fin n) (a : Ticket) :=
  if j∈S then yes (survivor k y) a else if j∈T then
    Masks.ind (¬survivor k y a ∧ (v j).hit k a) else no (survivor k y) a

theorem fixedSlots (S T : Finset (Fin n)) (sub : T ⊆ Sᶜ) (v : Fin n → Slot)
    (ok : ∀ j ∈ T,Support k i y B (x j) (v j)) :
    sectionCost k i y x (fun b => ∏ j,scheduled k y S T v j (b j)) ≤
    sectionCost k i y x (fun b =>
      Masks.ind (survivors (survivor k y) b=S)*(∏ j ∈ T,charge k i y B (b j))) := by
  simp_rw [multiple S T _ _ sub]
  rw [sectionProduct,sectionProduct]
  apply prod_le_prod
  · intro j _
    apply sum_nonneg
    intro a _
    unfold scheduled yes no Masks.ind
    split_ifs <;> norm_num
  intro j _
  by_cases h : j ∈ S
  · simp [scheduled,threeSides,h]
  by_cases f : j ∈ T
  · simpa [Support,scheduled,threeSides,h,f,Slot.hit] using ok j f
  simp [scheduled,threeSides,h,f]

abbrev Schedule (n m : ℕ) := Finset (Fin n) → Fin m.factorial → Fin n → Slot

def routeCost (c m : ℕ) (v : Schedule n m) (b : Bucket n) :=
  Masks.ind ((survivors (survivor k y) b).card=c) *
    ∑ T ∈ ((survivors (survivor k y) b)ᶜ).powersetCard m,
      ∑ l : Fin m.factorial,∏ j ∈ T,Masks.ind ((v T l j).hit k (b j))

theorem scheduleBound (c m : ℕ) (v : Schedule n m)
    (ok : ∀ T : Finset (Fin n),T.card=m → ∀ l,∀ j ∈ T,Support k i y B (x j) (v T l j)) :
    sectionCost k i y x (routeCost k y c m v) ≤
    sectionCost k i y x (weightedCount (survivor k y) (charge k i y B) c m) := by
  let P := survivor k y
  let A := (univ : Finset (Fin n)).powersetCard c
  let F := fun (W : Finset (Fin n) → Fin m.factorial → Fin n → Ticket → ℚ)
      (b : Bucket n) =>
    ∑ S ∈ A,∑ T ∈ (Sᶜ).powersetCard m,∑ l : Fin m.factorial,
      Masks.ind (survivors P b=S)*(∏ j ∈ T,W T l j (b j))
  have fold (W : Finset (Fin n) → Fin m.factorial → Fin n → Ticket → ℚ) (b : Bucket n) :
      F W b = Masks.ind ((survivors P b).card=c) *
        ∑ T ∈ ((survivors P b)ᶜ).powersetCard m,
          ∑ l : Fin m.factorial,∏ j ∈ T,W T l j (b j) := by
    unfold F
    by_cases h : (survivors P b).card=c
    · have g : survivors P b ∈ A := mem_powersetCard.mpr ⟨subset_univ _,h⟩
      rw [sum_eq_single_of_mem (survivors P b) g]
      · simp [Masks.ind,h]
      intro s _ ns
      simp [Masks.ind,Ne.symm ns]
    have g : ∀ s ∈ A,survivors P b≠s := by
      intro s u e
      exact h ((congrArg Finset.card e).trans (mem_powersetCard.mp u).2)
    rw [sum_eq_zero (fun s u => by simp [Masks.ind,g s u])]
    simp [Masks.ind,h]
  have first : routeCost k y c m v=F (fun T l j z => Masks.ind ((v T l j).hit k z)) :=
    funext fun b => (fold (fun T l j z => Masks.ind ((v T l j).hit k z)) b).symm
  have second : weightedCount (n:=n) P (charge k i y B) c m=F (fun _ _ _ => charge k i y B) := by
    funext b
    rw [fold]
    simp [weightedCount,←mul_sum,mul_assoc]
  rw [first,second]
  unfold sectionCost F
  rw [sum_comm,sum_comm (s:=group k i y x)]
  apply sum_le_sum
  intro S _
  rw [sum_comm,sum_comm (s:=group k i y x)]
  apply sum_le_sum
  intro T h
  rw [sum_comm,sum_comm (s:=group k i y x)]
  apply sum_le_sum
  intro l _
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp h
  have z := fixedSlots k i y B x S T sub (v T l) (ok T sz l)
  refine le_trans (le_of_eq ?_) z
  unfold sectionCost
  apply sum_congr rfl
  intro b _
  have w := multiple S T P (fun _ => 1) sub b
  simp only [prod_const_one,mul_one] at w
  rw [w]
  have q : (∏ j ∈ T,Masks.ind ((v T l j).hit k (b j))) =
      ∏ j,if j∈T then Masks.ind ((v T l j).hit k (b j)) else 1 := by
    rw [←prod_subset (subset_univ T)
      (f:=fun j => if j∈T then Masks.ind ((v T l j).hit k (b j)) else 1)
      (by intro j _ hj;exact if_neg hj)]
    exact prod_congr rfl fun j hj => by rw [if_pos hj]
  rw [q,←prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  by_cases t : j∈T
  · simp [scheduled,threeSides,t,mem_compl.mp (sub t),no,Masks.ind,P]
    by_cases hp : survivor k y (b j) <;> simp [hp]
  simp [scheduled,threeSides,t,P]
  split <;> rfl
#print axioms scheduleBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
