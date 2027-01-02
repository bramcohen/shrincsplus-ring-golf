import Alias29PinAllTable
import Alias29PinFlexBill
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
section
section
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}
theorem payNN (hn : ∀ j e,0 ≤ W j e) (k : Bundle8 H) : 0 ≤ pay W k := by
  unfold pay Whole.raw Whole.mergedFee merged
  refine mul_nonneg (mul_nonneg (by positivity) (prod_nonneg ?_)) (prod_nonneg ?_)
  · intro j _
    unfold bits8;positivity
  intro j _
  exact hn j _
theorem compressed (hn : ∀ j e,0 ≤ W j e) (A : Finset (Whole H)) (ok : ∀ t ∈ A,t.possible w R g) :
    ∑ t ∈ A,pay W (tag8 t) ≤ ∑ k ∈ A.image tag8, (size8 R k:ℚ)*pay W k := by
  have h : ∀ t ∈ A, tag8 t ∈ A.image tag8 := fun t ht => mem_image_of_mem _ ht
  rw [←sum_fiberwise_of_maps_to h]
  apply sum_le_sum
  intro k _
  have p : A.filter (fun t => tag8 t=k) ⊆ pack8 w R k.1 k.2.1 k.2.2 := by
    intro t ht
    obtain ⟨v,e⟩ := mem_filter.mp ht
    rw [←e]
    exact packMem (ok t v)
  have z : (A.filter fun t => tag8 t=k).card ≤ size8 R k :=
    (card_le_card p).trans (bucketCount ..)
  have a : (∑ t ∈ A.filter (fun t => tag8 t=k), pay W (tag8 t)) =
      ∑ _t ∈ A.filter (fun t => tag8 t=k), pay W k := by
    apply sum_congr rfl
    intro t ht
    rw [←(mem_filter.mp ht).2]
  rw [a,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr z) (payNN hn k)
def sumPay (W : H → Bool → ℚ) (g : H → Status) (R : Ranks H) :=
  ∑ k ∈ ledger8 g, (size8 R k:ℚ)*pay W k
theorem endBound (h0 : ∀ j, Input p w (S j) (g j) (W j)) (R : Ranks H) :
    (∑ a ∈ Fintype.piFinset S, finalMean w (p ∘ a) R) ≤ sumPay W g R := by
  obtain ⟨A,ok,h⟩ := finalAverage h0 R
  have hn := fun j => (h0 j).low
  refine h.trans ((compressed hn A (fun t ht => (ok t ht).2)).trans ?_)
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk
    obtain ⟨t,h,rfl⟩ := mem_image.mp hk
    exact tagMem (ok t h).2
  exact fun k _ _ => mul_nonneg (Nat.cast_nonneg _) (payNN hn k)
def meanPay (W : H → Bool → ℚ) (g : H → Status) := avg (sumPay W g)
theorem endMeanBound (h0 : ∀ j, Input p w (S j) (g j) (W j)) :
    (∑ a ∈ Fintype.piFinset S, avg (finalMean w (p ∘ a))) ≤ meanPay W g := by
  simp only [meanPay,avg,←sum_div,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [sum_comm]
  exact sum_le_sum fun R _ => endBound h0 R
theorem payEq (W : H → Bool → ℚ) (g : H → Status) :
    meanPay W g = ∑ k ∈ ledger8 g, factor8 k * pay W k := by
  unfold meanPay sumPay
  rw [sumAvg8]
  apply sum_congr rfl
  intro k _
  rw [avgRight,factorEq8]
#print axioms payEq
end

section
section
section
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}
def atom8 (P : Bool → ℚ) (B : Finset (Fin 8)) (x : Vector11) (z : Pick8) : Series8 :=
  AddMonoidAlgebra.single (deg8 z) (bits8 z.2.1 * P z.1 *
    avg (clean8 z.2.1 x B))
def series8 (P : Bool → ℚ) (g : Status) (B : Finset (Fin 8)) (x : Vector11) :=
  ∑ z ∈ choices8 g,atom8 P B x z
theorem prodAtom8 (W : H → Bool → ℚ) (B : Finset (Fin 8)) (x : Vector11) (k : Bundle8 H) :
    total8 B (∏ j,atom8 (W j) B x (detail8 k j)) =
      if k.2.2.card ≤ 4 then
        rate8 (spare k.1 k.2.1 k.2.2).card B *
        (∏ j,avg (clean8 (k.2.1 j) x B)) * pay W k else 0 := by
  have h : heads (dummy8 k).faces + edges (dummy8 k).faces=k.2.2.card := by
    rw [heads,edges,card_filter_add_card_filter_not,card_univ,Fintype.card_coe]
    rfl
  unfold atom8
  have F (n : ℕ) : fee8 B (n,heads (dummy8 k).faces,edges (dummy8 k).faces) =
      if k.2.2.card ≤ 4 then rate8 n B * (dummy8 k).mergedFee else 0 := by
    change (if heads (dummy8 k).faces + edges (dummy8 k).faces ≤ 4 then rate8 n B * (dummy8 k).mergedFee else 0) = _
    rw [h]
  rw [AddMonoidAlgebra.prod_single,single8,degreeEq8,F]
  simp only [ detail8,decide_eq_true_eq,prod_mul_distrib,pay,Whole.raw,dummy8]
  by_cases he : k.2.2.card ≤ 4 <;> simp only [he,if_true,if_false] <;> ring
#print axioms prodAtom8
def slice8 (W : H → Bool → ℚ) (g : H → Status) (B : Finset (Fin 8)) (x : Vector11) :=
  total8 B (∏ j,series8 (W j) (g j) B x)
theorem sliceEq8 (W : H → Bool → ℚ) (g : H → Status) (B : Finset (Fin 8)) (x : Vector11) :
    slice8 W g B x = ∑ k ∈ ledger8 g,rate8 (spare k.1 k.2.1 k.2.2).card B *
        (∏ j,avg (clean8 (k.2.1 j) x B)) * pay W k := by
  unfold slice8 series8
  rw [prod_univ_sum,map_sum]
  let A := Fintype.piFinset (fun j => choices8 (g j))
  have e : ∀ f : H → Pick8, total8 B (∏ j,atom8 (W j) B x (f j)) =
      if (fold8 f).2.2.card ≤ 4 then
        rate8 (spare (fold8 f).1 (fold8 f).2.1 (fold8 f).2.2).card B *
        (∏ j,avg (clean8 ((fold8 f).2.1 j) x B)) * pay W (fold8 f) else 0 :=
    fun f => by simpa only [detailFold] using prodAtom8 W B x (fold8 f)
  simp only [e,←sum_filter]
  refine sum_bij' (fun f _ => fold8 f) (fun k _ => detail8 k) ?_ ?_
    (fun f _ => detailFold f) (fun k _ => foldDetail k) (fun _ _ => rfl)
  · intro f h
    rw [ledgerEq,detailFold]
    exact mem_filter.mp h
  intro k h
  rw [mem_filter,foldDetail]
  exact (ledgerEq _ _).mp h
theorem collapse8 (W : H → Bool → ℚ) (g : H → Status) :
    meanPay W g = ∑ B,avg (slice8 W g B) := by
  rw [payEq]
  simp only [show ∀ B, slice8 W g B = _ from fun B => funext (sliceEq8 W g B),sumAvg8]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp only [factor8,sum_mul,avgRight,avgTimes]
#print axioms collapse8

end

variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}
def kernel8 (P : Bool → ℚ) (g : Status) (B : Finset (Fin 8)) (a : Rank8 9) (b : Rank8 10) : Series8 :=
  ∑ z ∈ choices8 g,AddMonoidAlgebra.single (deg8 z)
    (bits8 z.2.1 * P z.1 *
      (rowTest8 z.2.1 B 9 0 a * rowTest8 z.2.1 B 10 4 b))
def legSeries8 (c : Bool) (P : Bool → ℚ) (f g : Run → ℚ) : Series8 :=
  ((legs8 c).map (fun z => AddMonoidAlgebra.single (exponent8 z)
    (P z.1 * f z.2.1 * g z.2.2.1))).sum
theorem legEq8 (P : Bool → ℚ) (g : Status) (B : Finset (Fin 8)) (a : Rank8 9) (b : Rank8 10) :
    kernel8 P g B a b = legSeries8 g.live P (firstFee8 B a) (secondFee8 B b) := by
  rw [kernel8,←choicesEq8,List.sum_toFinset _ (legsUnique _),List.map_map,legSeries8]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  have ok := legsOk _ _ hz
  have d : deg8 (combine8 z)=exponent8 z := exponentEq8 _ _ hz
  have e : ∀ i : Fin 4,(combine8 z).2.1.atSlot (0+i.val)=z.2.1.atSlot (0+i.val) :=
    fun i => by simpa using (ok.2 i).1
  simp only [Function.comp_apply,d,halfEq8 ok,rowSame8 e B 9 a,
    tailSame8 (fun i => (ok.2 i).2) B b,firstFee8,secondFee8]
  congr 1
  change _ * P z.1 * _ = _
  ring
#print axioms legEq8
end

variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
def matrix8 (c : Bool) (P : Bool → ℚ) (f g : Run → ℚ) : Series8 :=
  let p := P true
  let a := partA8 f
  let b := partB8 f
  let x := partX8 f
  let y := partY8 f
  let u := partA8 g + partB8 g
  let w := partX8 g + partY8 g
  if c then entry8 0 (P false*a+P false*b*u) + entry8 (0,1,0) (P false*b*partB8 g)
  else entry8 0 (P false+p*x+p*y*u+p*w) + entry8 (0,1,0) (p*y*partB8 g+p*partY8 g) +
       entry8 (1,0,0) p + entry8 (0,0,1) p
theorem matrixEq8 (c : Bool) (P : Bool → ℚ) (f g : Run → ℚ) (hf : f .dark=1) (hg : g .dark=1) :
    legSeries8 c P f g = matrix8 c P f g := by
  cases c <;>
    simp [legSeries8,matrix8,entry8,partA8,partB8,partX8,partY8,legs8,still4,new4,thru4,
      exits4,exponent8,hf,hg,mul_add,add_mul,AddMonoidAlgebra.single_add] <;> ac_rfl
theorem linear8 (c : Bool) (P : Bool → ℚ) (f g : Run → ℚ) :
    matrix8 c P f g = if c then C8 (P false)*centralSeries8 f g else C8 (P false)+C8 (P true)*fresh8 f g := by
  have h (x : ℚ) : C8 x=entry8 0 x := rfl
  cases c <;>
    simp [matrix8,centralSeries8,fresh8,carry8,incoming8,h,tagD8,tagM8,tagS8,entry8,
      mul_add,add_mul,AddMonoidAlgebra.single_mul_single,AddMonoidAlgebra.single_add,
      AddMonoidAlgebra.one_def] <;> ac_rfl
#print axioms linear8
end

variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}
theorem matrixCongr8 {f g u v : Run → ℚ}
    (h : ∀ r : Run,r.valid → f r=u r) (k : ∀ r : Run,r.valid → g r=v r)
    (c : Bool) (p : Bool → ℚ) : matrix8 c p f g = matrix8 c p u v := by
  have e (l : List Run) (hl : ∀ r ∈ l,r.valid) :
      l.map f=l.map u ∧ l.map g=l.map v :=
    ⟨List.map_congr_left (fun r hr => h _ (hl r hr)),List.map_congr_left (fun r hr => k _ (hl r hr))⟩
  obtain ⟨a,b⟩ := e still4 (by simp [still4,Run.valid])
  obtain ⟨d,i⟩ := e new4 (by simp [new4,Run.valid])
  obtain ⟨j,l⟩ := e thru4 (by simp [thru4,Run.valid])
  simp only [matrix8,partA8,partB8,partX8,partY8,a,b,d,i,j,l,
    h (.initial 4) le_rfl,k (.initial 4) le_rfl]
theorem kernelEq8 (P : Bool → ℚ) (g : Status) (B : Finset (Fin 8)) (a : Rank8 9) (b : Rank8 10) :
    kernel8 P g B a b = matrix8 g.live P (rate4 9 a (left8 B)) (rate4 10 b (right8 B)) := by
  rw [legEq8,matrixEq8 _ _ _ _ (dark8 B a b).1 (dark8 B a b).2]
  apply matrixCongr8
  · intro r hr;rw [rateEq4,leftEq8 B a hr]
  intro r hr;rw [rateEq4,rightEq8 B b hr]
def pairQuote8 (W : H → Bool → ℚ) (g : H → Status) :=
  ∑ B : Finset (Fin 8),avg fun a => avg fun b =>
    total8 B (∏ j,kernel8 (W j) (g j) B a b)
theorem pairEq8 (W : H → Bool → ℚ) (g : H → Status) : meanPay W g = pairQuote8 W g := by
  rw [collapse8,pairQuote8]
  apply sum_congr rfl
  intro B _
  rw [←reduceRank8 (fun a b => total8 B (∏ j,kernel8 (W j) (g j) B a b))]
  simp only [show slice8 W g B = (fun x => total8 B (∏ j,series8 (W j) (g j) B x)) from rfl,series8,atom8,cleanEq8,kernel8]
def surface8 (W : H → Bool → ℚ) (g : H → Status) (m n : Masks.Mask) :=
  avg fun a : Rank8 9 => avg fun b : Rank8 10 =>
    reward8 (degree4 m+degree4 n) (∏ j, matrix8 (g j).live (W j)
      (rate4 9 a m) (rate4 10 b n))
theorem surfaceEq8 (W : H → Bool → ℚ) (g : H → Status) :
    meanPay W g = ∑ m : Masks.Mask,∑ n : Masks.Mask,surface8 W g m n := by
  rw [pairEq8,pairQuote8,←Fintype.sum_prod_type' (surface8 W g),←pairMask8.sum_comp]
  apply sum_congr rfl
  intro B _
  simp only [kernelEq8,totalEq8]
  rfl
#print axioms surfaceEq8
end

section
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}

def centers (g : H → Status) := univ.filter fun j => (g j).live=true
def others (g : H → Status) := univ.filter fun j => ¬ (g j).live=true
def weight (W : H → Bool → ℚ) (g : H → Status) (s : Finset H) :=
  (∏ j ∈ centers g,W j false)*(∏ j ∈ s,W j true)*(∏ j ∈ others g \ s,W j false)
def piece (P : Bool → ℚ) (c : Bool) (y z : Series8) :=
  if c then C8 (P false)*y else C8 (P false)+C8 (P true)*z
theorem expand (W : H → Bool → ℚ) (g : H → Status) (y z : Series8) :
    (∏ j,piece (W j) (g j).live y z) =
    ∑ s ∈ (others g).powerset,C8 (weight W g s) * (y^(centers g).card * z^s.card) := by
  have h : (∏ j ∈ centers g,piece (W j) (g j).live y z) =
      ∏ j ∈ centers g,(C8 (W j false)*y) := by
    apply prod_congr rfl
    intro j hj
    exact if_pos (mem_filter.mp hj).2
  have k : (∏ j ∈ others g,piece (W j) (g j).live y z) =
      ∏ j ∈ others g,(C8 (W j true)*z+C8 (W j false)) := by
    apply prod_congr rfl
    intro j hj
    rw [piece,if_neg (mem_filter.mp hj).2,add_comm]
  rw [←prod_filter_mul_prod_filter_not univ (fun j => (g j).live=true)]
  change (∏ j ∈ centers g,_) * (∏ j ∈ others g,_) = _
  rw [h,k,prod_add,mul_sum]
  apply sum_congr rfl
  intro s _
  simp only [prod_mul_distrib,prod_const,weight,map_mul,map_prod]
  ring
#print axioms expand

end

variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}

theorem reward (W : H → Bool → ℚ) (g : H → Status) (d : ℕ) (f v : Run → ℚ) :
    reward8 d (∏ j,matrix8 (g j).live (W j) f v) =
    ∑ s ∈ (others g).powerset,weight W g s * basis8 d (centers g).card s.card f v := by
  simp only [linear8]
  change reward8 d (∏ j,piece (W j) (g j).live (centralSeries8 f v) (fresh8 f v)) = _
  simp only [expand,map_sum,rewardScale8,basis8]
def amount (W : H → Bool → ℚ) (g : H → Status) (T : ℕ → ℕ → ℚ) :=
  ∑ s ∈ (others g).powerset,weight W g s * T (centers g).card s.card
theorem compute (W : H → Bool → ℚ) (g : H → Status) :
    meanPay W g = amount W g table8 := by
  rw [surfaceEq8]
  simp only [surface8,reward,sumAvg8,avgTimes,←mixEq8,component8,amount,table8,mul_sum]
  conv_lhs =>
    arg 2;ext m
    rw [sum_comm]
  rw [sum_comm]
theorem finalCost (h0 : ∀ j, Input p w (S j) (g j) (W j)) (T : ℕ → ℕ → ℚ)
    (cap : ∀ k h,k+h ≤ Fintype.card H → table8 k h ≤ T k h) :
    (∑ a ∈ Fintype.piFinset S,avg (finalMean w (p ∘ a))) ≤ amount W g T := by
  refine (endMeanBound h0).trans ?_
  rw [compute,amount,amount]
  apply sum_le_sum
  intro s hs
  apply mul_le_mul_of_nonneg_left
  · apply cap
    have ha : (centers g).card+(others g).card=Fintype.card H := by
      rw [centers,others,card_filter_add_card_filter_not,card_univ]
    exact (Nat.add_le_add_left (card_le_card (mem_powerset.mp hs)) _).trans ha.le
  unfold weight
  exact mul_nonneg (mul_nonneg (prod_nonneg fun j _ => (h0 j).low _)
    (prod_nonneg fun j _ => (h0 j).low _)) (prod_nonneg fun j _ => (h0 j).low _)
#print axioms finalCost

end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
