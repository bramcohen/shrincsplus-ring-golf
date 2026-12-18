import Alias29PinFlexTotal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}

variable (pick : Bundle8 H → Bool) (side : Bool)
def selectedPay (W : H → Bool → ℚ) (g : H → Status) (R : Ranks H) :=
  ∑ k ∈ (ledger8 g).filter (fun k => pick k=side), (size8 R k:ℚ)*pay W k

theorem filteredallBill (h0 : ∀ j, Input p w (S j) (g j) (W j)) (R : Ranks H) (sel : ∀ (t : Whole H) (b : Column) (a : H → X × Column),
    valid w R g t → a ∈ t.winning p w S b → pick (tag8 t)=side) :
    ∃ A : Finset (Whole H), (∀ t ∈ A, valid w R g t ∧ pick (tag8 t)=side) ∧
    (∑ b, ((finalSpace p w S R b).card:ℚ)) ≤
      1020^(Fintype.card H+1)* ∑ t ∈ A, pay W (tag8 t) := by
  let B := fun b => finalSpace p w S R b
  have existsPlan (b : Column) (x : ↥(B b)) :
      ∃ t : Whole H, valid w R g t ∧ x.val ∈ t.winning p w S b := by
    obtain ⟨v,q⟩ := mem_filter.mp x.property
    obtain ⟨l,e⟩ := visitRows q.1
    exact wholePick (fun j => (h0 j).start) (fun j => (h0 j).basic) (x:=x.val) (R:=R) (b:=b)
      (fun j => (mem_product.mp (Fintype.mem_piFinset.mp v j)).1) e q.2
  choose f hf using existsPlan
  let A := univ.biUnion fun b => univ.image (f b)
  have ok : ∀ t ∈ A, valid w R g t ∧ pick (tag8 t)=side := by
    intro t e
    obtain ⟨b,_,m⟩ := mem_biUnion.mp e
    obtain ⟨x,_,rfl⟩ := mem_image.mp m
    exact ⟨(hf b x).1,sel _ b x.val (hf b x).1 (hf b x).2⟩
  refine ⟨A,ok,?_⟩
  have cover (b : Column) : ((B b).card:ℚ) ≤ ∑ t ∈ A, ((t.winning p w S b).card:ℚ) := by
    rw [←Nat.cast_sum]
    apply Nat.cast_le.mpr
    refine le_trans (card_le_card ?_) (card_biUnion_le (s:=A) (t:=fun t => t.winning p w S b))
    intro x hx
    exact mem_biUnion.mpr ⟨f b ⟨x,hx⟩,mem_biUnion.mpr ⟨b,mem_univ _,
      mem_image_of_mem _ (mem_univ _)⟩,(hf b ⟨x,hx⟩).2⟩
  refine (sum_le_sum (fun b _ => cover b)).trans ?_
  rw [sum_comm,mul_sum]
  exact sum_le_sum (fun t ht => passBill t h0 (ok t ht).1)
theorem filteredfinalAverage (h0 : ∀ j, Input p w (S j) (g j) (W j)) (R : Ranks H) (sel : ∀ (t : Whole H) (b : Column) (a : H → X × Column),
    valid w R g t → a ∈ t.winning p w S b → pick (tag8 t)=side) :
    ∃ A : Finset (Whole H), (∀ t ∈ A, valid w R g t ∧ pick (tag8 t)=side) ∧
    (∑ a ∈ Fintype.piFinset S, finalMean w (p ∘ a) R) ≤ ∑ t ∈ A, pay W (tag8 t) := by
  obtain ⟨A,v,k⟩ := filteredallBill pick side h0 R sel
  refine ⟨A,v,?_⟩
  simp only [finalMean,avg,←sum_div,Fintype.card_fun,cardColumn,Nat.cast_pow,Nat.cast_ofNat]
  rw [div_div,show (1020:ℚ) * 1020^Fintype.card H=1020^(Fintype.card H+1)
    by rw [pow_succ,mul_comm],div_le_iff₀ (by positivity)]
  rw [mul_comm] at k
  refine le_trans (le_of_eq ?_) k
  let f := fun a : H → X × Column => ∑ b, Masks.ind
    (finalEight w (fun j => p (a j).1) R b (fun j => (a j).2))
  refine (pairSum S f).trans ?_
  unfold f
  rw [sum_comm]
  simp only [finalSpace,Masks.ind,sum_boole]

theorem selectedMean (h0 : ∀ j, Input p w (S j) (g j) (W j))
    (sel : ∀ (R : Ranks H) (t : Whole H) (b : Column) (a : H → X × Column),
      valid w R g t → a ∈ t.winning p w S b → pick (tag8 t)=side) :
    (∑ a ∈ Fintype.piFinset S, avg (finalMean w (p ∘ a))) ≤ avg (selectedPay pick side W g) := by
  simp only [avg,←sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [sum_comm]
  apply sum_le_sum
  intro R _
  obtain ⟨A,ok,h⟩ := filteredfinalAverage pick side h0 R (sel R)
  have hn := fun j => (h0 j).low
  refine h.trans ((compressed hn A (fun t ht => (ok t ht).1.2)).trans ?_)
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk
    obtain ⟨t,h,rfl⟩ := mem_image.mp hk
    exact mem_filter.mpr ⟨tagMem (ok t h).1.2,(ok t h).2⟩
  exact fun k _ _ => mul_nonneg (Nat.cast_nonneg _) (payNN hn k)

theorem selectedTotal (W : H → Bool → ℚ) (g : H → Status) :
    avg (selectedPay pick true W g) + avg (selectedPay pick false W g) = amount W g table8 := by
  rw [←compute,meanPay,←avgPlus]
  apply congrArg avg
  funext R
  unfold selectedPay sumPay
  simp only [←Bool.not_eq_true]
  exact sum_filter_add_sum_filter_not _ _ _
#print axioms selectedMean
#print axioms selectedTotal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
