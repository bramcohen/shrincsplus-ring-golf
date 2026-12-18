import LatestWide
import ExtensionSplit
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 9000000
set_option maxRecDepth 12000
namespace Window.Latest
open Trio.Joint (wire Wire encode offset)
def edgeFee (x y : ℕ) : ℚ := if x=0 ∧ y=0 then 1 else 0
def corner (x y z : ℕ) : ℚ := if x=0 ∧ y=0 ∧ z=0 then 1 else 0
def exactFace (g : Gaps) : ℚ :=
  let x := g.2.1.val
  let y := g.2.2.val
  let z := slack g
  (343 + 49*(face x+face y+face z) + 7*(edgeFee x y+edgeFee y z+edgeFee x z) + corner x y z)/512

theorem edgeCap (a b : Gaps → ℕ) (inj : ∀ x y : Valid, a x.val=0 ∧ b x.val=0 →
    a y.val=0 ∧ b y.val=0 → x.val.1=y.val.1 → x=y) :
    (∑ g : Valid, edgeFee (a g.val) (b g.val)) ≤ 15 := by
  simp only [edgeFee,sum_boole]
  have L : (univ.filter (fun g : Valid => a g.val=0 ∧ b g.val=0)).card ≤
      (univ : Finset (Fin 15)).card := by
    apply card_le_card_of_injOn (fun g => g.val.1)
    · intros; simp
    · intro x hx y hy e
      exact inj x y (mem_filter.mp hx).2 (mem_filter.mp hy).2 e
  rw [card_univ,Fintype.card_fin] at L
  exact_mod_cast L

theorem edgeAB : (∑ g : Valid, edgeFee g.val.2.1.val g.val.2.2.val) ≤ 15 := by
  apply edgeCap (fun g => g.2.1.val) (fun g => g.2.2.val)
  intro x y a b e
  exact Subtype.ext (Prod.ext e (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))

theorem edgeBC : (∑ g : Valid, edgeFee g.val.2.2.val (slack g.val)) ≤ 15 := by
  apply edgeCap (fun g => g.2.2.val) slack
  intro x y a b e
  have u := x.property
  have v := y.property
  unfold slack at a b
  unfold validGap at u v
  unfold latePoint midPoint checkpoints at a b u v
  exact Subtype.ext (Prod.ext e (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))

theorem edgeAC : (∑ g : Valid, edgeFee g.val.2.1.val (slack g.val)) ≤ 15 := by
  apply edgeCap (fun g => g.2.1.val) slack
  intro x y a b e
  have u := x.property
  have v := y.property
  unfold slack at a b
  unfold validGap at u v
  unfold latePoint midPoint checkpoints at a b u v
  exact Subtype.ext (Prod.ext e (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))

theorem vertex : (∑ g : Valid, corner g.val.2.1.val g.val.2.2.val (slack g.val)) ≤ 1 := by
  simp only [corner,sum_boole]
  have L : (univ.filter (fun g : Valid => g.val.2.1.val=0 ∧ g.val.2.2.val=0 ∧ slack g.val=0)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    have a := (mem_filter.mp hx).2
    have b := (mem_filter.mp hy).2
    have u := x.property
    have v := y.property
    unfold slack at a b
    unfold validGap at u v
    unfold latePoint midPoint checkpoints at a b u v
    exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
  exact_mod_cast L

theorem exactTotal : (∑ g : Valid, exactFace g.val) ≤ 251196/512 := by
  simp only [exactFace,←sum_div,sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul]
  have c : (Fintype.card Valid:ℚ)≤680 := by exact_mod_cast countGaps
  linarith only [c,faceA,faceB,faceC,edgeAB,edgeAC,edgeBC,vertex]
theorem singleFace (g : Gaps) :
    (size g.2.1.val:ℚ)*size g.2.2.val*size (slack g) ≤ exactFace g * (2^slots g : ℚ)^4 := by
  generalize h : g.2.1.val = a
  generalize k : g.2.2.val = b
  generalize l : slack g = c
  simp only [exactFace,slots,h,k,l]
  have s (n : ℕ) : min n 1 = if n=0 then 0 else 1 := by split <;> omega
  simp only [s,face,size,edgeFee,corner]
  by_cases ha : a=0 <;> by_cases hb : b=0 <;> by_cases hc : c=0 <;> norm_num [ha,hb,hc]
variable {q : ℕ} (D : Finset (Fin q))
theorem gapFace (hD : D.card=4) (g : Valid) :
    umean (Fin q → Path) (fun B => if gapEvent D g B then 1 else 0) ≤ exactFace g.val*(2049^3/2048^12) := by
  have yes := someEvent (fun j B => accepts D g.val j B)
    ((1/(2^33 * 2^slots g.val):ℚ)^4) (ticketRate D hD g.val g.property)
  apply le_trans _ (le_trans yes ?_)
  · apply umean_mono
    intro B
    by_cases h : gapEvent D g B
    · rw [if_pos h,if_pos (show ∃ j, accepts D g.val j B from h)]
    rw [if_neg h,if_neg (show ¬∃ j, accepts D g.val j B from h)]
  rw [show Fintype.card (Ticket D g.val)=2049^3 * (size g.val.2.1.val *
       (size g.val.2.2.val*size (slack g.val))) by
    simp only [Ticket,Fintype.card_prod,rowCard D hD,Triple,Fintype.card_fin]
    rfl]
  push_cast
  have p := singleFace g.val
  field_simp
  linarith only [p]

theorem faceRate (hD : D.card=4) :
    umean (Fin q → Path) (fun B => if marked D B then 1 else 0) ≤ (251196/512)*2049^3/2048^12 := by
  let f (g : Valid) (B : Fin q → Path) : ℚ := if gapEvent D g B then 1 else 0
  have a (B : Fin q → Path) : (if marked D B then (1:ℚ) else 0) ≤ ∑ g, f g B := by
    have nn (g) (_ : g ∈ univ) : 0≤f g B := by unfold f; split <;> norm_num
    split
    · rename_i h
      obtain ⟨g,hg⟩ := obtainTicket D B hD h
      apply le_trans _ (single_le_sum nn (mem_univ g))
      exact (if_pos (show gapEvent D g B from hg) : f g B=1).ge
    exact sum_nonneg nn
  apply (umean_mono a).trans
  rw [umean_sum]
  apply (sum_le_sum fun g _ => gapFace D hD g).trans
  rw [←sum_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right exactTotal (by positivity)
def markCostFace (q : ℕ) : ℚ :=
  (251196/512) * q.choose 4 * 2049^3 / 2048^12 * squareCeilingWide q
def momentGoalFace (i : Fin 31) :=
  umean (Helpers i) (fun B => umean (Matrix (load i)) (jointMass i B)) ≤ markCostFace (load i)
theorem localizedFace (hD : D.card=4) (f : (Fin q → Path) → ℚ)
    (hf : ∀ B, marked D B → umean (Fin q → Path) (fun Y => f (mix D B Y)) ≤ squareCeilingWide q) :
    umean (Fin q → Path) (fun B => if marked D B then f B else 0) ≤
      (251196/512)*2049^3/2048^12*squareCeilingWide q := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (faceRate D hD) (Nat.cast_nonneg _))
  rw [freshAverage D,←umean_mul_right]
  apply umean_mono
  intro B
  by_cases h : marked D B
  · simpa only [mixed,h,if_true,one_mul] using hf B h
  simp only [mixed,h,if_false,umean_const,zero_mul,le_refl]

variable (i : Fin 31)
theorem estimateFreshFace (h : freshGoalWide i) : momentGoalFace i := by
  let T : Finset (Finset (Fin (load i))) := univ.powersetCard 4
  let f (B : Helpers i) := umean (Matrix (load i)) (productSquare i B)
  let g (D) (B : Helpers i) := if marked D B then f B else 0
  have nn (B : Helpers i) (D) (_ : D ∈ T) : 0 ≤ g D B := by
    unfold g
    split
    · exact umean_nonneg fun _ => sq_nonneg _
    exact le_rfl
  have each (B : Helpers i) : umean (Matrix (load i)) (jointMass i B) ≤ ∑ D ∈ T, g D B := by
    change umean (Matrix (load i)) (fun R => jointMass i B R) ≤ _
    by_cases hp : relay 4 0 B
    · obtain ⟨k,hk,j,hj⟩ := hp
      obtain ⟨S,hs,he⟩ := exists_subset_card_eq hj
      have mem : S ∈ T := mem_powersetCard.mpr ⟨subset_univ _,he⟩
      apply le_trans _ (single_le_sum (nn B) mem)
      have hm : marked S B := ⟨⟨k,hk.1⟩,j,hs⟩
      unfold g
      rw [if_pos hm]
      have hp : relay 4 0 B := ⟨k,hk,j,hj⟩
      apply umean_mono
      intro R
      simp only [jointMass,if_pos hp,productSquare,le_refl]
    simp only [jointMass,if_neg hp,umean_const]
    exact sum_nonneg (nn B)
  unfold momentGoalFace
  apply (umean_mono each).trans
  rw [umean_sum]
  apply (sum_le_sum fun D hD => localizedFace D (mem_powersetCard.mp hD).2 f
    (h D (mem_powersetCard.mp hD).2)).trans
  rw [sum_const,nsmul_eq_mul,show T.card=(load i).choose 4 by simp [T],markCostFace]
  exact le_of_eq (by ring)
theorem estimatePrefixFace (hi : layer i=0) (hq : load i=10 ∨ load i=11 ∨ load i=12 ∨ load i=13 ∨ load i=14 ∨ load i=15 ∨ load i=16 ∨ load i=17 ∨ load i=18 ∨ load i=19 ∨ load i=20 ∨ load i=21 ∨ load i=22)
    (h : prefixGoalWide i) : momentGoalFace i := by
  apply estimateFreshFace
  intro E hE P hp
  have swap (f : Helpers i → Matrix (load i) → ℚ) :
      umean (Helpers i) (fun Y => umean _ (f Y)) =
        umean (Matrix (load i)) (fun S => umean _ (fun Y => f Y S)) := by
    unfold umean
    rw [←sum_div,←sum_div,sum_comm,div_div,div_div,mul_comm]
  rw [swap (fun Y => productSquare i (mix E P Y))]
  apply le_trans _ (umean_const (Matrix (load i)) _).le
  exact umean_mono fun S => integrateTailWide i E P S hi hq hE (h E hE P hp S)
theorem estimateEarlyFace (hi : layer i=0) (hq : load i=10 ∨ load i=11 ∨ load i=12 ∨ load i=13 ∨ load i=14 ∨ load i=15 ∨ load i=16 ∨ load i=17 ∨ load i=18 ∨ load i=19 ∨ load i=20 ∨ load i=21 ∨ load i=22)
    (h : earlyGoalWide i) : momentGoalFace i := by
  apply estimatePrefixFace i hi hq
  intro E hE P hp S
  exact integrateBridgeWide i E P S hi hE (h E hE P hp S)
theorem momentClosedFace (hi : layer i=0) (hq : load i=10 ∨ load i=11 ∨ load i=12 ∨ load i=13 ∨ load i=14 ∨ load i=15 ∨ load i=16 ∨ load i=17 ∨ load i=18 ∨ load i=19 ∨ load i=20 ∨ load i=21 ∨ load i=22) :
    momentGoalFace i := estimateEarlyFace i hi hq (Early.earlyClosedWide i hi hq)
def markFeeFace := Cells.weight Windows.G i * (markCostFace (load i) * d .equal)
theorem jointAllowanceFace (h : momentGoalFace i) :
    amount i (fullEarlier lawTrim i) ≤ amount i (fourthEarlier i) + markFeeFace i := by
  unfold amount markFeeFace
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ (Cells.nonneg _ _)
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (repricing .equal).1.le))
  rw [←umean_mul_right,←umean_add]
  apply umean_mono
  intro B
  rw [←umean_mul_right,←umean_add]
  apply umean_mono
  intro R
  by_cases hp : relay 4 0 B
  · simpa only [fourthEarlier,jointMass,if_pos hp,zero_add] using jointCap i B R
  simp only [fourthEarlier,jointMass,if_neg hp,zero_mul,add_zero,le_refl]
theorem chargeRowFace (hi : layer i=0) (hq : load i=10 ∨ load i=11 ∨ load i=12 ∨ load i=13 ∨ load i=14 ∨ load i=15 ∨ load i=16 ∨ load i=17 ∨ load i=18 ∨ load i=19 ∨ load i=20 ∨ load i=21 ∨ load i=22) :
    amount i (fullEarlier lawTrim i) ≤ amount i (fourthEarlier i) + markFeeFace i :=
  jointAllowanceFace i (momentClosedFace i hi hq)
theorem fee10 :
    amount 0 (fullEarlier lawTrim 0) ≤ amount 0 (fourthEarlier 0) + 6479604/10^12 :=
  (chargeRowFace 0 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))
theorem fee11 :
    amount 1 (fullEarlier lawTrim 1) ≤ amount 1 (fourthEarlier 1) + 14370647/10^12 :=
  (chargeRowFace 1 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))
theorem fee12 :
    amount 2 (fullEarlier lawTrim 2) ≤ amount 2 (fourthEarlier 2) + 27314055/10^12 :=
  (chargeRowFace 2 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))
theorem fee13 :
    amount 3 (fullEarlier lawTrim 3) ≤ amount 3 (fourthEarlier 3) + 45438821/10^12 :=
  (chargeRowFace 3 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))
theorem fee14 :
    amount 4 (fullEarlier lawTrim 4) ≤ amount 4 (fourthEarlier 4) + 67018777/10^12 :=
  (chargeRowFace 4 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))
theorem fee15 :
    amount 5 (fullEarlier lawTrim 5) ≤ amount 5 (fourthEarlier 5) + 88583979/10^12 :=
  (chargeRowFace 5 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))
theorem fee16 :
    amount 6 (fullEarlier lawTrim 6) ≤ amount 6 (fourthEarlier 6) + 106090768/10^12 :=
  (chargeRowFace 6 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))
theorem fee17 :
    amount 7 (fullEarlier lawTrim 7) ≤ amount 7 (fourthEarlier 7) + 115840691/10^12 :=
  (chargeRowFace 7 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))
theorem fee18 :
    amount 8 (fullEarlier lawTrim 8) ≤ amount 8 (fourthEarlier 8) + 116180573/10^12 :=
  (chargeRowFace 8 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))
theorem fee19 :
    amount 9 (fullEarlier lawTrim 9) ≤ amount 9 (fourthEarlier 9) + 107715889/10^12 :=
  (chargeRowFace 9 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))
theorem fee20 :
    amount 10 (fullEarlier lawTrim 10) ≤ amount 10 (fourthEarlier 10) + 92735986/10^12 :=
  (chargeRowFace 10 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))
theorem fee21 :
    amount 11 (fullEarlier lawTrim 11) ≤ amount 11 (fourthEarlier 11) + 74395333/10^12 :=
  (chargeRowFace 11 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))
theorem fee22 :
    amount 12 (fullEarlier lawTrim 12) ≤ amount 12 (fourthEarlier 12) + 56009306/10^12 :=
  (chargeRowFace 12 (by decide) (by decide)).trans (add_le_add le_rfl (by decide +kernel))
#print axioms exactTotal
#print axioms faceRate
#print axioms fee22
end Window.Latest
end
end Short2755.Primary.TrioCross
