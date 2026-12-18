import Uniform2754PolicyCore
namespace Short2755.Primary.RootGame.Alias29.Reentry.Policy
open Finset Contacts PhysicalRanks Paths RateAudit Batch _root_.Alias29
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
set_option exponentiation.threshold 70000

-- MixEdge
theorem mixEdge {b s k a c i p r : ℕ} {f : ℕ → ℕ} {tag : Bool}
    (hs : Integer.legalSlot (Integer.shape b) s) (hb : Integer.blocked s a c=false)
    (hk : k≠0) (ht : k+a+c≤6) (hi : i≤k+a+c) (hn : i≠0)
    (hj : b<11) (hr : r≤65) (hz : tag=true ↔ i<k+a+c)
    (hv : Integer.narrow (f 0)) (hw : tag=true → Integer.narrow (f 1))
    (hf : tag=true → b=10 → f 1=f 0)
    (hp : p*Integer.scalar (Integer.shape b) s k a c i ≤ 2^216) :
    let y := Integer.edge (max 8 b) (Integer.shape b) s k a c i p f
    Integer.Tallied y (2^460) ∧ dyad p*Integer.rowValue (bins b s 0 k a c i)
      (gain b s k a c i) (f 0) (f (if tag then 1 else 0)) (a+c) r
      (Integer.excess (Integer.shape b) s k a c i) (if tag then 2 else 1) ≤ Integer.cost y r := by
  have h7 : ¬ k+a+c≥7 := by omega
  have n : ¬ (k+a+c≥7 ∨ k=0 ∨ i=0) := by omega
  have hm := gainMass b s k a c i hs hb hk ht hi
  rw [Integer.scalar,if_neg h7,if_neg hk,hm,mul_add] at hp
  have he : Integer.row (Integer.shape b) s 2 k a c i - Integer.row (Integer.shape b) s 0 k a c i =
      Convolve.reversed Integer.B (gain b s k a c i) := binsGain _ _ _ _ _ _ hs hb hk ht hi
  simp only [Integer.edge,if_neg n,he,hm,show 18-a-c=18-(a+c) by omega]
  simp only [binsRead]
  have plain := Integer.payRow (p:=p) (x:=Integer.excess (Integer.shape b) s k a c i)
    hv (by omega : a+c≤6) (binCap b s 0 k a c i) (gainCap b s k a c i) (gainZero b s k a c i)
    ((Nat.le_add_right _ _).trans hp) ((Nat.le_add_left _ _).trans hp) r hr
  by_cases e : Convolve.reversed Integer.B (gain b s k a c i)=0 ∨ max 8 b<8
  · rw [if_pos e]
    by_cases t : tag=true
    · have z := emptyGain _ (gainSmall b s k a c i) (e.resolve_right (by omega))
      have eq (w : ℕ) : Integer.weightedRow (gain b s k a c i) w (a+c-1) r=0 := by
        simp [Integer.weightedRow,Convolve.dot,z]
      simp only [Integer.rowValue,eq,dyad,Nat.cast_zero,zero_div,add_zero] at plain ⊢
      exact plain
    simp only [if_neg t]
    exact plain
  rw [if_neg e]
  have u := endGain b s k a c i hs hb hk ht hi (fun he => e (Or.inl he))
  have t := hz.mpr u.1
  have other : f (if max 8 b<10 then 1 else 0)=f 1 := by split; rfl; exact (hf t (by omega)).symm
  rw [other,readReversed _ (gainSmall ..),Nat.add_sub_cancel,if_pos t,if_pos t]
  exact Integer.payDouble hv (hw t) (by omega) u.2 (binCap ..) (gainCap ..)
    ((Nat.le_add_right _ _).trans hp) ((Nat.le_add_left _ _).trans hp) r hr

-- LaneBound
theorem weightedLimitRow {u q b t i h : ℕ} {z : Count} (e : SlotBound u q b z t i h)
    (d : Convolve.Kernel) (r g : ℕ) (hi : i≠0) :
    (∑ j : Fin 12, (d j:ℚ)*price u q (b+1) (z.next q t i h) (laneIndex z.k r g t i j.val)) ≤
    dyad (Integer.weightedRow d (slotWord u q b z t i h) (t-z.k-g) r) := by
  let v := slotWord u q b z t i h
  have a : ∀ j : Fin 12, laneIndex z.k r g t i j.val ≤ 65 := by
    intro j; unfold laneIndex Lanes.nextLane;split <;> omega
  refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (e.limit _ (a j)) (Nat.cast_nonneg (d j))).trans (le_of_eq ?_)
  by_cases hr : r=0
  · simp only [Integer.weightedRow,laneIndex,hr,true_or,if_true,Radix.unpack]
    rw [dyadMul,Nat.cast_sum,sum_mul]
  simp only [Integer.weightedRow,laneIndex,hi,hr,or_self,if_false,Convolve.dot,dyad,Nat.cast_sum,
    Nat.cast_mul,sum_div,mul_div_assoc]
theorem zeroPiece {b s q r a c : ℕ} {z : Count} (F : Next)
    (hs : Integer.legalSlot (Integer.shape b) s) (hb : Integer.blocked s a c=false)
    (hk : z.k≠0) (ht : z.k+a+c≤6) :
    piece b s q r z.k a c z (Early.request q z) F 0 = flatTerm b s q z.k a c z F 0 := by
  have e := Early.valid q z (z.k+a+c) 0 (Or.inr (Or.inr rfl))
  simp only [piece,flatTerm,laneIndex,or_true,if_true,e,Bool.false_eq_true,if_false,div_one,
    Integer.scalar,if_neg (show ¬z.k+a+c≥7 by omega),if_neg hk,gainMass _ _ _ _ _ _ hs hb hk ht (Nat.zero_le _),
    sum_add_distrib,←sum_mul,Nat.cast_add,Nat.cast_sum,add_mul]

-- SlotPrice
def slotPrice (u q b s r a c : ℕ) (z : Count) (i : ℕ) :=
  if z.k+a+c≥7 ∨ z.k=0 then flatTerm b s q z.k a c z (price u q (b+1)) i
  else piece b s q r z.k a c z (Early.request q z) (price u q (b+1)) i
theorem slotBill {u q b s r a c i p : ℕ} {z : Count}
    (hs : VerifiedSize u q) (hq : q≤28) (hj : b<11) (h : soundCount q z) (e : Early.allowed b z)
    (hlaw : Integer.legalSlot (Integer.shape b) s) (hb : Integer.blocked s a c=false)
    (ht : z.k+a+c+z.x ≤ q) (hl : z.k+a+c+z.x+min z.y (q-(z.k+a+c)-z.x)<11)
    (hi : i≤z.k+a+c) (hr : r≤65)
    (hp : p*Integer.scalar (Integer.shape b) s z.k a c i ≤ 2^216) :
    let y := Integer.edge (max 8 b) (Integer.shape b) s z.k a c i p (slotWord u q b z (z.k+a+c) i)
    Integer.Tallied y (2^460) ∧ dyad p*slotPrice u q b s r a c z i ≤ Integer.cost y r := by
  have base := slotBound hs hq hj h e ht hl hi (v:=0) (Or.inl rfl)
  have nn : 0 ≤ dyad p := by unfold dyad; positivity
  by_cases flat : z.k+a+c≥7 ∨ z.k=0 ∨ i=0
  · have eq : slotPrice u q b s r a c z i = flatTerm b s q z.k a c z (price u q (b+1)) i := by
      unfold slotPrice
      split
      · rfl
      · have : i=0 := by omega
        subst i
        exact zeroPiece _ hlaw hb (by omega) (by omega)
    obtain ⟨t,m⟩ := Integer.flatEdge (j:=max 8 b) (f:=slotWord u q b z (z.k+a+c) i) base.size flat hp r
    rw [eq,flatTerm]
    exact ⟨t,le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (base.limit 0 (by decide)) (Nat.cast_nonneg _)) nn) m⟩
  have hn : i≠0 := by omega
  have hz : Early.request q z (z.k+a+c) i=true ↔ i<z.k+a+c := by
    rw [Early.request,action,decide_eq_true_eq];omega
  have alt (u1 : Early.request q z (z.k+a+c) i=true) := slotBound hs hq hj h e ht hl hi
    (v:=1) (Or.inr ⟨rfl,hz.mp u1⟩)
  obtain ⟨t,m⟩ := mixEdge (f:=slotWord u q b z (z.k+a+c) i)
    hlaw hb (show z.k≠0 by omega) (by omega) hi hn hj hr hz base.size
    (fun u1 => (alt u1).size) (fun u1 => (alt u1).same) hp
  refine ⟨t,le_trans (mul_le_mul_of_nonneg_left ?_ nn) m⟩
  have other : SlotBound u q b z (z.k+a+c) i (if Early.request q z (z.k+a+c) i then 1 else 0) := by
    split
    · exact alt (by assumption)
    · exact base
  simp only [slotPrice,if_neg (show ¬(z.k+a+c≥7 ∨ z.k=0) by omega),piece,Integer.rowValue,
    sum_add_distrib,←sum_div]
  have e1 := weightedLimitRow base (bins b s 0 z.k a c i) r 0 hn
  have e2 := weightedLimitRow other (gain b s z.k a c i) r 1 hn
  rw [show z.k+a+c-z.k=a+c by omega,Nat.sub_zero] at e1
  rw [show z.k+a+c-z.k=a+c by omega] at e2
  exact add_le_add (add_le_add e1 (div_le_div_of_nonneg_right e2 (by split <;> norm_num)))
    (mul_le_mul_of_nonneg_left (base.limit 0 (by decide)) (Nat.cast_nonneg _))

-- SlotSum
theorem slotNonneg (u q b s r a c : ℕ) (z : Count) (i : ℕ) : 0 ≤ slotPrice u q b s r a c z i := by
  unfold slotPrice
  split
  · exact mul_nonneg (Nat.cast_nonneg _) (posPrice ..)
  simp only [piece]
  refine add_nonneg (sum_nonneg fun j _ => add_nonneg (mul_nonneg (Nat.cast_nonneg _) (posPrice ..))
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (posPrice ..)) ?_))
    (mul_nonneg (Nat.cast_nonneg _) (posPrice ..))
  split <;> norm_num
theorem slotsExact {u q b s r a c : ℕ} {z : Count}
    (hs : Integer.legalSlot (Integer.shape b) s) (hb : Integer.blocked s a c=false)
    (ht : z.k+a+c≤28) :
    blockFee b s q r z.k a c z (Early.request q z) (price u q (b+1)) / (16*(radix b:ℚ))^(z.k+a+c) =
      (∑ i ∈ range (z.k+a+c+1), slotPrice u q b s r a c z i) / divCost b z.k a c := by
  by_cases h : z.k+a+c≥7 ∨ z.k=0
  · simp only [slotPrice,if_pos h]
    exact flatBill _ _ _ _ _ _ _ _ _ _ (by unfold Integer.legalSlot at hs;omega) ht h
  simp only [slotPrice,if_neg h]
  exact mixBill _ _ _ _ _ _ _ _ _ _ hs hb (by omega) (by omega)
def groupAt (u q b s a c p D : ℕ) (z : Count) :=
  Integer.Recover.groupDebt b (Integer.shape b) s z.k a c z.x z.y z.tx z.ty q p D
    (Integer.memo (Integer.uniform u q (10-b))) (Integer.memo (Integer.Recover.phase u q (10-b)))
theorem slotSum {u q b s r a c p D : ℕ} {z : Count}
    (hs : VerifiedSize u q) (hq : q≤28) (hj : b<11) (h : soundCount q z) (e : Early.allowed b z)
    (hlaw : Integer.legalSlot (Integer.shape b) s) (hb : Integer.blocked s a c=false)
    (ht : z.k+a+c+z.x ≤ q) (hl : z.k+a+c+z.x+min z.y (q-(z.k+a+c)-z.x)<11)
    (hr : r≤65) (ha : a+c≤6) (hd : 0<D) (hp : p≤4*D^(a+c)) :
    Integer.Tallied (groupAt u q b s a c p D z) (2^464) ∧
    ((p:ℚ)/(D:ℚ)^(a+c)) *
    (blockFee b s q r z.k a c z (Early.request q z) (price u q (b+1)) / (16*(radix b:ℚ))^(z.k+a+c)) ≤
      Integer.cost (groupAt u q b s a c p D z) r := by
  let t := z.k+a+c
  let den := Integer.divisor (Integer.shape b) z.k a c
  let m := Integer.ceil (p*Integer.S) (D^(a+c)*den)
  let f := fun i => Integer.edge (max 8 b) (Integer.shape b) s z.k a c i m (slotWord u q b z t i)
  have he : groupAt u q b s a c p D z = Integer.total3 f (t+1) := by
    simp only [groupAt,Integer.Recover.groupDebt,if_neg (not_le.mpr hl),Integer.memoEq]
    rfl
  have each (i : ℕ) (hi : i<t+1) : Integer.Tallied (f i) (2^460) ∧
      dyad m * slotPrice u q b s r a c z i ≤ Integer.cost (f i) r := by
    apply slotBill hs hq hj h e hlaw hb ht hl (Nat.le_of_lt_succ hi) hr
    exact Integer.weightedLimit _ _ _ _ _ _ _ _ (by omega) (Nat.le_of_lt_succ hi)
      hlaw hb ha (pow_pos hd _) hp
  have hsize : (t+1)*2^460 ≤ 2^464 :=
    (Nat.mul_le_mul_right _ (show t+1≤11 by unfold t;omega)).trans (by decide +kernel)
  obtain ⟨htal,hcost⟩ := Integer.tallySum f _ _ (hsize.trans_lt (by decide +kernel)) (fun i hi => (each i hi).1)
  rw [he,hcost r hr,slotsExact hlaw hb (by omega)]
  refine ⟨htal.weaken hsize,?_⟩
  have hd' : 0<den := divisorPos .. 
  have hround : (p:ℚ)/↑(D^(a+c)*den) ≤ dyad m := dyadUp _ _ (by positivity)
  refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_right hround
    (sum_nonneg fun i (_ : i ∈ range (t+1)) => slotNonneg u q b s r a c z i)) ?_)
  · unfold divCost den t
    rw [Nat.cast_mul,Nat.cast_pow]
    ring
  rw [mul_sum]
  exact sum_le_sum fun i hi => (each i (mem_range.mp hi)).2
#print axioms mixEdge
#print axioms slotSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Policy
