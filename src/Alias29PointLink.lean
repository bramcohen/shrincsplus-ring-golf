import Alias29Point
namespace Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 14000
def unitScale : ℚ := (39*135*255^15*16773*4002*745)/(2^96*29*Integer.zm:ℚ)
theorem scalePos : 0 < unitScale := by decide +kernel
theorem sameCell : Integer.cellNum = Saturate.cellNum := by
  funext k r sq
  by_cases h : k ≥ 4
  · simp only [Integer.cellNum,Saturate.cellNum,h,if_true];rfl
  interval_cases k <;> rfl
def project (v : Integer.Five) : Saturate.Five := ⟨v.a,v.b,v.c,v.d,v.e⟩
theorem projectBatch (f : ℕ → ℕ) (l : List ℕ) :
    project (Integer.batch f l) = Saturate.batch f l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change project (Integer.push a (Integer.batch f l)) = Saturate.push a (Saturate.batch f l)
    rw [← ih]
    rfl
theorem amountEq (k l z h : ℕ) (sq : Bool) :
    Integer.amount k l z h sq = Saturate.amount k l z h sq := by
  rw [Integer.amount,sameCell,Saturate.amount,Saturate.eval,← projectBatch];rfl

theorem ratioEq (q k r : ℕ) (hk : k ≠ 0) :
    unitScale * ratio q k * Lanes.factor r =
    ((Integer.top 16 q:ℚ)*2^16)/(Integer.bot 16 k*2^r) := by
  have h : 0 < Integer.zm := by decide +kernel
  have kh : 0 < k := Nat.pos_of_ne_zero hk
  simp only [unitScale,ratio,Lanes.factor,Moment.width,Integer.top,Integer.bot,
    if_true,max_eq_left (show 1 ≤ k by omega),Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp
  ring

def termPoint (q : ℕ) (z : Count) (i : ℕ) :=
  let l := pastCount q z
  Integer.point z.k (Integer.amount z.k l z.z z.tz false)
    (Integer.amount z.k l z.z z.tz true * Integer.top 16 q * 2^16)
    (Integer.denom*2048^(l+z.z)) (Integer.bot 16 z.k) i

theorem pointLink (q : ℕ) (z : Count) (i : ℕ) :
    endPrice q unitScale z i / unitScale ≤ dyad (termPoint q z i) := by
  unfold termPoint
  dsimp only
  have t : 0 < Integer.denom := by decide +kernel
  have h : 0 < Integer.zm := by decide +kernel
  have n : 0 < Integer.bot 16 z.k := by unfold Integer.bot; positivity
  refine le_trans (le_of_eq ?_) (pointUpper _ _ _ _ _ _ (by positivity) n)
  have hc := scalePos
  have hm : 0 ≤ quoteRate q z false := by unfold quoteRate; positivity
  have hd : 0 ≤ quoteRate q z true * ratio q z.k * Lanes.factor i := by
    unfold quoteRate ratio Lanes.factor Moment.width
    positivity
  have he : quoteRate q z false =
      (Integer.amount z.k (pastCount q z) z.z z.tz false:ℚ) /
      (↑(Integer.denom * 2048^(pastCount q z+z.z):ℕ):ℚ) := by
    rw [amountEq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rfl
  rw [normalizedPoint,endPrice]
  by_cases hx : i=0 ∨ z.k=0
  · rw [if_pos hx,if_pos hx,mul_div_cancel_right₀ _ hc.ne',he]
  · skip
    rw [if_neg hx,if_neg hx,
      (show quote (quoteRate q z false) (quoteRate q z true * ratio q z.k * Lanes.factor i) unitScale =
        unitScale * quote (quoteRate q z false)
        (unitScale*(quoteRate q z true*ratio q z.k*Lanes.factor i)) 1 by
        simpa only [mul_one] using quoteScale hm hd (show (0:ℚ) ≤ 1 by norm_num) hc),
      mul_div_cancel_left₀ _ hc.ne',he]
    congr 1
    rw [show unitScale*(quoteRate q z true*ratio q z.k*Lanes.factor i) =
      quoteRate q z true*(unitScale*ratio q z.k*Lanes.factor i) by ring,ratioEq _ _ _ (by simp at hx;tauto)]
    simp only [quoteRate,amountEq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      show Integer.denom = Saturate.denom by rfl]
    ring
#print axioms pointLink
end
end Short2755.Primary.RootGame.Alias29.Reentry
