import Uniform2754PolicyCore
namespace Short2755.Primary.RootGame.Alias29.Reentry.Policy
open Finset Contacts PhysicalRanks Paths RateAudit Batch _root_.Alias29
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
set_option exponentiation.threshold 70000

-- PlainUpper
theorem fallbackBound (u q b : ℕ) (z : Count) (t i j : ℕ) (hi : i≤t) (ht : t≤q) :
    price u q (b+1) (z.next q t i 0) j ≤ fallback u q b z t i := by
  refine (underEnvelope _ _ _ _ _ (by simp [Count.next]) (by simp [Count.next];omega)).trans_eq ?_
  simp [envelope,fallback,reservePower,forwardPower,Count.next,show 11-(b+1)=10-b by omega]
theorem pieceBound (u b s q r k a c : ℕ) (z : Count) (tag : ℕ → ℕ → Bool) (i : ℕ)
    (hs : Integer.legalSlot (Integer.shape b) s) (hb : Integer.blocked s a c=false)
    (hk : k≠0) (ht : k+a+c≤6) (hq : k+a+c ≤ q) (hi : i ≤ k+a+c)
    (hn : tag (k+a+c) i=false) :
    piece b s q r k a c z tag (price u q (b+1)) i ≤
    (Integer.scalar (Integer.shape b) s k a c i:ℚ) * fallback u q b z (k+a+c) i := by
  simp only [piece,hn,Bool.false_eq_true,if_false,div_one,Integer.scalar,hk,
    show ¬ k+a+c≥7 by omega,binsMass,Nat.cast_add,Nat.cast_sum,add_mul,sum_mul]
  have e := fallbackBound u q b z (k+a+c) i
  refine add_le_add (sum_le_sum ?_) (mul_le_mul_of_nonneg_left (e _ hi hq) (by positivity))
  intro j _
  have h := (binsOrder b s k a c i j hs hb hk ht hi).1
  refine (add_le_add (mul_le_mul_of_nonneg_left (e _ hi hq) (by positivity))
      (mul_le_mul_of_nonneg_left (e _ hi hq) (by positivity))).trans_eq ?_
  rw [←add_mul,gain,Nat.cast_sub h];ring
theorem divisorPos (b k a c : ℕ) : 0 < Integer.divisor (Integer.shape b) k a c := by
  have h : 0 < FastRows.radix (Integer.shape b) := (limits (Integer.shape b)).1
  unfold Integer.divisor; split_ifs <;> positivity
theorem rawBound (u b s q r k a c : ℕ) (z : Count) (tag : ℕ → ℕ → Bool)
    (hs : Integer.legalSlot (Integer.shape b) s) (hb : Integer.blocked s a c=false)
    (ht : k+a+c ≤ 28) (hq : k+a+c ≤ q) (hn : ∀ i, tag (k+a+c) i=false) :
    blockFee b s q r k a c z tag (price u q (b+1)) / (16*(radix b:ℚ))^(k+a+c) ≤
    (∑ i ∈ range (k+a+c+1), (Integer.scalar (Integer.shape b) s k a c i:ℚ) *
      fallback u q b z (k+a+c) i) / divCost b k a c := by
  have hd : 0 ≤ divCost b k a c := by unfold divCost; positivity
  by_cases h : k+a+c≥7 ∨ k=0
  · rw [flatBill _ _ _ _ _ _ _ _ _ _ (by unfold Integer.legalSlot at hs;omega) ht h]
    refine div_le_div_of_nonneg_right (sum_le_sum fun i hi => ?_) hd
    exact mul_le_mul_of_nonneg_left (fallbackBound _ _ _ _ _ _ _ (by have := mem_range.mp hi;omega) hq)
      (by positivity : (0:ℚ) ≤ (Integer.scalar (Integer.shape b) s k a c i:ℚ))
  rw [mixBill _ _ _ _ _ _ _ _ _ _ hs hb (by omega) (by omega)]
  exact div_le_div_of_nonneg_right (sum_le_sum fun i hi => pieceBound _ _ _ _ _ _ _ _ _ _ _
    hs hb (by omega) (by omega) hq (Nat.le_of_lt_succ (mem_range.mp hi)) (hn i)) hd

-- PlainTail
theorem plainPrice (u b s q r k a c : ℕ) (z : Count) (tag : ℕ → ℕ → Bool)
    (hs : Integer.legalSlot (Integer.shape b) s) (hb : Integer.blocked s a c=false)
    (ht : k+a+c ≤ 28) (hq : k+a+c ≤ q) (hn : ∀ i, tag (k+a+c) i=false) :
    blockFee b s q r k a c z tag (price u q (b+1)) / (16*(radix b:ℚ))^(k+a+c) ≤
      (2:ℚ)^forwardPower z q (k+a+c) * dyad (Integer.plainTail (Integer.shape b) s k a c
        (Integer.memo (Integer.uniform u q (10-b)))) := by
  refine (rawBound u b s q r k a c z tag hs hb ht hq hn).trans ?_
  rw [Integer.plainTail]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (dyadCeil _ _ (divisorPos _ _ _ _)) (by positivity))
  rw [dyadSum,←mul_div_assoc,mul_sum,divCost]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [dyadMul,Integer.memoEq,fallback,mul_left_comm]

-- EnvelopeEntry
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage} {b u : ℕ} (o : Overlay b g)
theorem broadBound (hu : Width u) (hb : b < 11) (hq : Fintype.card H ≤ 28)
    (tag : ℕ → ℕ → Bool) (r a c : ℕ) (ha : a<29) (hc : c<29)
    (hn : ∀ i, tag (o.count.k+a+c) i=false) :
    normalizedEntry u b (Fintype.card H) o.count tag (price u (Fintype.card H) (b+1)) r a c ≤
    2^reservePower o.count * dyad (broadEntry u (Fintype.card H) b o.count.k a c) := by
  by_cases h : o.count.k+a+c ≤ Fintype.card H ∧ Integer.blocked (starts u b) a c=false
  · rw [entryFact _ _ _ _ _ _ _ _ _ h.1 h.2]
    have p := plainPrice u b (starts u b) (Fintype.card H) r o.count.k a c o.count tag
      (legalStarts hu b) h.2 (h.1.trans hq) h.1 hn
    refine (mul_le_mul_of_nonneg_left p (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right (coefUpper o hu hb hq a c ha hc)
      (by unfold dyad;positivity)).trans ?_
    simp only [broadEntry,h.2,Bool.false_eq_true,if_false]
    have e := factorCeil (Integer.coef (Integer.pair 1^(Fintype.card H-o.count.k)) a c)
      (Integer.plainTail (Integer.shape b) (starts u b) o.count.k a c
        (Integer.memo (Integer.uniform u (Fintype.card H) (10-b))))
      (2048^(a+c)) (o.count.ty+o.count.tz) (forwardPower o.count (Fintype.card H) (o.count.k+a+c))
      (reservePower o.count) (by positivity) (by unfold forwardPower reservePower;omega)
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using e
  simp only [Integer.blocked,decide_eq_false_iff_not] at h
  simp only [normalizedEntry,h,if_false]
  unfold dyad;positivity

-- EnvelopeSum
theorem underBroad {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage} {b u : ℕ}
    (o : Overlay b g) (hu : Width u) (hb : b < 11) (hq : Fintype.card H ≤ 28) (r : ℕ) :
    blockSum u b (Fintype.card H) o.count (fun _ _ => false)
      (price u (Fintype.card H) (b+1)) r ≤ envelope u (Fintype.card H) b o.count := by
  have e := truncSum u b _ r o.count (fun _ _ => false) (price u (Fintype.card H) (b+1)) hq (fun _ _ => True)
  simp only [if_true] at e
  rw [matrixEq o hu hb hq,e,envelopeSum _ _ _ _ hb]
  refine sum_le_sum fun c hc => sum_le_sum fun a ha =>
    broadBound o hu hb hq _ _ _ _ ?_ ?_ (fun _ => rfl)
  · simp only [mem_range,inner] at ha;split_ifs at ha <;> omega
  · simp only [mem_range,outer] at hc;split_ifs at hc <;> omega

-- RareBound
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage} {b u : ℕ} (o : Overlay b g)
theorem rareBound (hu : Width u) (hb : b < 11) (hq : Fintype.card H ≤ 28)
    (tag : ℕ → ℕ → Bool) (r : ℕ) (hh : validTag o.count.k tag) :
    (∑ c ∈ range 29, ∑ a ∈ range 29,
      if 7 ≤ a+c then normalizedEntry u b (Fintype.card H) o.count tag
        (price u (Fintype.card H) (b+1)) r a c else 0) ≤
    dyad (rarePayment u (Fintype.card H) b o.count) := by
  by_cases h : 7 ≤ Fintype.card H-o.count.k
  · rw [truncSum _ _ _ _ _ _ _ hq (fun a c => 7 ≤ a+c),rareExpansion _ _ _ _ h]
    refine sum_le_sum fun c hc => sum_le_sum fun a ha => ?_
    by_cases e : 7 ≤ a+c
    · rw [if_pos e,if_neg (not_lt.mpr e)]
      refine broadBound o hu hb hq _ _ _ _ ?_ ?_ (fun i => hh _ i (Or.inl (by omega)))
      · simp only [mem_range,inner] at ha;split_ifs at ha <;> omega
      · simp only [mem_range,outer] at hc;split_ifs at hc <;> omega
    simp [e,lt_of_not_ge e]
  refine le_trans (le_of_eq (b:=(0:ℚ)) ?_) (by unfold dyad;positivity)
  apply sum_eq_zero
  intro c _
  apply sum_eq_zero
  intro a _
  split
  · apply entryZero; omega
  rfl

-- RareSize
theorem rareSize {u b q : ℕ} {z : Count} (hs : VerifiedSize u q) (hb : b<11)
    (h : soundCount q z) : rarePayment u q b z ≤ 2^246 := by
  have hm : reservePower z ≤ 6 := by unfold reservePower;unfold soundCount at h;omega
  unfold rarePayment
  suffices bound : Integer.rare u q b z.k (Integer.memo (Integer.uniform u q (10-b))) ≤ 2^240 from
    (Nat.mul_le_mul bound (Nat.pow_le_pow_right (by decide : 0<2) hm)).trans (by decide +kernel)
  by_cases e : b=0
  · subst b
    simp [Integer.rare,Integer.start,Integer.summ]
  have hk : z.k≤q := by unfold soundCount at h;omega
  have hh := (hs b (by omega) (by omega)).2 z.k hk
  rw [show 11-b=10-b+1 by omega,Integer.uniform,show 10-(10-b)=b by omega] at hh
  refine le_trans ?_ hh.le
  unfold Integer.rare Integer.broad
  dsimp only
  split
  · exact Nat.zero_le _
  simp only [Integer.summed]
  apply sum_le_sum
  intro c _
  apply sum_le_sum
  intro a _
  by_cases he : Integer.blocked (Integer.start u b) a c=true
  · simp [he]
  simp only [he,Bool.false_eq_true,or_false,if_false]
  split <;> omega
#print axioms underBroad
#print axioms rareBound
#print axioms rareSize
end
end Short2755.Primary.RootGame.Alias29.Reentry.Policy
