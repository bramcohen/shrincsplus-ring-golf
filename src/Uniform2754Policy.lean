import Uniform2754PolicySlots
import Uniform2754PolicyBroad
namespace Short2755.Primary.RootGame.Alias29.Reentry.Policy
open Finset Contacts PhysicalRanks Paths RateAudit Batch _root_.Alias29
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
set_option exponentiation.threshold 70000

-- TailBill
theorem groupBill {u q b s r a c p D : ℕ} {z : Count}
    (hs : VerifiedSize u q) (hq : q≤28) (hj : b<11) (h : soundCount q z) (e : Early.allowed b z)
    (hlaw : Integer.legalSlot (Integer.shape b) s) (hb : Integer.blocked s a c=false)
    (ht : z.k+a+c+z.x ≤ q) (hr : r≤65) (ha : a+c≤6) (hd : 0<D) (hp : p≤4*D^(a+c)) :
    Integer.Tallied (groupAt u q b s a c p D z) (2^464) ∧
    ((p:ℚ)/(D:ℚ)^(a+c)) *
    (blockFee b s q r z.k a c z (Early.request q z) (price u q (b+1)) / (16*(radix b:ℚ))^(z.k+a+c)) ≤
      Integer.cost (groupAt u q b s a c p D z) r := by
  by_cases hl : z.k+a+c+z.x+min z.y (q-(z.k+a+c)-z.x)<11
  · exact slotSum hs hq hj h e hlaw hb ht hl hr ha hd hp
  have hn (i : ℕ) : Early.request q z (z.k+a+c) i=false := by
    rw [Early.request,action,decide_eq_false_iff_not];omega
  have ht' : z.k+a+c≤q := by omega
  have hh := plainPrice u b s q r z.k a c z (Early.request q z) hlaw hb (ht'.trans hq) ht' hn
  have t := tailSafe hlaw hb ht' hq (nextUniform hs hj)
  have z1 : forwardPower z q (z.k+a+c)≤3 := by unfold forwardPower;unfold soundCount at h;omega
  obtain ⟨sz,val⟩ := roundTail p _ _ _ (pow_pos hd _) hp t z1
  simp only [groupAt,Integer.Recover.groupDebt,if_pos (le_of_not_gt hl),Integer.fixedCost]
  rw [Nat.cast_pow] at val
  exact ⟨Integer.fixedTally sz,le_trans (mul_le_mul_of_nonneg_left hh (by positivity)) val⟩

-- NearGrid
section
def nearFee (u q b r : ℕ) (z : Count) (a c : ℕ) :=
  if 7 ≤ a+c then 0 else normalizedEntry u b q z (Early.request q z) (price u q (b+1)) r a c
def debtAt (u q b : ℕ) (z : Count) (a c : ℕ) : Integer.Triple :=
  let p := Integer.coef (rawPoly u b q z) a c
  if p=0 ∨ Integer.blocked (starts u b) a c then ⟨0,0,0⟩ else
    groupAt u q b (starts u b) a c p (den u b) z
theorem rowCap (s q : ℕ) (z : Count) : rowN s q z≤7 := by unfold rowN;split <;> omega
theorem colCap (s q : ℕ) (z : Count) (c : ℕ) : colN s q z c≤7 := by unfold colN;split <;> omega
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage} {b u : ℕ} (o : Overlay b g)
local notation "Q" => Fintype.card H
theorem nearSupport (hu : Width u) (hb : b<11) (hq : Q ≤ 28) (r a c : ℕ)
    (ha : a<29) (hc : c<29) (hn : nearFee u Q b r o.count a c ≠ 0) :
    c < rowN (starts u b) Q o.count ∧ a < colN (starts u b) Q o.count c := by
  unfold nearFee at hn
  split at hn
  · contradiction
  by_cases hp : Integer.coef (rawPoly u b Q o.count) a c = 0
  · simp [normalizedEntry,hp] at hn
  have h := supportCoef o hu hb hq a c ha hc hp
  unfold normalizedEntry at hn
  dsimp only at hn
  split at hn
  · unfold rowN colN;split_ifs <;> omega
  contradiction
theorem nearCell (hu : Width u) (hb : b<11) (hq : Q≤28) (hs : VerifiedSize u Q)
    (e : Early.allowed b o.count) (r a c : ℕ) (hr : r≤65) (ha : a<colN (starts u b) Q o.count c)
    (hc : c<rowN (starts u b) Q o.count) :
    Integer.Tallied (debtAt u Q b o.count a c) (2^464) ∧
      nearFee u Q b r o.count a c ≤ Integer.cost (debtAt u Q b o.count a c) r := by
  have hc' := hc.trans_le (rowCap ..)
  have ha' := ha.trans_le (colCap ..)
  have lim : a+c≤6 := by unfold colN at ha;split at ha <;> omega
  simp only [nearFee,if_neg (show ¬7≤a+c by omega),debtAt]
  split
  next h =>
    refine ⟨Integer.fixedTally (Nat.zero_le _),?_⟩
    rw [Integer.fixedCost]
    rcases h with h|h
    · simp [normalizedEntry,h,dyad]
    rw [entryZero _ _ _ _ _ _ _ _ _ (by simp [h])]
    simp [dyad]
  next h =>
    obtain ⟨hp,hx⟩ := not_or.mp h
    have hx' := Bool.eq_false_iff.mpr hx
    have ht := (supportCoef o hu hb hq a c (by omega) (by omega) hp).1
    rw [entryFact _ _ _ _ _ _ _ _ _ (by omega) hx']
    exact groupBill hs hq hb (soundOverlay o) e (legalStarts hu b) hx' ht hr lim
      (rateInfo hu hb).1 (smallCoef o hu hb hq a c lim)
end

-- GridSum
section
def nearRow (u q b : ℕ) (z : Count) (c : ℕ) :=
  Integer.total3 (fun a => debtAt u q b z a c) (colN (starts u b) q z c)
def nearTotal (u q b : ℕ) (z : Count) :=
  Integer.total3 (nearRow u q b z) (rowN (starts u b) q z)
theorem partialPay {n r m M : ℕ} (f : ℕ → ℚ) (v : ℕ → Integer.Triple)
    (hn : n ≤ 7) (hr : r ≤ 65) (hm : 7*m≤M) (hM : M<Integer.B)
    (h : ∀ i<n, Integer.Tallied (v i) m ∧ f i ≤ Integer.cost (v i) r)
    (hz : ∀ i<29, f i≠0 → i<n) :
    Integer.Tallied (Integer.total3 v n) M ∧
    (∑ i ∈ range 29, f i) ≤ Integer.cost (Integer.total3 v n) r := by
  have h1 := (Nat.mul_le_mul_right m hn).trans hm
  obtain ⟨t,e⟩ := Integer.tallySum v n m (h1.trans_lt hM) fun i hi => (h i hi).1
  refine ⟨t.weaken h1,?_⟩
  have eq : ∑ i ∈ range n, f i = ∑ i ∈ range 29, f i := by
    apply sum_subset (range_mono (by omega))
    intro i hi hu
    exact Classical.byContradiction fun he => hu (mem_range.mpr (hz i (mem_range.mp hi) he))
  rw [←eq,e r hr]
  exact sum_le_sum fun i hi => (h i (mem_range.mp hi)).2
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage} {b u : ℕ} (o : Overlay b g)
local notation "Q" => Fintype.card H
theorem nearBound (hu : Width u) (hb : b<11) (hq : Q≤28) (hs : VerifiedSize u Q)
    (e : Early.allowed b o.count) (r : ℕ) (hr : r≤65) :
    Integer.Tallied (nearTotal u Q b o.count) (2^470) ∧
    (∑ c ∈ range 29, ∑ a ∈ range 29, nearFee u Q b r o.count a c) ≤
      Integer.cost (nearTotal u Q b o.count) r := by
  apply partialPay (m:=2^467) _ _ (rowCap ..) hr (by decide +kernel) (by decide +kernel)
  · intro c hc
    have hc' : c<29 := (hc.trans_le (rowCap ..)).trans (by decide)
    apply partialPay (m:=2^464) _ _ (colCap ..) hr (by decide +kernel) (by decide +kernel)
    · exact fun a ha => nearCell o hu hb hq hs e r a c hr ha hc
    exact fun a ha hn => (nearSupport o hu hb hq r a c ha hc' hn).2
  intro c hc hn
  by_contra he
  apply hn
  apply sum_eq_zero
  intro a ha
  exact Classical.byContradiction fun ha' => he (nearSupport o hu hb hq r a c (mem_range.mp ha) hc ha').1
end

-- GridBill
section
def billed (u q b : ℕ) (z : Count) :=
  Integer.plus ⟨rarePayment u q b z,0,0⟩ (nearTotal u q b z)
theorem billedEq (u q b : ℕ) (z : Count) :
    Integer.finish (billed u q b z) =
    Integer.Recover.fastStep u q b z.k z.x z.y z.z z.tx z.ty z.tz
      (Integer.memo (Integer.uniform u q (10-b))) (Integer.memo (Integer.Recover.phase u q (10-b))) := by
  simp only [billed,Integer.plus,zero_add]
  rfl
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage} {b u : ℕ} (o : Overlay b g)
local notation "Q" => Fintype.card H
theorem gridBill (hu : Width u) (hb : b<11) (hq : Q≤28) (hs : VerifiedSize u Q)
    (e : Early.allowed b o.count) (r : ℕ) (hr : r≤65) :
    blockSum u b Q o.count (Early.request Q o.count) (price u Q (b+1)) r ≤
      dyad (Radix.unpack Integer.B (Integer.finish (billed u Q b o.count)) r) := by
  have high := rareBound o hu hb hq _ r (Early.valid Q o.count)
  obtain ⟨ht,low⟩ := nearBound o hu hb hq hs e r hr
  have he := Integer.fixedTally (rareSize hs hb (soundOverlay o))
  obtain ⟨h1,h2⟩ := Integer.tallyAdd he ht (by decide +kernel)
  refine le_trans ?_ (Integer.tallyFinish (h1.weaken (by decide +kernel)) r hr)
  rw [h2 r hr,Integer.fixedCost,matrixEq o hu hb hq]
  refine le_trans (le_of_eq ?_) (add_le_add high low)
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro c _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro a _
  unfold nearFee
  split <;> simp
theorem wordBill {q : ℕ} {z : Count} (u : ℕ) (hb : b<11) (h : z.fits) :
    Integer.Recover.phase u q (11-b) z.loc = Integer.finish (billed (Integer.firstWidth u b) q b z) := by
  rw [show 11-b=10-b+1 by omega,Integer.Recover.phase,show 10-(10-b)=b by omega,
    show 11-(10-b)=b+1 by omega,Integer.Recover.fastAt,inspectLoc h]
  simp only [canonEq,billedEq]
  have same : Integer.Recover.phase (Integer.firstWidth u (b+1)) q (10-b) =
      Integer.Recover.phase (Integer.firstWidth u b) q (10-b) := by
    by_cases h : b=0
    · subst b;rfl
    exact Integer.Recover.shared _ _ _ _ (by omega)
  rw [same]
  have uni : Integer.uniform (Integer.firstWidth u (b+1)) q (10-b) =
      Integer.uniform (Integer.firstWidth u b) q (10-b) := by
    by_cases h : b=0
    · subst b;rfl
    exact uniformSame _ _ _ _ (by omega)
  rw [uni]
end

-- CertPlan
theorem actualStep {H : Type} [Fintype H] [DecidableEq H] {b u : ℕ}
    (hu : Width u) (hb : b < 11) (hq : Fintype.card H ≤ 28)
    (hs : ∀ v, Width v → VerifiedSize v (Fintype.card H)) :
    Step H u b (price u (Fintype.card H) b) (price u (Fintype.card H) (b+1)) := by
  intro g o r hr
  have broad := underBroad o hu hb hq r
  have off : validTag o.count.k (fun _ _ => false) := fun _ _ _ => rfl
  rw [price,if_neg (show b≠11 by omega)]
  split
  next e =>
    by_cases small : precise u (Fintype.card H) b o.count r ≤ envelope u (Fintype.card H) b o.count
    · rw [min_eq_left small]
      have valid := Early.valid (Fintype.card H) o.count
      refine ⟨_,valid,?_⟩
      refine (widthMono o hu hb hq _ valid (price u (Fintype.card H) (b+1)) (posPrice u _ _) r).trans ?_
      rw [precise,wordBill u hb (countFits (soundOverlay o) hq)]
      have h := gridBill o (firstValid hu b) hb hq (hs _ (firstValid hu b)) e r hr
      rw [futureSame] at h
      exact h
    rw [min_eq_right (le_of_not_ge small)]
    exact ⟨_,off,broad⟩
  exact ⟨_,off,broad⟩
theorem certifiedFromSizes (hs : ∀ i : Fin 28, SizeBundle (i.val+1)) : Certified candidatePlan := by
  apply planFromSteps
  intro k i b hb
  unfold candidatePlan
  have h := @actualStep (Fin (i.val+1)) _ _ b (Event.width k) (widthOK k) hb (by rw [Fintype.card_fin];omega) (by
    rw [Fintype.card_fin]
    exact fun _ hu => bundleVerified (hs i) hu)
  rw [Fintype.card_fin] at h
  exact @h
#print axioms gridBill
#print axioms actualStep
#print axioms certifiedFromSizes
end
end Short2755.Primary.RootGame.Alias29.Reentry.Policy
