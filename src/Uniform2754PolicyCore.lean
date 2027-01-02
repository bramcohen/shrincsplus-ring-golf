import Alias29CertPlan
import Uniform2754Suffix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Policy
open Finset Contacts PhysicalRanks Paths RateAudit Batch _root_.Alias29
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
set_option exponentiation.threshold 70000

-- CandidatePlan
def precise (u q b : ℕ) (s : Count) (i : ℕ) :=
  dyad (Radix.unpack Integer.B (Integer.Recover.phase u q (11-b) s.loc) i)
instance (b : ℕ) (s : Count) : Decidable (Early.allowed b s) := by unfold Early.allowed;infer_instance

-- CandidatePlan
def price (u q b : ℕ) (s : Count) (i : ℕ) :=
  if b=11 then max 0 (endPrice q unitScale s i / unitScale) else
  if Early.allowed b s then min (precise u q b s i) (envelope u q b s)
  else envelope u q b s
def candidatePlan : Plan := fun k i => price (Event.width k) (i.val+1)
theorem posPrecise (u q b : ℕ) (s : Count) (i : ℕ) : 0 ≤ precise u q b s i := by
  unfold precise dyad; positivity
theorem posEnvelope (u q b : ℕ) (s : Count) : 0 ≤ envelope u q b s := by
  unfold envelope dyad; positivity
theorem posPrice (u q b : ℕ) (s : Count) (i : ℕ) : 0 ≤ price u q b s i := by
  unfold price
  split
  · exact le_max_left _ _
  split
  · exact le_min (posPrecise ..) (posEnvelope ..)
  exact posEnvelope ..
theorem underEnvelope (u q b : ℕ) (s : Count) (i : ℕ)
    (hz : s.tz ≤ s.z) (hk : s.k+s.z ≤ q) : price u q b s i ≤ envelope u q b s := by
  unfold price
  split
  · subst b
    apply max_le (posEnvelope ..)
    rw [div_le_iff₀ scalePos,mul_comm]
    exact broadTerminal u q s hz (by unfold pastCount;omega) i
  split
  · exact min_le_right _ _
  exact le_rfl
theorem underPrecise (u q b : ℕ) (s : Count) (i : ℕ)
    (hs : s.fits) (hz : s.tz ≤ s.z) (hl : Early.allowed b s) (hi : i ≤ 65) :
    price u q b s i ≤ precise u q b s i := by
  unfold price
  split
  · subst b
    apply max_le (posPrecise ..)
    rw [div_le_iff₀ scalePos,mul_comm]
    exact stopValue q s hs hz i hi
  exact min_le_left _ _
theorem planFromSteps
    (h : ∀ k i b, b < 11 → Step (Fin (i.val+1)) (Event.width k) b
      (candidatePlan k i b) (candidatePlan k i (b+1))) : Certified candidatePlan where
  nz := fun _ _ _ _ _ _ => posPrice ..
  step := h
  last := by
    intro k i z j _
    unfold candidatePlan price
    rw [if_pos rfl]
    exact le_max_right _ _

-- InitialScore
theorem basePrice (u q k i : ℕ) (h : baseFits u q) (hk : k ≤ q) (hi : i < 66) :
    price u q 0 (zeroState k) i ≤ dyad (Radix.unpack Integer.B (Integer.Recover.launch u q k) i) := by
  rw [Integer.Recover.launch]
  unfold price
  rw [if_neg (by decide : (0:ℕ)≠11)]
  by_cases t : 11 ≤ k
  · rw [if_pos t,if_neg (show ¬ Early.allowed 0 (zeroState k) by simp [Early.allowed,zeroState,not_lt.mpr t]),Integer.merged _ _ (h k hk t) hi]
    simp [envelope,reservePower,zeroState]
  rw [if_neg t,if_pos (show Early.allowed 0 (zeroState k) by simp [Early.allowed,zeroState,lt_of_not_ge t]),Integer.memoEq]
  apply le_trans (min_le_left _ _)
  simp [precise,Count.loc,Integer.tagKey,zeroState]
theorem initialBill (u q i : ℕ) (h : baseFits u q) (hi : i < 66) :
    (∑ k ∈ range (q+1), (q.choose k:ℚ) * (((u-1:ℕ):ℚ)^(q-k) * price u q 0 (zeroState k) i))
    ≤ dyad (Integer.Recover.finishAt u q i) := by
  rw [Integer.Recover.finishAt,Integer.summed,dyad,Nat.cast_sum,Finset.sum_div]
  apply sum_le_sum
  intro k hk
  have he := basePrice u q k i h (Nat.le_of_lt_succ (mem_range.mp hk)) hi
  rw [Integer.atShift,Integer.chooseEq,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,mul_assoc,mul_div_assoc,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)

-- SharedPhase
theorem futureSame (u q b : ℕ) :
    price (Integer.firstWidth u b) q (b+1) = price u q (b+1) := by
  by_cases h : b≤1
  · simp [Integer.firstWidth,h]
  funext s i
  unfold price precise envelope
  rw [Integer.Recover.shared _ u q _ (by omega),uniformSame _ u q _ (by omega)]

-- EntrySize
def VerifiedSize (u q : ℕ) :=
  ∀ j, 1 ≤ j → j ≤ 10 → Early.safe q j (Integer.Recover.phase u q (11-j)) ∧
    Integer.singleSafe q (Integer.uniform u q (11-j))
theorem nextWord {u q j : ℕ} {s : Count} (h : VerifiedSize u q) (hj : 1≤j) (hl : j ≤ 11)
    (hc : soundCount q s) (he : Early.allowed j s) (hq : q≤28) :
    Integer.narrow (Integer.Recover.phase u q (11-j) s.loc) := by
  by_cases hn : j = 11
  · subst j
    change Integer.narrow (Integer.stopAt q s.loc)
    unfold Integer.stopAt
    rw [inspectLoc (countFits hc hq)]
    simp only [canonEq]
    exact Integer.narrowTerminal _ _ _ _ _ hc.2.2.2.1
  have e := Early.word hc he (h j hj (by omega)).1
  exact ⟨Integer.wordSmall e,Integer.digitSmall e⟩

-- SafetyBundle
def safeAt (q u d : ℕ) := Early.safe q (11-d) (Integer.Recover.phase u q d) ∧
    Integer.singleSafe q (Integer.uniform u q d)
structure SizeBundle (q : ℕ) : Prop where
  s1 : safeAt q 16 1
  s2 : safeAt q 16 2
  s3 : safeAt q 16 3
  s4 : safeAt q 16 4
  s5 : safeAt q 16 5
  s6 : safeAt q 16 6
  s7 : safeAt q 16 7
  s8 : safeAt q 16 8
  s9 : safeAt q 16 9
  a : safeAt q 16 10
  b : safeAt q 32 10
  c : safeAt q 64 10
theorem bundleOf {q : ℕ}
    (h : safeAt q 16 1 ∧ safeAt q 16 2 ∧ safeAt q 16 3 ∧ safeAt q 16 4 ∧
         safeAt q 16 5 ∧ safeAt q 16 6 ∧ safeAt q 16 7 ∧ safeAt q 16 8 ∧
         safeAt q 16 9 ∧ safeAt q 16 10 ∧ safeAt q 32 10 ∧ safeAt q 64 10) :
    SizeBundle q :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩
theorem bundleVerified {q u : ℕ} (h : SizeBundle q) (hu : Width u) : VerifiedSize u q := by
  intro j hl hh
  by_cases e : j=1
  · subst j
    rcases hu with rfl|rfl|rfl
    · exact h.a
    · exact h.b
    · exact h.c
  rw [Integer.Recover.shared u 16 _ _ (by omega),uniformSame u 16 _ _ (by omega)]
  have hj : 2≤j := by omega
  interval_cases j
  · exact h.s9
  · exact h.s8
  · exact h.s7
  · exact h.s6
  · exact h.s5
  · exact h.s4
  · exact h.s3
  · exact h.s2
  · exact h.s1
theorem smallAt {q u d : ℕ} (hq : q≤6) (hu : Width u) (hd : d≤10)
    (h : Early.safe q (11-d) (Integer.Recover.phase u q d)) : safeAt q u d := by
  refine ⟨h,?_⟩
  have e := Integer.shortAll q hq
  rcases hu with rfl|rfl|rfl
  · exact e.1 d hd
  · exact e.2.1 d hd
  · exact e.2.2 d hd

-- TailSize
theorem nextUniform {u q b : ℕ} (h : VerifiedSize u q) (hb : b<11) :
    Integer.singleSafe q (Integer.memo (Integer.uniform u q (10-b))) := by
  intro i hi
  rw [Integer.memoEq]
  by_cases t : b=10
  · subst b;exact Integer.baseSafe u q i hi
  rw [show 10-b=11-(b+1) by omega]
  exact (h (b+1) (by omega) (by omega)).2 i hi

-- EdgeFuture
def slotWord (u q b : ℕ) (z : Count) (t i h : ℕ) :=
  Integer.Recover.phase u q (10-b) (z.next q t i h).loc
structure SlotBound (u q b : ℕ) (z : Count) (t i h : ℕ) : Prop where
  size : Integer.narrow (slotWord u q b z t i h)
  limit : ∀ r ≤ 65, price u q (b+1) (z.next q t i h) r ≤
    dyad (Radix.unpack Integer.B (slotWord u q b z t i h) r)
  same : b=10 → slotWord u q b z t i h = slotWord u q b z t i 0
theorem slotBound {u q b t i v : ℕ} {z : Count}
    (hs : VerifiedSize u q) (hq : q≤28) (hb : b<11) (h : soundCount q z) (e : Early.allowed b z)
    (ht : t+z.x ≤ q) (hl : t+z.x+min z.y (q-t-z.x)<11) (hi : i ≤ t)
    (hv : v=0 ∨ (v=1 ∧ i<t)) : SlotBound u q b z t i v := by
  obtain ⟨el,sc⟩ := Early.advance h e ht hl hi hv
  have fit := countFits sc hq
  have eq : 11-(b+1)=10-b := by omega
  constructor
  · unfold slotWord
    rw [←eq]
    exact nextWord hs (by omega) (by omega) sc el hq
  · intro r hr
    unfold slotWord
    rw [←eq]
    exact underPrecise _ _ _ _ _ fit sc.2.2.2.1 el hr
  · intro he
    have f0 := countFits (Early.advance h e ht hl hi (v:=0) (Or.inl rfl)).2 hq
    subst b
    change Integer.stopAt q (z.next q t i v).loc = Integer.stopAt q (z.next q t i 0).loc
    unfold Integer.stopAt
    rw [inspectLoc fit,inspectLoc f0]
    rfl
#print axioms planFromSteps
#print axioms initialBill
#print axioms bundleVerified
#print axioms slotBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Policy
