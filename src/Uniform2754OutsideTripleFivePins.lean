import Uniform2754OutsideTripleExceptionBind
import Uniform2754OutsideTripleExceptionGroup
import Uniform2754OutsideTripleLoadBandBlocked
import Uniform2754OutsideTripleFiveLocal
import Uniform2754OutsideTripleExceptionSkip
import Uniform2754OutsideTripleLoadBandSynthetic
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
noncomputable section
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3400000
set_option maxRecDepth 25000

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}

/-- Up to four simultaneous prescribed helper tickets. Each ticket may
spoil a block of adjacent probes, irrespective of its conditional law. -/
theorem manyOffers (F : Finset (Fin n)) (nn : ∀ a, 0 ≤ W a) (price : OtherRates k t r W F)
    (lo : 2 ≤ F.card) (hi : F.card ≤ 4) (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r ∧ allOffered k t r F a) ≤
      F.card/64 * mass W (allOffered k t r F) := by
  apply aggregateOffers nn price
  intro v U used pos pin rates
  have apart : Apart k t r v F := by
    intro i hi b z hb hz le hit
    exact blockedLate (x:=v i) (usedAlias _ _ (used i hi)) hb hz le hit
  have pay := omitContinue certified pos apart (fun ok => otherRow pos rates ok)
    0 0 .start le_rfl F (by exact Subset.rfl) hi
  have fee : (certified.fee F.card 0 0:ℚ) ≤ (scale:ℚ) * (F.card/64) := by
    have cap : (64:ℚ) * certified.fee F.card 0 0 ≤ F.card * (scale:ℚ) := by
      exact_mod_cast certified.initial F.card lo hi
    linarith only [cap]
  apply le_of_mul_le_mul_left _ (by unfold scale; positivity : (0:ℚ) < scale)
  rw [←mul_assoc,←emptyHistory k t r U]
  refine le_trans ?_ (pay.trans (mul_le_mul_of_nonneg_right fee
    (sum_nonneg (fun _ _ => ite_nonneg (pos _) le_rfl))))
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold mass
  apply sum_le_sum
  intro a _
  split
  · rename_i event
    by_cases weight : U a = 0
    · simp [weight]
    have yes : omitPending v F F k t r univ [] 0 0 a := by
      refine ⟨by simp [realizes],?_⟩
      intro b _ hb clear
      obtain ⟨e,he,hit,i,here⟩ := denseCover event ht hn hb
      refine ⟨e,he,hit,Or.inl rfl,i,mem_sdiff.mpr ⟨mem_univ _,?_⟩,here⟩
      intro paid
      have eq : a i = v i := by by_contra ne; exact weight (pin i paid a ne)
      rw [eq] at here
      exact clear i paid ⟨e,he,hit,here⟩
    rw [if_pos yes]
  exact ite_nonneg (pos a) le_rfl
end
noncomputable section
open Finset Contacts Batch Function Tensor Parity
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}

theorem allCounts (F : Finset (Fin n)) (nn : ∀ a,0 ≤ W a)
    (rates : remainingRates k t r W F) (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r ∧ allOffered k t r F a) ≤
      (1/1000+waive F.card) * mass W (allOffered k t r F) := by
  have pos : 0 ≤ mass W (allOffered k t r F) :=
    sum_nonneg fun a _ => ite_nonneg (nn a) le_rfl
  by_cases many : 5 ≤ F.card
  · refine le_trans ?_ (le_mul_of_one_le_left pos (by rw [waive,if_pos many]; norm_num))
    unfold mass
    apply sum_le_sum
    intro a _
    split
    · rename_i h
      rw [if_pos h.2]
    exact ite_nonneg (nn a) le_rfl
  rw [waive,if_neg many]
  by_cases no : F.card=0
  · have empty := card_eq_zero.mp no
    subst F
    have a := zeroUsed nn rates ht hn
    have b : 0 ≤ ∑ x,W x := sum_nonneg (fun x _ => nn x)
    simp only [allOffered,notMem_empty,false_implies,implies_true,and_true,card_empty,
      Nat.cast_zero,zero_div,add_zero]
    refine a.trans ?_
    have e : mass W (allOffered k t r ∅) = ∑ x,W x := by simp [mass,allOffered]
    rw [e]
    exact mul_le_mul_of_nonneg_right (by norm_num) b
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
    (by norm_num : (0:ℚ) ≤ 1/1000)) pos)
  by_cases one : F.card=1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp one
    have p : ExceptRates k t r W i 30 := by
      simpa only [remainingRates,mem_singleton,ExceptRates,ne_eq] using rates
    have eq : allOffered k t r {i} = (fun a => Used (Event.tapes k a) (Event.path k r) (t+1) i) := by
      funext a; simp [allOffered]
    simpa only [eq,card_singleton,Nat.cast_one] using
      (denseOffer nn p ht hn)
  refine manyOffers F nn ?_ (by omega) (by omega) ht hn
  intro e he _
  obtain ⟨p,pos,b,loc⟩ := rates e he
  exact ⟨p,pos,(sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => pos i)).trans b,loc⟩

theorem allTagged (k : Fin 3) (r : Ticket) (F : Finset (Fin n)) (ht : t ≤ 19) (hn : n ≤ 28)
    (G : (↥F → Ticket) → (Fin n → Terminal) → ℚ) (nn : ∀ a z,0 ≤ G a z) :
    mass (fun a => G (fun l => a l.val) (tag k ∘ a))
      (fun a => repair t k n a r ∧ allOffered k t r F a) ≤
      (13:ℚ)^heavy F.card * (1/1000 + grant F.card) *
      mass (fun a => G (fun l => a l.val) (tag k ∘ a)) (allOffered k t r F) := by
  refine (allCounts F (fun _ => nn _ _) (taggedFamily k r F ht hn G nn) (by omega) hn).trans ?_
  exact mul_le_mul_of_nonneg_right (Parity.slot _ (by norm_num))
    (sum_nonneg fun _ _ => ite_nonneg (nn _ _) le_rfl)
end
noncomputable section
open Finset Contacts Batch Function
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}

theorem syntheticRight (F : Finset (Fin n)) (v : Bucket n) (pos : ∀ a,0 ≤ W a)
    (pin : ∀ i ∈ F, Fixed W i (v i)) (prices : remainingRates k t r W F)
    (paid : ∀ i ∈ F,ClassAt k t r false (v i)) (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r) ≤ 24274/1000000 * ∑ a,W a := by
  have test (e) (he : e ∈ tokens) (b) (l : 12 ≤ b) (h : b < 24) (hit : Hits b e) :
      affordable k t r W e := by
    obtain ⟨p,nn,cost,loc⟩ := prices e he
    refine ⟨p,nn,cost,?_⟩
    intro j
    by_cases mem : j ∈ F
    · intro a
      refine le_trans ?_ (mul_nonneg (nn j) (sum_nonneg fun _ _ => pos _))
      apply sum_nonpos
      intro x _
      split
      · rename_i yes
        have q := silent (paid j mem) he l h hit
        exact (pin j mem _ (by rw [update_self]; intro eq; exact q (eq ▸ yes))).le
      exact le_rfl
    exact loc j mem
  let P : Band k t r W 12 24 := localHalf pos test
  rw [←emptyHistory k t r W]
  exact rightHalf pos P ht hn
end
noncomputable section
open Finset Contacts Batch Function
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}
    {F : Finset (Fin n)}

theorem groupRemaining (rate : remainingRates k t r W F) (v : ↥F → Ticket) :
    remainingRates k t r (groupWeight W F v) F := by
  intro e he
  obtain ⟨p,pos,cost,loc⟩ := rate e he
  refine ⟨p,pos,cost,?_⟩
  intro j hj a
  have same (x : Ticket) : groupView F (update a j x) = groupView F a := by
    funext i
    exact update_of_ne (show i.val ≠ j from fun h => hj (h ▸ i.property)) _ _
  simp only [groupWeight,same]
  by_cases eq : groupView F a = v
  · simp only [if_pos eq]
    exact loc j hj a
  simp only [if_neg eq,ite_self,sum_const_zero,mul_zero,le_refl]

theorem aggregateAny {c : ℚ} (nn : ∀ a,0 ≤ W a) (rate : remainingRates k t r W F)
    (P : Bucket n → Prop)
    (stable : ∀ a v : Bucket n, (∀ j ∈ F,a j = v j) → P v → P a)
    (point : ∀ (v : Bucket n) (U : Bucket n → ℚ), P v →
      (∀ a, 0 ≤ U a) → (∀ j ∈ F, Fixed U j (v j)) → remainingRates k t r U F →
      mass U (fun a => repair t k n a r) ≤ c * ∑ a,U a) :
    mass W (fun a => repair t k n a r ∧ P a) ≤
      c * mass W (P) := by
  rw [groupSum W F,groupSum W F (P),mul_sum]
  apply sum_le_sum
  intro y _
  let U := groupWeight W F y
  by_cases existsOffer : ∃ v, groupView F v = y ∧ P v
  · obtain ⟨v,vw,good⟩ := existsOffer
    have pin (j) (hj : j ∈ F) : Fixed U j (v j) := by
      intro a ne
      apply if_neg
      intro e
      exact ne (congrFun (e.trans vw.symm) ⟨j,hj⟩)
    have hasOffer (a) (ha : U a ≠ 0) : P a := by
      apply stable a v _ good
      intro j hj
      by_contra bad
      exact ha (pin j hj a bad)
    have pos (a) : 0 ≤ U a := ite_nonneg (nn _) le_rfl
    have rhs : mass U (P) = ∑ a,U a := by
      unfold mass
      apply sum_congr rfl
      intro a _
      by_cases ha : U a = 0
      · simp [ha]
      exact if_pos (hasOffer a ha)
    change mass U (fun a => repair t k n a r ∧ P a) ≤ c * mass U (P)
    rw [rhs]
    refine le_trans ?_ (point v U good pos pin (groupRemaining rate y))
    unfold mass
    apply sum_le_sum
    intro a _
    split
    · rename_i h
      rw [if_pos h.1]
    exact ite_nonneg (pos a) le_rfl
  have absent (a) (h : P a) : U a = 0 :=
    if_neg (fun e => existsOffer ⟨a,e,h⟩)
  change mass U (fun a => repair t k n a r ∧ P a) ≤ c * mass U (P)
  have clear (A : Bucket n → Prop) (incl : ∀ a,A a → P a) : mass U A = 0 := by
    unfold mass
    apply sum_eq_zero
    intro a _
    split
    · rename_i h
      exact absent a (incl _ h)
    rfl
  rw [clear (fun a => repair t k n a r ∧ P a) (fun _ h => h.2),
    clear (P) (fun _ h => h),mul_zero]
end
noncomputable section
open Finset Contacts Batch Parity
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3700000
set_option maxRecDepth 24000

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}

def synthEvent (k : Fin 3) (t : ℕ) (r : Ticket) (F : Finset (Fin n)) (i : Fin n)
    (a : Bucket n) := ClassAt k t r false (a i) ∧ allUsed k t r F a

theorem syntheticOffers (F : Finset (Fin n)) (i : Fin n) (nn : ∀ a,0 ≤ W a)
    (rates : remainingRates k t r W (insert i F)) (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r ∧ synthEvent k t r F i a) ≤
      (1/128 + waive F.card) * mass W (synthEvent k t r F i) := by
  by_cases many : 5 ≤ F.card
  · have pos : 0 ≤ mass W (synthEvent k t r F i) :=
      sum_nonneg fun a _ => ite_nonneg (nn a) le_rfl
    refine le_trans ?_ (le_mul_of_one_le_left pos (by rw [waive,if_pos many]; norm_num))
    unfold mass
    apply sum_le_sum
    intro a _
    split
    · rename_i h
      rw [if_pos h.2]
    exact ite_nonneg (nn a) le_rfl
  rw [waive,if_neg many]
  apply aggregateAny nn rates
  · intro a v same good
    refine ⟨?_,?_⟩
    · rw [same i (mem_insert_self _ _)]
      exact good.1
    intro j hj
    have eq := same j (mem_insert_of_mem hj)
    simpa only [Used,Event.tapes,eq] using good.2 j hj
  intro v U paid pos pin prices
  have nonneg : 0 ≤ ∑ a,U a := sum_nonneg (fun _ _ => pos _)
  by_cases zero : F.card = 0
  · have rate : ExceptRates k t r U i 30 := by
      intro e he
      obtain ⟨p,pn,b,loc⟩ := prices e he
      exact ⟨p,pn,b,fun j ne => loc j (by simp [card_eq_zero.mp zero,ne])⟩
    refine (pinFar pos (pin i (mem_insert_self _ _)) rate paid.1 ht hn).trans ?_
    exact mul_le_mul_of_nonneg_right (by rw [zero];norm_num) nonneg
  let G := insert i F
  let B := G.filter fun j => ClassAt k t r false (v j)
  have sub : B ⊆ G := filter_subset _ _
  have far (j) (h : j ∈ B) : ClassAt k t r false (v j) := (mem_filter.mp h).2
  have near (j) (h : j ∈ G) (out : j ∉ B) : ClassAt k t r true (v j) := by
    have ne : ¬ ClassAt k t r false (v j) := fun q => out (mem_filter.mpr ⟨h,q⟩)
    rcases mem_insert.mp h with eq|mem
    · subst j; exact (ne paid.1).elim
    exact (classify (x:=v j) (usedAlias _ _ (paid.2 j mem))).resolve_right ne
  have length : G.card ≤ F.card+1 := card_insert_le _ _
  by_cases fit : B.card ≤ F.card ∨ (F.card=1 ∧ B.card ≤ 2)
  · exact syntheticSkip G B v pos pin prices sub far near F.card (by omega) (by omega) fit ht hn
  have bnd : B.card ≤ G.card := card_le_card sub
  have eq : B = G := eq_of_subset_of_card_le sub (by omega)
  refine (syntheticRight G v pos pin prices (fun j h => far j (by rw [eq];exact h)) ht hn).trans ?_
  have lo : (2:ℚ) ≤ F.card := by exact_mod_cast (by omega : 2 ≤ F.card)
  exact mul_le_mul_of_nonneg_right (by linarith only [lo]) nonneg
end
noncomputable section
open Finset Contacts Batch Function Tensor Parity
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
variable {n : ℕ} {k : Fin 3} {j : ℕ} {r : Ticket} {W : Bucket n → ℚ}

theorem syntheticPins (v : Names n) (F : Finset (Fin n))
    (gen : Triple.near v.1 = 1)
    (turn : (Event.path k r).dir (j+1) = (firstFrame k r j).turnBit false)
    (nn : ∀ a,0 ≤ W a)
    (rates : remainingRates k (j+1) r W (insert (v.2 2) F))
    (hj : j ≤ 27) (hn : n ≤ 28) :
    mass W (fun a => pins j k a r v ∧ repair (j+1) k n a r ∧ allUsed k (j+1) r F a) ≤
      (13:ℚ)^heavy F.card * (1/128+grant F.card) *
        mass W (synthEvent k (j+1) r F (v.2 2)) := by
  have m := syntheticOffers F (v.2 2) nn rates (by omega) hn
  refine le_trans ?_ (m.trans (mul_le_mul_of_nonneg_right
    (Parity.slot _ (by norm_num)) (sum_nonneg fun _ _ => ite_nonneg (nn _) le_rfl)))
  unfold mass
  apply sum_le_sum
  intro a _
  split
  · rename_i h
    have e : synthEvent k (j+1) r F (v.2 2) a := ⟨syntheticFar h.1 gen turn,h.2.2⟩
    rw [if_pos (And.intro h.2.1 e)]
  split
  · exact nn _
  exact le_rfl
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
