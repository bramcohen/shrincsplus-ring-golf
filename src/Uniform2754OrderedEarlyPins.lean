import Uniform2754OrderedPhysicalTail
import Uniform2754HighSourceJointFuture
import Uniform2754HighSourceExposure

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews
open Contacts Finset Batch Return
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

def cut36 : Release := ⟨36,by decide⟩
variable (k : Fin 3) (y : Ticket) {n : ℕ} (S : Finset (Fin n))

def prior12 (i : Fin n) (a : Ticket) := i ∈ S → qualifiesAt k y a 12

private theorem qual_congr {a b : Ticket}
    (eq : ∀ t ≤ 12, (Event.path k a).site t = (Event.path k b).site t) :
    qualifiesAt k y a 12 ↔ qualifiesAt k y b 12 := by
  unfold qualifiesAt
  dsimp only
  rw [eq (12-12) (by decide)]
  refine or_congr Iff.rfl ?_
  apply exists_congr
  intro t
  apply and_congr_right
  intro ht
  rw [eq t (le_of_lt (mem_Ico.mp ht).2)]

theorem past12 : preserved (fun _ => cut36) (prior12 k y S) := by
  intro i a b h
  have u := qual_congr k y (a:=a) (b:=b) fun t ht =>
    Deck.knownSite k h t (show t ≤ 36 by omega)
  unfold prior12
  rw [u]

theorem expose12 (i : Fin n) : Exposed k 12 (prior12 k y S i) := by
  intro a ha m x bits hx hi
  exact (qual_congr k y (a:=x) (b:=Wide.replace x a bits) fun t ht =>
    (Wide.start k x a bits (ht.trans ha) (by omega)).symm).mp (hx hi)

theorem prior_rate (size : S.card = 29) :
    probability (history (prior12 k y S)) ≤ qualifierRate k 12 ^ 29 := by
  have eq : history (prior12 k y S) = fun b : Bucket n =>
      S ⊆ liveSet univ (fun _ a => qualifiesAt k y a 12) b := by
    funext b
    apply propext
    simp [history,prior12,subset_iff,liveSet]
  rw [eq]
  have u := prescribed univ S (subset_univ S) (fun _ a => qualifiesAt k y a 12)
  change probability (fun b : Bucket n => S ⊆ liveSet univ (fun _ a => qualifiesAt k y a 12) b) = ∏ _ ∈ S, probability (fun a => qualifiesAt k y a 12) at u
  rw [u,prod_const,size]
  exact pow_le_pow_left₀ (probNN _) (qualifier_bound k y 12 (by decide)) _

theorem pinned_rate (size : S.card = 29) (z : Fin n → Site) :
    (∏ i, probability (fun a => prior12 k y S i a ∧ (Event.path k a).site 36 = z i)) ≤
      qualifierRate k 12 ^ 29 * (1/2048:ℚ)^n := by
  refine le_trans (prod_le_prod (fun _ _ => probNN _)
    (fun i _ => pointAfter (expose12 k y S i) (by decide : 12 ≤ 36) (by decide) (z i))) ?_
  rw [prod_mul_distrib,← historyProb,prod_const,card_univ,Fintype.card_fin]
  rw [show (1/2^(min 11 (36-12:ℕ)) : ℚ) = 1/2048 by norm_num]
  exact mul_le_mul_of_nonneg_right (prior_rate k y S size) (by positivity)

#print axioms past12
#print axioms expose12
#print axioms pinned_rate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews
open Contacts Finset Batch Return
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

variable (k : Fin 3) {n : ℕ} (T : Ticket → (Fin n → Return.Trace) → Prop)

def necessary36 : Prop := ∀ y (b : Bucket n), Event.regular k b y →
  T y (fun i => observe cut36 k (b i))

def tail36 (y : Ticket) (z : Fin n → Site) :=
  probability (fun b : Bucket n => T y (fun i => readFrom cut36 (z i) (b i)))

def terminalRate (y : Ticket) : ℚ :=
  ∑ z : Fin n → Site, (1/2048:ℚ)^n * tail36 T y z

theorem after_pins (necessary : necessary36 k T) (y : Ticket) (S : Finset (Fin n))
    (size : S.card = 29) :
    probability (fun b : Bucket n => Event.regular k b y ∧ history (prior12 k y S) b) ≤
      qualifierRate k 12 ^ 29 * terminalRate T y := by
  unfold terminalRate
  rw [mul_sum]
  let A := fun z : Fin n → Site => fun b : Bucket n =>
    history (fun i a => prior12 k y S i a ∧ (Event.path k a).site 36 = z i) b ∧
    T y (fun i => observe cut36 k (b i))
  refine bucketUnion _ univ A _ ?_ ?_
  · rintro b ⟨valid,h⟩
    exact ⟨fun i => (Event.path k (b i)).site 36, mem_univ _,
      fun i => ⟨h i,rfl⟩, necessary y b valid⟩
  intro z _
  have eq := continuation (fun _ => cut36) k z (prior12 k y S) (past12 k y S) (T y)
  refine le_trans (le_of_eq eq) ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (pinned_rate k y S size z) (probNN _)

theorem after_union (necessary : necessary36 k T) (y : Ticket) :
    probability (fun b : Bucket n => Event.regular k b y ∧ tooManyAt k y n 12 b) ≤
      (n.choose 29 : ℚ) * qualifierRate k 12 ^ 29 * terminalRate T y := by
  let B := fun S : Finset (Fin n) => fun b : Bucket n =>
    Event.regular k b y ∧ history (prior12 k y S) b
  refine le_trans (bucketUnion _ (univ.powersetCard 29) B
    (fun _ => qualifierRate k 12 ^ 29 * terminalRate T y) ?_ ?_) ?_
  · rintro b ⟨valid,h⟩
    unfold tooManyAt at h
    obtain ⟨S,hs,sz⟩ := exists_subset_card_eq h
    exact ⟨S,mem_powersetCard.mpr ⟨subset_univ _,sz⟩,valid,
      fun i hi => (mem_filter.mp (hs hi)).2⟩
  · exact fun S h => after_pins k T necessary y S (mem_powersetCard.mp h).2
  rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin,mul_assoc]

theorem terminal_of_suffix (necessary : necessary36 k T)
    (rate : avg (terminalRate T) ≤ 1/2^25) : Terminal12 k n := by
  unfold Terminal12 dateCost dateRate
  rw [if_pos rfl]
  refine le_trans (avgMono (after_union k T necessary)) ?_
  rw [avgTimes]
  have nn := (probNN _).trans (qualifier_bound k (Classical.arbitrary Ticket) 12 (by decide))
  exact mul_le_mul_of_nonneg_left rate (by positivity)

#print axioms after_pins
#print axioms terminal_of_suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews
open Contacts Finset Batch Return
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

variable {n : ℕ} (z : Fin n → Return.Trace)
def at36 (i : Fin n) (t : ℕ) : Site := (z i).site ⟨t%47,Nat.mod_lt _ (by decide)⟩
def dir36 (i : Fin n) (t : ℕ) := (z i).dir ⟨t%46,Nat.mod_lt _ (by decide)⟩

def joined36 : ℕ → ℕ → Site → Prop
  | 0,t,x => ∃ i, at36 z i t = x
  | m+1,t,x => ∀ bit, joined36 m (t+1) (step x bit) ∨
      ∃ i, step (at36 z i t) (!(dir36 z i t)) = step x bit

def end36 (i : Fin n) : End :=
  ⟨(z i).site 44,(z i).dir 44,(z i).dir 45,(z i).last⟩

variable (k : Fin 3) (b : Bucket n)
def seen36 (i : Fin n) := observe cut36 k (b i)

theorem seen_site (i : Fin n) (t : ℕ) (lo : 36 ≤ t) (hi : t ≤ 46) :
    at36 (seen36 k b) i t = (Event.path k (b i)).site t := by
  change (Event.path k (b i)).site (max (t%47) 36) = _
  rw [Nat.mod_eq_of_lt (by omega),max_eq_left lo]

theorem seen_dir (i : Fin n) (t : ℕ) (lo : 36 ≤ t) (hi : t < 46) :
    dir36 (seen36 k b) i t = (Event.path k (b i)).dir t := by
  change (if 36 ≤ t%46 then Event.turn (b i) (t%46) else false) = _
  rw [Nat.mod_eq_of_lt hi,if_pos lo]
  rfl

theorem joined_necessary (d t : ℕ) (x : Site) (lo : 36 ≤ t) (hi : t+d ≤ 46)
    (h : Joined (Event.tapes k b) d t x) : joined36 (seen36 k b) d t x := by
  induction d generalizing t x with
  | zero =>
    obtain ⟨i,eq⟩ := h
    exact ⟨i,(seen_site k b i t lo (by omega)).trans eq⟩
  | succ d ih =>
    intro bit
    rcases h bit with child | ⟨i,send⟩
    · exact Or.inl (ih _ _ (by omega) (by omega) child)
    right
    refine ⟨i,?_⟩
    rw [seen_site k b i t lo (by omega),seen_dir k b i t lo (by omega)]
    exact send

def suffix36 (k : Fin 3) (y : Ticket) (z : Fin n → Return.Trace) :=
  Guard (end36 z) (Event.terminal k y) ∧
  ∀ t : Fin 44, 36 ≤ t.val →
    joined36 z (45-t.val) (t.val+1) (Sibling (Event.path k y) t.val) ∨
      ∃ i, step (at36 z i t.val) (!(dir36 z i t.val)) = Sibling (Event.path k y) t.val ∧
        Event.digits y t.val ≤ (z i).rank t

theorem suffix_necessary : necessary36 k (suffix36 (n:=n) k) := by
  intro y b h
  change suffix36 k y (seen36 k b)
  refine ⟨?_,?_⟩
  · have eq : end36 (seen36 k b) = Event.terminal k ∘ b := by
      funext i
      rfl
    rw [eq]
    exact h.2
  intro t lo
  rcases h.1 t.val t.isLt with j | ⟨i,send,rank⟩
  · exact Or.inl (joined_necessary k b _ _ _ (by omega) (by omega) j)
  right
  refine ⟨i,?_,?_⟩
  · rw [seen_site k b i t.val lo (by omega),seen_dir k b i t.val lo (by omega)]
    exact send
  change Event.digits y t.val ≤ if 36 ≤ t.val then Event.digits (b i) t.val else 0
  rw [if_pos lo]
  exact rank

theorem terminal_of_last_eight
    (rate : avg (terminalRate (suffix36 (n:=n) k)) ≤ 1/2^25) : Terminal12 k n :=
  terminal_of_suffix k _ (suffix_necessary k) rate

#print axioms suffix_necessary
#print axioms terminal_of_last_eight
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews
