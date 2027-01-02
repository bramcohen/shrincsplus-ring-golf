import Uniform2754OrdinaryHistoryProbePickAdjReleaseBound
import Uniform2754OrdinaryHistoryAge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
section
namespace Seam.Assignment
open Signed

variable {N : Type} [DecidableEq N] {S T : Finset N}

theorem singleBoost (sub : T ⊆ S) (few : T.card ≤ 1) (d : ℕ) :
    (∑ x ∈ powersetCard d S,2^(x∩T).card) ≤ S.card.choose d + marked S.card d := by
  have eq (x : Finset N) : 2^(x∩T).card = 1+(x∩T).card := by
    have small : (x∩T).card ≤ 1 := (card_le_card inter_subset_right).trans few
    generalize (x∩T).card = n at *
    interval_cases n <;> decide
  simp_rw [eq]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,card_powersetCard]
  have p := (allHits sub d).trans (Nat.mul_le_mul_right _ few)
  rw [one_mul] at p
  exact Nat.add_le_add (Nat.le_refl _) p

def agePrice (n d : ℕ) : ℚ :=
  ((n.choose d:ℚ) + (marked n d:ℚ))*2^d

theorem onePremium (sub : T ⊆ S) (few : T.card ≤ 1) (d : ℕ)
    {w : N → ℚ} (low : ∀ j ∈ S,0 ≤ w j)
    (ordinary : ∀ j ∈ S,j ∉ T → w j ≤ 2) (paid : ∀ j ∈ T,w j ≤ 4) :
    (∑ x ∈ powersetCard d S,∏ j ∈ x,w j) ≤ agePrice S.card d := by
  have each (x : Finset N) (hx : x ∈ powersetCard d S) :
      (∏ j ∈ x,w j) ≤ 2^(x∩T).card * (2:ℚ)^d := by
    obtain ⟨sx,cx⟩ := mem_powersetCard.mp hx
    have e : x.filter (· ∈ T) = x∩T := by ext; simp
    calc
      _ ≤ ∏ j ∈ x,(if j ∈ T then (2:ℚ) else 1)*2 := by
        refine prod_le_prod (fun j hj => low j (sx hj)) ?_
        intro j hj
        split
        · exact (paid j ‹_›).trans (by norm_num)
        simpa only [one_mul] using ordinary j (sx hj) ‹_›
      _ = _ := by rw [prod_mul_distrib,←prod_filter,e,prod_const,prod_const,cx]
  refine (sum_le_sum each).trans ?_
  rw [←sum_mul,agePrice]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast singleBoost sub few d) (by positivity)

#print axioms onePremium
end Seam.Assignment
end

namespace Seam.Assignment
open Signed

open Paired Paired.History2754Arrival
section
section
variable {H : Type} [DecidableEq H] {u b : ℕ} {g : H → Status}


theorem plainRoots (K : Finset H) : regularSend (Paired.rootGroup K) := by
  intro j a i r e
  unfold Paired.rootGroup at e
  split at e <;> contradiction

theorem keepSend (h : regularSend g) (b : ℕ) (r : H → Choice) (mark : H → Bool)
    (good : ∀ j,(r j).radius=1 ∨ (r j).radius=2) :
    regularSend (fun j => (g j).after b (r j) (mark j)) := by
  intro j a i k e
  dsimp only [Status.after] at e
  split at e
  · exact h j a i k e
  split at e
  · contradiction
  rw [←(Status.released.inj e).2.2.1]
  exact good j

theorem keepPlain (h : regularSend g) (b : ℕ) (r : H → Run) (mark : H → Bool) :
    regularSend (fun j => (g j).after b (.plain (r j)) (mark j)) := by
  apply keepSend h b (fun j => Choice.plain (r j)) mark
  intro j
  simp only [Choice.radius]
  split <;> simp
end

section
variable {H : Type} [DecidableEq H] {u b : ℕ} {g : H → Status}


theorem cohort (hu : Width u) (h : regularSend g) (un : Paired.History2754Arrival.unique g)
    (S : Finset H) (w : ℕ) (release : ∀ j ∈ S,∃ t r m,g j = .released w t r m)
    (i : H → ℕ) (d : ℕ) :
    (∑ x ∈ powersetCard d S,∏ j ∈ x,4096 * (g j).rate u b (i j)) ≤ agePrice S.card d := by
  let T := S.filter (tagged g w 2)
  have one : T.card ≤ 1 := card_le_one.mpr fun _ hx _ hy =>
    un w 2 (Or.inl rfl) _ _ (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have off (j : H) (hj : j ∈ S) : (g j).live=false := by
    obtain ⟨t,r,m,e⟩ := release j hj
    rw [e];rfl
  refine onePremium (filter_subset _ _) one d
    (fun j _ => mul_nonneg (by norm_num) (Status.ratePos ..)) ?_ ?_
  · intro j hj notag
    have n : j ∉ recentMarks S g b := by
      obtain ⟨t,r,m,e⟩ := release j hj
      intro hn
      apply notag
      refine mem_filter.mpr ⟨hj,?_⟩
      rcases mem_union.mp hn with x|x <;>
        obtain ⟨a,p⟩ := (mem_filter.mp x).2 <;> rw [e] at p <;> cases p <;> exact ⟨_,e⟩
    exact (newRate (b:=b) hu h S hj (off j hj) (i j)).trans_eq (if_neg n)
  intro j tj
  have hj := (mem_filter.mp tj).1
  exact (newRate (b:=b) hu h S hj (off j hj) (i j)).trans (by split <;> norm_num)
end

section
variable {H : Type} [DecidableEq H] {u b : ℕ} {g : H → Status}


theorem nextDark {w k i r : ℕ} {m : Bool} (recent : b-w ≤ 1) :
    (Status.released w k r m).rate u b i=0 := by simp [Status.rate,enter,recent]

theorem twoLate (h : regularSend g) {j : H} {w k i r : ℕ} {m : Bool}
    (e : g j=.released w k r m) (age : b-w=2) (early : i<2) :
    (g j).rate u b i=0 := by
  have notFour : premium r m ≠ 4 := by
    cases m
    · simp [premium]
    rcases h j w k r e with rfl|rfl <;> decide
  rw [e]
  simp [Status.rate,enter,age,early,notFour]

theorem unitOld {w k i r : ℕ} {m : Bool} (age : 4 ≤ b-w) :
    (Status.released w k r m).rate u b i=(1:ℚ)/4096 := by
  simp [Status.rate,enter,show ¬ b-w ≤ 1 by omega,show b-w ≠ 2 by omega,
    show b-w ≠ 3 by omega]

theorem oldGuard {w k r : ℕ} {m : Bool} (old : w ≤ 7) :
    (Status.released w k r m).guardRate=(1:ℚ)/2048 := by
  simp [Status.guardRate,Paired.guard,show ¬ 11-w ≤ 1 by omega,show 11-w ≠ 2 by omega,
    show 11-w ≠ 3 by omega]
end

variable {H : Type} [DecidableEq H] {u b : ℕ} {g : H → Status}


open Reentry.Partial Reentry.Partial.Flex
open Reentry.Partial.Flex.Wide.History2754.Witness.Repeated

theorem radBill (r n : ℕ) :
    firstCharge r n n ≤ if r=1 then 2 else if r=2 then 4 else 8 := by
  unfold firstCharge
  split
  · exact Nat.zero_le _
  by_cases e : r=1
  · subst r
    simp only [if_true,minimumAge]
    exact Nat.pow_le_pow_right (by decide : 0<2) (show 11-max n 10 ≤ 1 by omega)
  by_cases f : r=2
  · subst r
    simp only [if_true,minimumAge,if_neg e]
    exact Nat.pow_le_pow_right (by decide : 0<2) (show 11-max n 9 ≤ 2 by omega)
  simp only [minimumAge,if_neg e,if_neg f]
  exact Nat.pow_le_pow_right (by decide : 0<2) (show 11-max n 8 ≤ 3 by omega)

theorem releaseBound {a i r t : ℕ} {m : Bool} (ok : r=1 ∨ r=2 ∨ r=4)
    (direct : m=true → r≠4) :
    ageRate b t (.released a i r m) ≤
      (if r=2 ∧ m=true then (4:ℚ) else 2)/2048 := by
  have g := radBill r (t-(4*a+i+1))
  unfold ageRate
  dsimp only
  rcases ok with rfl|rfl|rfl <;> cases m <;>
    first
    | exact (direct rfl rfl).elim
    | norm_num [prepaid] at g ⊢
      have h := Nat.cast_le (α:=ℚ) |>.mpr g
      push_cast at h
      linarith only [h]

theorem normalBound {a i r t : ℕ} {m : Bool} (ok : r=1 ∨ r=2 ∨ r=4)
    (old : 4*a+i+1+11 ≤ t) :
    ageRate b t (.released a i r m) ≤ 1/2048 := by
  rw [ageMature old]
  rcases ok with rfl|rfl|rfl <;> cases m <;> norm_num [prepaid]

theorem idleWeight (a i r : ℕ) (m : Bool) :
    basicWeight (.released a i r m) 1 true =
      (if 4*a+i+1+11 ≤ 36 then (1:ℚ)/2048 else 1/256) := by
  simp only [basicWeight,if_true,Flex.assigned,Status.live,Bool.false_eq_true,if_false,
    one_mul,density,endUnits]
  split <;> norm_num
end

variable {H : Type} [DecidableEq H] {u b : ℕ} {g : H → Status}


open Reentry.Partial Reentry.Partial.Flex
open Reentry.Partial.Flex.Wide.History2754.Witness.Repeated

theorem startGroup (hu : Width u) (h : regularSend g)
    (un : Paired.History2754Arrival.unique g) (dom : Paired.History2754Arrival.domain b g)
    (S : Finset H) (w : ℕ) (release : ∀ j ∈ S,∃ t r m,g j = .released w t r m)
    (i j : H → ℕ) (low : ∀ x ∈ S,28 ≤ i x) (hi : ∀ x ∈ S,i x < 36)
    (depth : ∀ x ∈ S,j x ≤ 8) (d : ℕ) :
    (∑ a ∈ powersetCard d S,∏ x ∈ a,2048 * startCost u b (i x) (j x) (g x)) ≤ agePrice S.card d := by
  let T := S.filter (tagged g w 2)
  have one : T.card ≤ 1 := card_le_one.mpr fun _ hx _ hy =>
    un w 2 (Or.inl rfl) _ _ (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have price (x : H) (hx : x ∈ S) :
      2048 * startCost u b (i x) (j x) (g x) ≤ if x ∈ T then 4 else 2 := by
    have e := startAge (b:=b) hu (low x hx) (hi x hx) (depth x hx) (g x)
    obtain ⟨t,r,m,p⟩ := release x hx
    have a := dom x
    rw [p] at a e ⊢
    have direct (mtrue : m=true) : r≠4 := by
      subst m
      have := h x w t r p
      omega
    have cap := e.trans (releaseBound a.2.2.1 direct)
    split_ifs at cap ⊢ <;> try linarith
    rename_i missing tag
    exact (missing (mem_filter.mpr ⟨hx,t,by rw [p,tag.1,tag.2]⟩)).elim
  refine onePremium (filter_subset _ _) one d ?_ ?_ ?_
  · intro x _
    apply mul_nonneg (by norm_num)
    cases g x <;> simp only [startCost,startPin,siteRate] <;> (try split) <;> positivity
  · intro x hx hx'
    exact (price x hx).trans_eq (if_neg hx')
  intro x hx
  exact (price x (mem_filter.mp hx).1).trans_eq (if_pos hx)
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
