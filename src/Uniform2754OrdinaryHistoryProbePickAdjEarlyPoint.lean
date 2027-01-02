import Uniform2754OrdinaryHistoryAge
import Uniform2754OrdinaryHistoryProbePickAdjTerminal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

section
section
section
section
section
section
section
section
section
section
section
section
section
section
namespace Seam.Assignment
open Signed

variable {N : Type} [DecidableEq N] {S T : Finset N}

def marked (n d : ℕ) := if d=0 then 0 else (n-1).choose (d-1)

theorem markAt (S : Finset N) {i : N} (hi : i ∈ S) (d : ℕ) :
    ((powersetCard d S).filter (i ∈ ·)).card ≤ marked S.card d := by
  by_cases h : d=0
  · subst d
    simp [marked]
  rw [marked,if_neg h]
  let F := (powersetCard d S).filter (i ∈ ·)
  have sub : F.image (fun x => x.erase i) ⊆ powersetCard (d-1) (S.erase i) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨inS,k⟩ := mem_filter.mp hy
    obtain ⟨l,s⟩ := mem_powersetCard.mp inS
    exact mem_powersetCard.mpr ⟨erase_subset_erase i l,by rw [card_erase_of_mem k,s]⟩
  have inj : Set.InjOn (fun x => Finset.erase x i) (F : Set (Finset N)) := by
    intro x hx y hy e
    dsimp only at e
    rw [←insert_erase (mem_filter.mp hx).2,←insert_erase (mem_filter.mp hy).2,e]
  have lim := card_le_card sub
  rw [card_image_of_injOn inj,card_powersetCard,card_erase_of_mem hi] at lim
  exact lim

theorem allHits (sub : T ⊆ S) (d : ℕ) :
    (∑ x ∈ powersetCard d S,(x∩T).card) ≤ T.card * marked S.card d := by
  have e (x : Finset N) : (x∩T).card = ∑ i ∈ T,if i∈x then 1 else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    congr 1
    ext i
    simp [and_comm]
  simp_rw [e]
  rw [sum_comm]
  refine le_trans (sum_le_sum (g:=fun _ => marked S.card d) ?_) ?_
  · intro i hi
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact markAt S (sub hi) d
  rw [sum_const,nsmul_eq_mul]
  exact le_rfl

end Seam.Assignment
end

namespace Seam.Assignment
open Signed

variable {N : Type} [DecidableEq N] {S T : Finset N}

theorem tripleBoost (sub : T ⊆ S) (few : T.card ≤ 3) (d : ℕ) :
    (∑ x ∈ powersetCard d S,2^(x∩T).card) ≤ S.card.choose d + 7 * marked S.card d := by
  have bound (x : Finset N) : 3 * 2^(x∩T).card ≤ 3 + 7 * (x∩T).card := by
    have small : (x∩T).card ≤ 3 := (card_le_card inter_subset_right).trans few
    generalize (x∩T).card = n at *
    interval_cases n <;> decide
  have h := sum_le_sum (s:=powersetCard d S) (fun x _ => bound x)
  rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_powersetCard,←mul_sum] at h
  simp only [Nat.cast_id] at h
  have p := (allHits sub d).trans (Nat.mul_le_mul_right _ few)
  omega

theorem upperBoost (sub : T ⊆ S) (few : T.card ≤ 3) (d : ℕ)
    (v : Finset N → ℚ) (f : ℚ) (nn : 0 ≤ f)
    (upper : ∀ x ∈ powersetCard d S,v x ≤ (2:ℚ)^(x∩T).card * f) :
    (∑ x ∈ powersetCard d S,v x) ≤
      ((S.card.choose d:ℚ) + 7*(marked S.card d:ℚ))*f := by
  refine (sum_le_sum upper).trans ?_
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast tripleBoost sub few d) nn

end Seam.Assignment
end

namespace Seam.Assignment
open Signed

variable {N : Type} [DecidableEq N] {S T : Finset N}

def dualTag (n k : ℕ) (f : ℕ → ℚ) :=
  category k 4 0 (fun i _ => category (n-k) 2 0 (fun j _ => f (i+j)))

theorem flagged (sub : T ⊆ S) (f : ℕ → ℚ) :
    (∑ x ∈ S.powerset,(∏ j ∈ x, if j ∈ T then (4:ℚ) else 2)*f x.card) =
      dualTag S.card T.card f := by
  let w (j : N) : ℚ := if j ∈ T then 4 else 2
  have a : Disjoint T (S \ T) := disjoint_left.mpr (fun _ ht h => (mem_sdiff.mp h).2 ht)
  have b : T ∪ (S \ T) = S := by
    ext j
    simp only [mem_union,mem_sdiff]
    exact ⟨fun z => z.elim (fun h => sub h) And.left,
      fun h => by by_cases p : j ∈ T;exact .inl p;exact .inr ⟨h,p⟩⟩
  have x := payoutJoin a w (fun _ => 0) (fun i _ => f i)
  rw [b,oneCategory (w:=w) (z:=fun _ => 0) (u:=4) (l:=0) (fun i hi => if_pos hi) (fun _ _ => rfl)] at x
  have m (i : ℕ) : payout (S \ T) w (fun _ => 0) (fun k _ => f (i+k)) =
      category (S.card-T.card) 2 0 (fun k _ => f (i+k)) := by
    rw [oneCategory (w:=w) (z:=fun _ => 0) (u:=2) (l:=0) (fun j hj => if_neg (mem_sdiff.mp hj).2)
      (fun _ _ => rfl),card_sdiff_of_subset sub]
  simp_rw [m] at x
  exact x

end Seam.Assignment
end

namespace Seam.Assignment
open Signed

variable {N : Type} [DecidableEq N] {S T : Finset N}

theorem dualUpper (sub : T ⊆ S) {w : N → ℚ} (low : ∀ j ∈ S,0 ≤ w j)
    (ordinary : ∀ j ∈ S,j ∉ T → w j ≤ 2) (paid : ∀ j ∈ T,w j ≤ 4)
    (f : ℕ → ℚ) (pos : ∀ i,0 ≤ f i) :
    (∑ x ∈ S.powerset,(∏ j ∈ x,w j)*f x.card) ≤ dualTag S.card T.card f := by
  rw [←flagged sub]
  apply sum_le_sum
  intro x hx
  apply mul_le_mul_of_nonneg_right _ (pos _)
  refine prod_le_prod (fun j hj => low j (mem_powerset.mp hx hj)) ?_
  intro j hj
  split
  · exact paid j ‹_›
  exact ordinary j (mem_powerset.mp hx hj) ‹_›

theorem dualExtension (sub : T ⊆ S) {k : ℕ} (small : T.card ≤ k) (fits : k ≤ S.card)
    {w : N → ℚ} (low : ∀ j ∈ S,0 ≤ w j)
    (ordinary : ∀ j ∈ S,j ∉ T → w j ≤ 2) (paid : ∀ j ∈ T,w j ≤ 4)
    (f : ℕ → ℚ) (pos : ∀ i,0 ≤ f i) :
    (∑ x ∈ S.powerset,(∏ j ∈ x,w j)*f x.card) ≤ dualTag S.card k f := by
  obtain ⟨U,tu,us,uk⟩ := exists_subsuperset_card_eq sub small fits
  rw [←uk]
  refine dualUpper us low (fun j sj hj => ordinary j sj (fun h => hj (tu h))) ?_ f pos
  intro j uj
  by_cases t : j ∈ T
  · exact paid j t
  exact (ordinary j (us uj) t).trans (by norm_num)

end Seam.Assignment
end

namespace Seam.Assignment
open Signed

open Paired Paired.History2754Arrival
variable {H : Type} [DecidableEq H] {u b : ℕ} {g : H → Status}

def regularSend (g : H → Status) :=
  ∀ j a i r,g j = .released a i r true → r=1 ∨ r=2

def recentMarks (S : Finset H) (g : H → Status) (b : ℕ) :=
  S.filter (tagged g (b-2) 2) ∪ S.filter (tagged g (b-3) 2)

theorem recentSize (S : Finset H) (h : Paired.History2754Arrival.unique g) (b : ℕ) :
    (recentMarks S g b).card ≤ min 2 S.card := by
  have one (a : ℕ) : (S.filter (tagged g a 2)).card ≤ 1 :=
    card_le_one.mpr fun _ hx _ hy => h a 2 (Or.inl rfl) _ _ (mem_filter.mp hx).2 (mem_filter.mp hy).2
  exact le_min ((card_union_le _ _).trans (Nat.add_le_add (one _) (one _)))
    (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _)))

theorem newRate (hu : Width u) (h : regularSend g) (S : Finset H)
    {j : H} (hj : j ∈ S) (off : (g j).live=false) (i : ℕ) :
    4096 * (g j).rate u b i ≤ if j ∈ recentMarks S g b then 4 else 2 := by
  cases e : g j with
  | centered => simp [e,Status.live] at off
  | pending =>
    rw [Status.rate]
    split <;> linarith [startSmall hu b]
  | released a k r m =>
    have tag : premium r m=1 ∨ (premium r m=2 ∧
        (b-a=2 ∨ b-a=3 → j ∈ recentMarks S g b)) := by
      cases m
      · exact Or.inl rfl
      rcases h j a k r e with rfl|rfl
      · exact Or.inl rfl
      refine Or.inr ⟨rfl,?_⟩
      intro age
      rcases age with age|age
      · exact mem_union_left _ (mem_filter.mpr ⟨hj,k,by rw [show b-2=a by omega];exact e⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hj,k,by rw [show b-3=a by omega];exact e⟩)
    rw [Status.rate]
    rcases tag with t|⟨t,p⟩ <;> rw [t] <;> unfold enter <;>
      split_ifs <;> norm_num <;> exact (by apply ‹j ∉ recentMarks S g b›;apply p;omega)

end Seam.Assignment
end

namespace Seam.Assignment
open Signed

open Paired Paired.History2754Arrival
variable {H : Type} [DecidableEq H] {u b : ℕ} {g : H → Status}


theorem recentUpper (hu : Width u) (h : regularSend g) (un : Paired.History2754Arrival.unique g)
    (S : Finset H) (off : ∀ j ∈ S,(g j).live=false) (indices : H → ℕ)
    (f : ℕ → ℚ) (pos : ∀ i,0 ≤ f i) :
    (∑ x ∈ S.powerset,(∏ j ∈ x,4096 * (g j).rate u b (indices j))*f x.card) ≤
      dualTag S.card (min 2 S.card) f := by
  have sub : recentMarks S g b ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  refine dualExtension sub (recentSize S un b) (min_le_right _ _)
    (fun j _ => mul_nonneg (by norm_num) (Status.ratePos ..)) ?_ ?_ f pos
  · intro j hj nt
    exact (newRate (b:=b) hu h S hj (off j hj) (indices j)).trans_eq (if_neg nt)
  intro j hj
  exact (newRate (b:=b) hu h S (sub hj) (off j (sub hj)) (indices j)).trans_eq (if_pos hj)

end Seam.Assignment
end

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

end Seam.Assignment
end

namespace Seam.Assignment
open Signed

open Paired Paired.History2754Arrival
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

end Seam.Assignment
end

namespace Seam.Assignment
open Signed

open Paired Paired.History2754Arrival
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

end Seam.Assignment
end

namespace Seam.Assignment
open Signed

open Paired Paired.History2754Arrival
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

end Seam.Assignment
end

namespace Seam.Assignment
open Signed

open Paired Paired.History2754Arrival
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

end Seam.Assignment
end

namespace Seam.Assignment
open Signed

open Paired Paired.History2754Arrival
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

namespace Seam.Assignment
open Signed

variable {N : Type} [DecidableEq N] {S T B : Finset N}

def tier (n t k : ℕ) (f : ℕ → ℚ) :=
  category (n-t) 1 0 (fun i _ => dualTag t k (fun j => f (i+j)))

theorem graded (sub : T ⊆ S) (marks : B ⊆ T) (f : ℕ → ℚ) :
    (∑ x ∈ S.powerset,(∏ j ∈ x, if j ∈ B then (4:ℚ) else if j ∈ T then 2 else 1)*f x.card) =
      tier S.card T.card B.card f := by
  let w (j : N) : ℚ := if j ∈ B then 4 else if j ∈ T then 2 else 1
  have a : Disjoint (S \ T) T := disjoint_left.mpr (fun _ h ht => (mem_sdiff.mp h).2 ht)
  have b : (S \ T) ∪ T = S := by
    ext j
    simp only [mem_union,mem_sdiff]
    exact ⟨fun z => z.elim And.left (fun h => sub h),
      fun h => by by_cases p : j ∈ T;exact .inr p;exact .inl ⟨h,p⟩⟩
  have d (j : N) (hj : j ∈ S \ T) : w j = 1 := by
    have n := (mem_sdiff.mp hj).2
    exact (if_neg fun z => n (marks z)).trans (if_neg n)
  have x := payoutJoin a w (fun _ => 0) (fun i _ => f i)
  rw [b,oneCategory (u:=1) (l:=0) d (fun _ _ => rfl),card_sdiff_of_subset sub] at x
  have m (i : ℕ) : payout T w (fun _ => 0) (fun k _ => f (i+k)) =
      dualTag T.card B.card (fun k => f (i+k)) := by
    rw [← flagged marks]
    unfold payout
    refine sum_congr rfl fun y hy => congrArg (· * f (i+y.card)) (prod_congr rfl fun j hj => ?_)
    exact by simp only [w,if_pos (mem_powerset.mp hy hj)]
  simp_rw [m] at x
  exact x

end Seam.Assignment
end

namespace Seam.Assignment
open Signed

variable {N : Type} [DecidableEq N] {S T B : Finset N}

theorem gradedBound (sub : T ⊆ S) (marks : B ⊆ T) {k t : ℕ}
    (few : B.card ≤ k) (active : T.card ≤ t) (fits : k ≤ t) (full : t ≤ S.card)
    {w : N → ℚ} (low : ∀ j ∈ S,0 ≤ w j) (high : ∀ j ∈ S,w j ≤ 4)
    (ordinary : ∀ j ∈ S,j ∉ B → w j ≤ 2) (old : ∀ j ∈ S,j ∉ T → w j ≤ 1)
    (f : ℕ → ℚ) (pos : ∀ i,0 ≤ f i) :
    (∑ x ∈ S.powerset,(∏ j ∈ x,w j)*f x.card) ≤ tier S.card t k f := by
  obtain ⟨U,tu,us,ut⟩ := exists_subsuperset_card_eq sub active full
  obtain ⟨V,bv,vu,vk⟩ :=
    exists_subsuperset_card_eq (marks.trans tu) few (fits.trans_eq ut.symm)
  rw [←ut,←vk,←graded us vu]
  refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ?_ (pos x.card)
  refine prod_le_prod (fun j hj => low j (mem_powerset.mp hx hj)) ?_
  intro j hj
  have js := mem_powerset.mp hx hj
  split
  · exact high j js
  rename_i v
  split
  · exact ordinary j js (fun x => v (bv x))
  rename_i u
  exact old j js (fun x => u (tu x))

end Seam.Assignment
end

namespace Seam.Assignment
open Signed

open Paired Paired.History2754Arrival
variable {H : Type} [DecidableEq H] {u b : ℕ} {g : H → Status}


open Reentry.Partial Reentry.Partial.Flex
open Reentry.Partial.Flex.Wide.History2754.Witness.Repeated


def recentAt (w : ℕ) (g : H → Status) (x : H) :=
  ∃ a i r m,g x = .released a i r m ∧ w ≤ a

def extraAt (w : ℕ) (g : H → Status) (x : H) :=
  ∃ a,w ≤ a ∧ tagged g a 2 x

def earlyPool (g : H → Status) (x : H) :=
  g x = .pending ∨ ∃ a i r m,g x = .released a i r m ∧ a ≤ 5

theorem tagCount (un : Paired.History2754Arrival.unique g) (w : ℕ)
    (S : Finset H) (members : ∀ x ∈ S,earlyPool g x) :
    (S.filter (extraAt w g)).card ≤ 6-w := by
  let T := S.filter (extraAt w g)
  have sub : T ⊆ (Ico w 6).biUnion (fun a => S.filter (tagged g a 2)) := by
    intro x hx
    obtain ⟨p,a,wa,t,e⟩ := mem_filter.mp hx
    have bound : a < 6 := by
      rcases members x p with pending|⟨v,i,r,m,f,l⟩
      · rw [e] at pending
        contradiction
      rw [e] at f
      exact Nat.lt_succ_of_le ((Status.released.inj f).1.trans_le l)
    exact mem_biUnion.mpr ⟨a,mem_Ico.mpr ⟨wa,bound⟩,mem_filter.mpr ⟨p,t,e⟩⟩
  have single (a : ℕ) : (S.filter (tagged g a 2)).card ≤ 1 :=
    card_le_one.mpr fun _ hx _ hy =>
      un a 2 (Or.inl rfl) _ _ (mem_filter.mp hx).2 (mem_filter.mp hy).2
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (fun a _ => single a)).trans ?_
  simp

theorem earlyPoint (hu : Width u) (h : regularSend g)
    (dom : Paired.History2754Arrival.domain b g)
    (x : H) (pool : earlyPool g x) (i j w : ℕ) (low : 28 ≤ i) (hi : i < 36)
    (depth : j ≤ 8) (whenOld : 4*w + 11 ≤ i+1) :
    2048 * startCost u b i j (g x) ≤
      if extraAt w g x then 4 else if recentAt w g x then 2 else 1 := by
  have e := startAge (b:=b) hu low hi depth (g x)
  rcases pool with p|⟨a,t,r,m,p,_⟩
  · rw [p,ageRate] at e
    rw [p]
    split_ifs <;> linarith
  have d := dom x
  rw [p] at d e ⊢
  have direct (mtrue : m=true) : r≠4 := by
    subst m
    have := h x a t r p
    omega
  by_cases late : w ≤ a
  · have active : recentAt w g x := ⟨a,t,r,m,p,late⟩
    rw [if_pos active]
    have cap := e.trans (releaseBound d.2.2.1 direct)
    by_cases c : r=2 ∧ m=true
    · have extra : extraAt w g x := ⟨a,late,t,by rw [p,c.1,c.2]⟩
      rw [if_pos extra]
      rw [if_pos c] at cap
      linarith
    rw [if_neg c] at cap
    split <;> linarith
  have small : t < 4 := d.2.1
  have cap := e.trans (normalBound d.2.2.1 (by omega))
  split_ifs <;> linarith

end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
