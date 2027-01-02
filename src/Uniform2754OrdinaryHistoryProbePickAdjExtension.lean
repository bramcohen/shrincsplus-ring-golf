import Uniform2754OrdinaryHistoryProbePickAdjTerminal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Signed

section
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
end

section
section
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
end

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
end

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
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
