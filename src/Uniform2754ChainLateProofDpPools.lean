import Uniform2754LateCensusDpStep
import Uniform2754ChainLateProofSlotAverage

/-! The two inactive pools and their ordered activation costs. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n} {a : Schedule n j}
    {r : Fin n → ℕ}
open CensusDp

def poolSet (C O : Finset (Fin n)) (u : ℕ) :=
  if u = 0 then C \ O else univ \ C

theorem pool_card (C O : Finset (Fin n)) (sub : O ⊆ C) {live p : ℕ}
    (size : O.card = live + 2*p) (u : ℕ) :
    (poolSet C O u).card = slotsOf n C.card live p u := by
  unfold poolSet slotsOf
  split
  · rw [card_sdiff_of_subset sub,size,Nat.sub_sub]
  · rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]

theorem pool_erase (C O : Finset (Fin n)) {u v : ℕ} (hu : u < 2) (hv : v < 2)
    {i : Fin n} (mem : i ∈ poolSet C O u) :
    ((poolSet C O v).erase i).card = (poolSet C O v).card - (if u = v then 1 else 0) := by
  by_cases e : u = v
  · subst v
    rw [if_pos rfl,card_erase_of_mem mem]
  have no : i ∉ poolSet C O v := by
    unfold poolSet at *
    split at mem <;> split <;> first | omega | simp only [mem_sdiff] at *; tauto
  rw [if_neg e,erase_eq_of_notMem no,Nat.sub_zero]

def bucketCode (coarse : Bool) (old live p : ℕ) :=
  if coarse then 7 else min 7 ((old-live-2*p+1)/2)

theorem stale_code (coarse : Bool) (old live p : ℕ) :
    bucketLimit n (old - (live + 2*p)) ≤ staleCount n (bucketCode coarse old live p) ∨
    staleCount n (bucketCode coarse old live p) = n := by
  cases coarse
  · left
    simp only [bucketLimit,bucketCode,staleCount,Nat.sub_sub,Bool.false_eq_true,if_false,le_refl]
  · right; rfl

def pCount (k : Fin 3) (x : Ticket) (y : Bucket n) (a : Schedule n j) (t : ℕ) :=
  if 1 < (restart k x y a t).card then 1 else 0

def traceBucket (coarse : Bool) (k : Fin 3) (x : Ticket) (y : Bucket n)
    (a : Schedule n j) (l : ℕ) :=
  bucketCode coarse (counted k x y a 0 l).card (retained k x y a l).card (pCount k x y a l)

theorem occupied_size (plan : admissibleStops k x y a r) (t : ℕ) :
    (occupied k x y a t).card = (retained k x y a t).card + 2 * pCount k x y a t := by
  rw [occupied_count plan,pCount]
  split <;> rfl

theorem trace_slots (plan : admissibleStops k x y a r) (l t u : ℕ) :
    (poolSet (counted k x y a l t) (occupied k x y a t) u).card =
      slotsOf n (counted k x y a l t).card (retained k x y a t).card
        (pCount k x y a t) u :=
  pool_card _ _ (occupied_sub l t) (occupied_size plan t) u

theorem trace_stale (plan : admissibleStops k x y a r) {l t : ℕ}
    (lo : l ≤ t) (hi : t ≤ j) (coarse : Bool) :
    ((poolSet (counted k x y a l t) (occupied k x y a t) 1) ∩ counted k x y a 0 t).card ≤
      staleCount n (traceBucket coarse k x y a l) := by
  have b := stale_bound plan lo hi
  rw [occupied_size plan] at b
  unfold traceBucket
  rcases stale_code (n:=n) coarse (counted k x y a 0 l).card
      (retained k x y a l).card (pCount k x y a l) with h|h
  · refine le_trans (card_le_card ?_) (b.trans h)
    intro i m
    simp only [poolSet,one_ne_zero,if_false,mem_inter,mem_sdiff,mem_univ,true_and] at m
    exact mem_sdiff.mpr ⟨m.2,m.1⟩
  · rw [h]
    exact (card_le_univ _).trans (by simp)

variable (rate : ℕ → ℕ → Bool → ℚ) (bucket t d : ℕ)

theorem pooled_sum (S E : Finset (Fin n)) (bound : (S ∩ E).card ≤ staleCount n bucket)
    {r : ℚ} (le : rate t d true ≤ r) :
    (∑ i ∈ S, if i ∈ E then r else rate t d true) ≤
      (S.card:ℚ) * pooled n rate bucket t d S.card r :=
  slot_sum S E bound le

theorem pooled_pair (S E : Finset (Fin n)) (bound : (S ∩ E).card ≤ staleCount n bucket)
    {a c : ℚ} (ab : rate t 1024 true ≤ a) (cd : rate t 1023 true ≤ c)
    (hb : 0 ≤ rate t 1024 true) (hd : 0 ≤ rate t 1023 true) :
    (∑ i ∈ S, (if i ∈ E then a else rate t 1024 true) *
      ∑ l ∈ S.erase i, if l ∈ E then c else rate t 1023 true) ≤
      (S.card * pooled n rate bucket t 1024 S.card a) *
      (((S.card-1:ℕ):ℚ) * pooled n rate bucket t 1023 (S.card-1) c) :=
  ordered_sum S E bound ab cd hb hd

#print axioms trace_stale
#print axioms trace_slots
#print axioms pool_card
#print axioms pool_erase
#print axioms pooled_pair
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
