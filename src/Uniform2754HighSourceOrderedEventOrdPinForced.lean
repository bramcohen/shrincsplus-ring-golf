import Uniform2754HighSourceOrderedEventOrdPinArrival
import Uniform2754HighSourceOrderedEventOrdGasFamilies
import Uniform2754HighSourceOrderedEventOrdLabProof

/-! Sum the optional singleton pins after fixing the shared labels.
The factor for a directed bond is present even if its endpoints belong
to different parts of the split. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

variable {N n : ℕ} (R : ℕ → Slice) (b : ℕ → ℚ) (raw : Pin → ℝ)

/-- Every shared label at t is forced into the occupied slice. -/
def allowed (n : ℕ) (A : Finset Pin) (t : ℕ) : Finset Slice :=
  univ.filter fun S =>
    ((t ≤ 9 ∨ 10+n ≤ t) → S = ∅) ∧
    (∀ x, (t,x) ∈ A → x ∈ S) ∧
    ∀ x ∈ S, x ∉ R t ∧ (sh x ∈ S ∨ ∃ y ∈ S, sh y = x)

def dayWeight (A : Finset Pin) (t : ℕ) (S : Slice) : ℝ :=
  ∏ x ∈ S, (((1 + b t : ℚ) ^ (if sh x ∈ S then 1 else 0) : ℚ) : ℝ) *
    (if (t,x) ∈ A then 1 else raw (t,x))

def forced (N n : ℕ) (A : Finset Pin) : ℝ :=
  ∏ i : Fin (N+1), ∑ S ∈ allowed R n A i.val, dayWeight b raw A i.val S

def price (Y : Family N) (A : Finset Pin) : ℝ :=
  (∏ p ∈ pinsOf 0 Y, marked b (pinsOf 0 Y) p.1 p.2) *
  ∏ p ∈ pinsOf 0 Y \ A, raw p

theorem on_day (Y : Family N) (i : Fin (N+1)) (x : Site) :
    (i.val,x) ∈ pinsOf 0 Y ↔ x ∈ Y i := by
  rw [mem_pinsOf]
  simp [Fin.val_inj]

theorem prod_dates (Y : Family N) (g : Pin → ℝ) :
    ∏ p ∈ pinsOf 0 Y, g p = ∏ i, ∏ x ∈ Y i, g (i.val,x) := by
  unfold pinsOf
  rw [prod_biUnion]
  · refine prod_congr rfl fun i _ => ?_
    rw [prod_image (by intro x _ y _ he; exact congrArg Prod.snd he)]
    simp
  · intro i _ j _ hij
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    obtain ⟨y,_,he⟩ := mem_image.mp hq
    exact hij (Fin.ext (by simpa using (congrArg Prod.fst he).symm))

theorem price_dates (Y : Family N) (A : Finset Pin) :
    price b raw Y A = ∏ i, dayWeight b raw A i.val (Y i) := by
  have hs : pinsOf 0 Y \ A = (pinsOf 0 Y).filter fun p => p ∉ A := by
    ext; simp
  rw [price,hs,prod_filter,← prod_mul_distrib,prod_dates]
  refine prod_congr rfl fun i _ => prod_congr rfl fun x _ => ?_
  simp only [marked,on_day,ite_not]

theorem day_nonneg (hb : ∀ t, 0 ≤ b t) (hr : ∀ p, 0 ≤ raw p)
    (A : Finset Pin) (t : ℕ) (S : Slice) : 0 ≤ dayWeight b raw A t S := by
  refine prod_nonneg fun x _ => mul_nonneg ?_ ?_
  · exact_mod_cast pow_nonneg (add_nonneg zero_le_one (hb t)) _
  · split
    · exact zero_le_one
    · exact hr _

theorem forced_insert (hb : ∀ t, 0 ≤ b t) (hr : ∀ p, 0 ≤ raw p)
    {I : Finset (Family N)} (hi : I ⊆ insert (fun _ => ∅) (middle R N n)) (A : Finset Pin) :
    ∑ Y ∈ I.filter (fun Y => A ⊆ pinsOf 0 Y), price b raw Y A ≤ forced R b raw N n A := by
  unfold forced
  rw [prod_univ_sum]
  simp only [price_dates]
  apply sum_le_sum_of_subset_of_nonneg
  · intro Y hy
    obtain ⟨hy,ha⟩ := mem_filter.mp hy
    have hm := hi hy
    have ht := RunChain.support (Q := Y) hm
    refine Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨mem_univ _,?_,?_,?_⟩
    · exact fun h => h.elim (ht.1 i) (ht.2 i)
    · exact fun x hx => (on_day Y i x).mp (ha hx)
    · rcases mem_insert.mp hm with rfl|hm
      · simp
      have hp := (mem_filter.mp (mem_filter.mp (mem_filter.mp hm).1).1).2.2
      simpa only [zero_add] using hp i
  · exact fun _ _ _ => prod_nonneg fun i _ => day_nonneg b raw hb hr _ _ _

theorem forced_bound (hb : ∀ t, 0 ≤ b t) (hr : ∀ p, 0 ≤ raw p)
    {I : Finset (Family N)} (hi : I ⊆ middle R N n) (A : Finset Pin) :
    ∑ Y ∈ I.filter (fun Y => A ⊆ pinsOf 0 Y), price b raw Y A ≤ forced R b raw N n A :=
  forced_insert R b raw hb hr (hi.trans (subset_insert _ _)) A

theorem solo_bound (hb : ∀ t, 0 ≤ b t) (hr : ∀ p, 0 ≤ raw p)
    {I : Finset (Family N)} (hi : I ⊆ middle R N n) :
    ∑ Y ∈ I, price b raw Y ∅ ≤ forced R b raw N n ∅ - 1 := by
  have h := forced_insert R b raw hb hr (insert_subset_insert (fun _ => ∅) hi) ∅
  have hn : (fun _ => ∅) ∉ I := by
    intro he
    simpa [middle,late] using hi he
  have he : price b raw (N := N) (fun _ => ∅) ∅ = 1 := by
    simp [price_dates,dayWeight]
  simp only [empty_subset,filter_true,sum_insert hn,he] at h
  rw [le_sub_iff_add_le,add_comm]
  exact h

#print axioms solo_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route
