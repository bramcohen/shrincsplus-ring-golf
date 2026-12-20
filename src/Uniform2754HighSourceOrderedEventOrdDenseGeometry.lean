import Uniform2754HighSourceOrderedEventOrdDenseTransfer

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
namespace Dense
open Finset
noncomputable section
local notation "C" => ZMod 2049
local notation "U" => (8628 / 100000 : ℚ)
set_option maxHeartbeats 1000000

/-- A heavy endpoint with a gap somewhere before it has a block start. -/
theorem find_start (H : Finset C) (x : C) (a b : ℕ)
    (ha : x + ↑a ∉ H) (hb : x + ↑b ∈ H) (hab : a ≤ b) :
    ∃ j, a ≤ j ∧ j < b ∧ x + ↑j ∈ starts H := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact False.elim (ha hb)
  | succ b ih =>
    by_cases h : x + ↑b ∈ H
    · have hlt : a ≠ b+1 := by rintro rfl; exact ha hb
      obtain ⟨j,hj,hj',hm⟩ := ih h (by omega)
      exact ⟨j,hj,by omega,hm⟩
    · have hlt : a ≠ b+1 := by rintro rfl; exact ha hb
      exact ⟨b,by omega,by omega,mem_filter.mpr ⟨mem_univ _,h,by
        simpa only [Nat.cast_succ, add_assoc] using hb⟩⟩

theorem arc_start (H : Finset C) (x : C) (a b : ℕ)
    (hsize : H.card < b-a) (hlim : b ≤ 2049) (hb : x + ↑b ∈ H) :
    ∃ j, a ≤ j ∧ j < b ∧ x + ↑j ∈ starts H := by
  have hg : ∃ i ∈ Ico a b, x + ↑i ∉ H := by
    by_contra! hn
    have hs : (Ico a b).image (fun i : ℕ => x + (i:C)) ⊆ H := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact hn i hi
    have h := card_le_card hs
    rw [card_image_of_injOn, Nat.card_Ico] at h
    · omega
    · intro i hi j hj he
      have ht := congrArg ZMod.val (add_left_cancel he)
      rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (mem_Ico.mp hi).2 hlim),
        ZMod.val_natCast_of_lt (lt_of_lt_of_le (mem_Ico.mp hj).2 hlim)] at ht
      exact ht
  obtain ⟨i,hi,hg⟩ := hg
  obtain ⟨j,hj,hj',hm⟩ := find_start H x i b hg hb (mem_Ico.mp hi).2.le
  exact ⟨j,(mem_Ico.mp hi).1.trans hj,hj',hm⟩

theorem idx_ne (x : C) {i j : ℕ} (h : i < j) (hj : j < 2049) :
    x + ↑i ≠ x + ↑j := by
  intro e
  have he := congrArg ZMod.val (add_left_cancel e)
  rw [ZMod.val_natCast_of_lt (h.trans hj), ZMod.val_natCast_of_lt hj] at he
  omega

def Far (x c : C) := ∃ i : ℕ, 1019 ≤ i ∧ i ≤ 1027 ∧ c = x + ↑i

theorem count_starts {H : Finset C} {x : C} (hx : x ∈ H) (hy : x+2 ∈ H)
    (hgap : ∃ z, z ∉ H) (hit miss : Prop) [Decidable hit] [Decidable miss]
    (hi : hit → ∃ c ∈ H, Far x c) (hm : miss → x+1 ∉ H ∧ x-1 ∉ H)
    (hsmall : hit → H.card ≤ 1001) :
    1 + (if hit then 1 else 0) + (if miss then 1 else 0) ≤ (starts H).card := by
  have he : x + ↑(2049:ℕ) ∈ H := by rw [show ((2049:ℕ):C) = 0 by decide, add_zero]; exact hx
  have h1 : miss → x + ↑(1:ℕ) ∈ starts H := by
    intro hm'
    rw [Nat.cast_one]
    exact mem_filter.mpr ⟨mem_univ _, (hm hm').1, by rw [add_assoc, one_add_one_eq_two]; exact hy⟩
  by_cases h : hit
  · obtain ⟨c,hc,i,hil,hih,rfl⟩ := hi h
    obtain ⟨j,hj,hj',mj⟩ := arc_start H x 2 i (by have := hsmall h; omega) (by omega) hc
    obtain ⟨k,hk,hk',mk⟩ := arc_start H x i 2049 (by have := hsmall h; omega) le_rfl he
    have njk := idx_ne x (hj'.trans_le hk) hk'
    by_cases m : miss
    · have hs : ({x + ↑(1:ℕ),x + ↑j,x + ↑k} : Finset C) ⊆ starts H := by
        simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨h1 m,mj,mk⟩
      have hcard := card_le_card hs
      rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; exact not_or.mpr ⟨idx_ne x (by omega : 1 < j) (by omega),idx_ne x (by omega : 1 < k) hk'⟩),
        card_pair njk] at hcard
      simpa only [if_pos h, if_pos m] using hcard
    · have hs : ({x + ↑j,x + ↑k} : Finset C) ⊆ starts H := insert_subset mj (singleton_subset_iff.mpr mk)
      have hcard := card_le_card hs
      rw [card_pair njk] at hcard
      simpa only [if_pos h, if_neg m] using hcard
  · obtain ⟨z,hz⟩ := hgap
    have hg : x + ↑(z-x).val ∉ H := by rw [ZMod.natCast_zmod_val]; simpa using hz
    obtain ⟨j,hj,hj',mj⟩ := find_start H x (z-x).val 2049 hg he (ZMod.val_lt _).le
    by_cases m : miss
    · have ml : x + ↑(2048:ℕ) ∈ starts H := by
        rw [show ((2048:ℕ):C) = -1 by decide, ← sub_eq_add_neg]
        exact mem_filter.mpr ⟨mem_univ _,(hm m).2,by simpa using hx⟩
      have hs : ({x + ↑(1:ℕ),x + ↑(2048:ℕ)} : Finset C) ⊆ starts H := by
        exact insert_subset (h1 m) (singleton_subset_iff.mpr ml)
      have hcard := card_le_card hs
      rw [card_pair (idx_ne x (by omega : 1 < 2048) (by omega))] at hcard
      simpa only [if_neg h, if_pos m] using hcard
    · have hjp := card_pos.mpr (show (starts H).Nonempty from ⟨_,mj⟩)
      rw [if_neg h, if_neg m]
      omega
theorem one_start {H : Finset C} (h : H.Nonempty) (hg : ∃ z, z ∉ H) :
    1 ≤ (starts H).card := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨z,hz⟩ := hg
  have he : x + ↑(2049:ℕ) ∈ H := by rw [show ((2049:ℕ):C) = 0 by decide, add_zero]; exact hx
  have ha : x + ↑(z-x).val ∉ H := by rw [ZMod.natCast_zmod_val]; simpa using hz
  obtain ⟨j,_,_,mj⟩ := find_start H x (z-x).val 2049 ha he (ZMod.val_lt _).le
  exact card_pos.mpr ⟨_,mj⟩

theorem isolated_starts {H : Finset C} {x : C} (hx : x ∈ H) (h : 2 ≤ H.card)
    (hl : x-1 ∉ H) (hr : x+1 ∉ H) : 2 ≤ (starts H).card := by
  have hy : ∃ y ∈ H, y ≠ x := by
    by_contra! hn
    have hs : H ⊆ {x} := fun y h => mem_singleton.mpr (hn y h)
    have := card_le_card hs
    rw [card_singleton] at this
    omega
  obtain ⟨y,hy,hn⟩ := hy
  have he : x + ↑(y-x).val = y := by rw [ZMod.natCast_zmod_val]; abel
  have hp : 1 ≤ (y-x).val := by
    by_contra! h0
    rw [show (y-x).val = 0 by omega, Nat.cast_zero, add_zero] at he
    exact hn he.symm
  obtain ⟨j,_,hj,mj⟩ := find_start H x 1 _ (by simpa using hr) (by rw [he]; exact hy) hp
  have ml : x + ↑(2048:ℕ) ∈ starts H := by
    rw [show ((2048:ℕ):C) = -1 by decide, ← sub_eq_add_neg]
    exact mem_filter.mpr ⟨mem_univ _,hl,by simpa using hx⟩
  have hs : ({x + ↑j,x + ↑(2048:ℕ)} : Finset C) ⊆ starts H :=
    insert_subset mj (singleton_subset_iff.mpr ml)
  have hcard := card_le_card hs
  rw [card_pair (idx_ne x (by have := ZMod.val_lt (y-x); omega : j < 2048) (by omega))] at hcard
  exact hcard

end
end Dense
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
