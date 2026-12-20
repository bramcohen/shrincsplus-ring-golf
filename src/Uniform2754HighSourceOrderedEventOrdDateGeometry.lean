import Uniform2754HighSourceOrderedEventOrdDenseSlice
import Uniform2754HighSourceOrderedEventOrdCertK0Cases
import Uniform2754HighSourceOrderedEventOrdChainNoPair
import Uniform2754HighSourceOrderedEventOrdParNWindow

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date
open Finset
noncomputable section
local notation "C" => ZMod 2049

def Far (x c : C) := ∃ i : ℕ, 1017 ≤ i ∧ i ≤ 1032 ∧ c = x + ↑i

theorem count_starts {H : Finset C} {x : C} (hx : x ∈ H) (hy : x+2 ∈ H)
    (hgap : ∃ z, z ∉ H) (hit miss : Prop) [Decidable hit] [Decidable miss]
    (hi : hit → ∃ c ∈ H, Far x c) (hm : miss → x+1 ∉ H ∧ x-1 ∉ H)
    (hsmall : hit → H.card ≤ 1001) :
    1 + (if hit then 1 else 0) + (if miss then 1 else 0) ≤ (Dense.starts H).card := by
  have he : x + ↑(2049:ℕ) ∈ H := by rw [show ((2049:ℕ):C) = 0 by decide, add_zero]; exact hx
  have h1 : miss → x + ↑(1:ℕ) ∈ Dense.starts H := by
    intro hm'
    rw [Nat.cast_one]
    exact mem_filter.mpr ⟨mem_univ _, (hm hm').1, by rw [add_assoc, one_add_one_eq_two]; exact hy⟩
  by_cases h : hit
  · obtain ⟨c,hc,i,hil,hih,rfl⟩ := hi h
    obtain ⟨j,hj,hj',mj⟩ := Dense.arc_start H x 2 i (by have := hsmall h; omega) (by omega) hc
    obtain ⟨k,hk,hk',mk⟩ := Dense.arc_start H x i 2049 (by have := hsmall h; omega) le_rfl he
    have njk := Dense.idx_ne x (hj'.trans_le hk) hk'
    by_cases m : miss
    · have hs : ({x + ↑(1:ℕ),x + ↑j,x + ↑k} : Finset C) ⊆ Dense.starts H := by
        simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨h1 m,mj,mk⟩
      have hcard := card_le_card hs
      rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; exact not_or.mpr ⟨Dense.idx_ne x (by omega : 1 < j) (by omega),Dense.idx_ne x (by omega : 1 < k) hk'⟩),
        card_pair njk] at hcard
      simpa only [if_pos h, if_pos m] using hcard
    · have hs : ({x + ↑j,x + ↑k} : Finset C) ⊆ Dense.starts H := insert_subset mj (singleton_subset_iff.mpr mk)
      have hcard := card_le_card hs
      rw [card_pair njk] at hcard
      simpa only [if_pos h, if_neg m] using hcard
  · obtain ⟨z,hz⟩ := hgap
    have hg : x + ↑(z-x).val ∉ H := by rw [ZMod.natCast_zmod_val]; simpa using hz
    obtain ⟨j,hj,hj',mj⟩ := Dense.find_start H x (z-x).val 2049 hg he (ZMod.val_lt _).le
    by_cases m : miss
    · have ml : x + ↑(2048:ℕ) ∈ Dense.starts H := by
        rw [show ((2048:ℕ):C) = -1 by decide, ← sub_eq_add_neg]
        exact mem_filter.mpr ⟨mem_univ _,(hm m).2,by simpa using hx⟩
      have hs : ({x + ↑(1:ℕ),x + ↑(2048:ℕ)} : Finset C) ⊆ Dense.starts H := by
        exact insert_subset (h1 m) (singleton_subset_iff.mpr ml)
      have hcard := card_le_card hs
      rw [card_pair (Dense.idx_ne x (by omega : 1 < 2048) (by omega))] at hcard
      simpa only [if_neg h, if_pos m] using hcard
    · have hjp := card_pos.mpr (show (Dense.starts H).Nonempty from ⟨_,mj⟩)
      rw [if_neg h, if_neg m]
      omega
theorem four_window (p : C) :
    window (p+1023) 4 = {p+1023,p+1024,p+1025,p+1026} := by
  ext x
  rw [mem_window]
  simp only [mem_insert,mem_singleton]
  constructor
  · rintro ⟨i,hi,rfl⟩
    interval_cases i
    · left; push_cast; ring
    · right; left; push_cast; ring
    · right; right; left; push_cast; ring
    · right; right; right; push_cast; ring
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,by omega,by simp⟩
    · exact ⟨1,by omega,by push_cast; ring⟩
    · exact ⟨2,by omega,by push_cast; ring⟩
    · exact ⟨3,by omega,by push_cast; ring⟩

theorem short_run {S : Finset Site} {l : List ℕ} (hl : runsOf S = some l)
    (hr : l.length = 1) :
    ∃ a : C, ∀ y ∈ S, ∃ t : ℕ, t < l.sum ∧ cc y = a + (t : C) := by
  have hf : ¬ IsFull S := fun h => by rw [runsOf_of_full h] at hl; contradiction
  have hp := image_cc_ne_univ hf
  have hn := runsOf_sum hf hl
  rw [runsOf_of_not_full hf] at hl
  rw [← Option.some.inj hl,runsOfZ_length] at hr
  obtain ⟨a,ha⟩ := card_eq_one.mp hr
  have hs := sum_runLen_starts hp
  rw [ha,sum_singleton,card_image_cc,← hn] at hs
  refine ⟨a,?_⟩
  intro y hy
  obtain ⟨b,hb,i,hi,he⟩ := exists_start hp (mem_image_of_mem cc hy)
  rw [ha,mem_singleton] at hb
  subst b
  exact ⟨i,by rwa [← hs],he.symm⟩

/-- Once a short single run has a child in the far window, none of its
children can lie on either root or on either side of a root. -/
theorem away {S : Finset Site} {l : List ℕ} (hl : runsOf S = some l) (hr : l.length = 1)
    (hn : l.sum < 500) {x : C} (hh : ∃ c ∈ (kids S).image cc, Far x c) :
    ∀ z ∈ (kids S).image cc, ∀ d : ℕ, d ≤ 4 → z+1 ≠ x + (d : C) := by
  obtain ⟨a,ha⟩ := short_run hl hr
  obtain ⟨c,hc,i,hi,hi',he⟩ := hh
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hc
  obtain ⟨j,hj,ej⟩ := chain_kids_interval ha v hv
  intro z hz d hd h
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  obtain ⟨k,hk,ek⟩ := chain_kids_interval ha w hw
  have eq : (((i : ℤ) + 1 - d - 2*j + 2*k : ℤ) : C) = 0 := by
    push_cast
    linear_combination ej - he + h - ek
  obtain ⟨q,hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2049).mp eq
  by_cases hq0 : 0 < q <;> omega

theorem short_starts {S : Finset Site} {l : List ℕ} (hl : runsOf S = some l) (hr : l.length = 1)
    (hn : l.sum < 500) {x : C} (hh : ∃ c ∈ (kids S).image cc, Far x c)
    (hne : S.Nonempty) :
    let K := (kids S).image cc
    let R : Finset C := {x,x+2}
    Disjoint K R ∧ 4 ≤ (Dense.starts (K ∪ R)).card := by
  intro K R
  have h := away hl hr hn hh
  have hdis : Disjoint K R := by
    apply Finset.disjoint_left.mpr
    intro y hy hy'
    rcases mem_insert.mp hy' with rfl | he
    · exact h _ hy 1 (by omega) (by simp)
    · rw [mem_singleton] at he
      exact h _ hy 3 (by omega) (by rw [he]; push_cast; ring)
  refine ⟨hdis,?_⟩
  obtain ⟨a,ha⟩ := short_run hl hr
  have hprev : ∀ y ∈ K ∪ R, y-1 ∉ K ∪ R := by
    intro y hy hp
    rcases mem_union.mp hy with hk | hr'
    · rcases mem_union.mp hp with hpk | hpr
      · obtain ⟨v,hv,ev⟩ := mem_image.mp hk
        obtain ⟨w,hw,ew⟩ := mem_image.mp hpk
        have e : sh w = v := cc_inj (by rw [cc_sh,ew,sub_add_cancel,ev])
        exact chain_kids_no_pair ha (by omega) hw (e.symm ▸ hv)
      · rcases mem_insert.mp hpr with he | he
        · exact h y hk 2 (by omega) (by push_cast; linear_combination he)
        · rw [mem_singleton] at he
          exact h y hk 4 (by omega) (by push_cast; linear_combination he)
    · rcases mem_union.mp hp with hpk | hpr
      · rcases mem_insert.mp hr' with he | he
        · exact h _ hpk 0 (by omega) (by rw [sub_add_cancel,he];simp)
        · rw [mem_singleton] at he
          exact h _ hpk 2 (by omega) (by rw [sub_add_cancel,he];simp)
      · have no : ∀ z ∈ R, z = x ∨ z = x+2 := by simp [R]
        exact (not_adjacent_of_two_values (no _ hpr) (no _ hr')).2 rfl
  have hs : ((K ∪ R).image (fun y => y-1)) ⊆ Dense.starts (K ∪ R) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _,hprev _ hy,by simpa using hy⟩
  have he := card_le_card hs
  rw [card_image_of_injective _ (fun a b hab => sub_left_inj.mp hab),card_union_of_disjoint hdis] at he
  have hk : 2 ≤ K.card := by unfold K; rw [card_image_cc]; exact two_le_kids_card hne
  have hx : x ≠ x+2 := fun e => (by decide : (0:C) ≠ 2) (add_left_cancel (by simpa using e : x+0 = x+2))
  have hR : R.card = 2 := card_pair hx
  omega

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date
