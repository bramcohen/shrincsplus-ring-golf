import Uniform2754HighSourceOrderedEventOrdPinDirect

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
open Finset RunChain ForestMass PinFlow
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable (h : Bool) (path : ℕ → Site) (hp : ∀ t, path (t+1) = step (path t) ((rows h).bits t))
local notation "b" => Rows.bits (rows h)
local notation "R" => fullRoots path b
local notation "Q" => (param.q : ℚ)
local notation "r" => rowR param.u param.z
local notation "F" => Frow (ForestMass.weight param)
local notation "A" => rowA param
local notation "B" => rowB param
local notation "S" => table Q r F R A B 46
local notation "e" => bearing Q r F R B S

variable {N : ℕ} (Y : Family N)

theorem pin_day (t : ℕ) (x : Site) : (t,x) ∈ pinsOf 0 Y ↔ x ∈ readDay Y t := by
  rw [mem_pinsOf]
  constructor
  · rintro ⟨i,y,hy,he⟩
    simp only [Nat.zero_add,Prod.mk.injEq] at he
    rw [← he.1,← he.2,readDay_fin]
    exact hy
  · intro hx
    unfold readDay at hx
    split at hx
    · rename_i hi
      exact ⟨⟨t,hi⟩,x,hx,by simp⟩
    contradiction

theorem paired_day (hr : PairedQ R 0 Y) {t : ℕ} (lo : 10 ≤ t) (hi : t ≤ 45) :
    ∃ l, nxtRS (readDay Y t) = some l := by
  have hq (x : Site) (hx : x ∈ readDay Y t) :
      x ∉ R t ∧ (sh x ∈ readDay Y t ∨ ∃ y ∈ readDay Y t, sh y = x) := by
    unfold readDay at *
    split at hx
    · rename_i ht
      rw [dif_pos ht]
      simpa only [Nat.zero_add] using hr ⟨t,ht⟩ x hx
    contradiction
  have hn : ¬ IsFull (readDay Y t) := by
    intro hf
    have hm : rt path b (t-1) ∈ readDay Y t := hf _
    exact (hq _ hm).1 (by simp [fullRoots,show 1 ≤ t by omega,hi])
  refine ⟨_,(nxtRS_eq_some_iff_sites hn).mpr ⟨rfl,?_⟩⟩
  intro c hc
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
  rcases (hq x hx).2 with hs|⟨y,hy,rfl⟩
  · exact Or.inr (mem_image.mpr ⟨sh x,hs,cc_sh x⟩)
  · exact Or.inl (mem_image.mpr ⟨y,hy,by rw [cc_sh,add_sub_cancel_right]⟩)

theorem count_marks (T : Slice) {l : List ℕ} (hl : nxtRS T = some l) :
    (T.filter (fun x => sh x ∈ T)).card + l.length = T.card := by
  have hr := (nxtRS_eq_some.mp hl).1
  have hn : ¬ IsFull T := by intro hf; rw [runsOf_of_full hf] at hr; cases hr
  have hlt := ((nxtRS_eq_some_iff_sites hn).mp hl).1
  let U := T.image cc
  have he : ((T.filter (fun x => sh x ∈ T)).image (fun x => cc (sh x))) =
      U.filter (fun c => c-1 ∈ U) := by
    ext c
    constructor
    · intro hc
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
      obtain ⟨hx,hs⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_image_of_mem cc hs,by rw [cc_sh,add_sub_cancel_right]; exact mem_image_of_mem _ hx⟩
    · intro hc
      obtain ⟨hy,hx⟩ := mem_filter.mp hc
      obtain ⟨x,hx,hc⟩ := mem_image.mp hx
      have hs : cc (sh x) = c := by rw [cc_sh,hc,sub_add_cancel]
      obtain ⟨y,hy,hy'⟩ := mem_image.mp hy
      rw [← cc_inj (hs.trans hy'.symm)] at hy
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hy⟩,hs⟩
  have hi : Function.Injective (fun x => cc (sh x)) := by
    intro x y heq
    simp only [cc_sh] at heq
    exact cc_inj (add_right_cancel heq)
  rw [← card_image_of_injective _ hi,he,hlt,runsOfZ_length,startsOf,card_filter_add_card_filter_not,card_image_cc]

theorem marks_day (t : ℕ) {l : List ℕ} (hl : nxtRS (readDay Y t) = some l) :
    (∏ x ∈ readDay Y t, PinFlow.marked B (pinsOf 0 Y) t x) * (1+(B t : ℝ))^l.length =
      (1+(B t : ℝ))^(readDay Y t).card := by
  simp only [PinFlow.marked,pin_day,Rat.cast_pow,Rat.cast_add,Rat.cast_one,apply_ite
    (fun n : ℕ => (1+(B t:ℝ))^n),pow_zero,pow_one]
  rw [← prod_filter,prod_const,← pow_add,count_marks _ hl]

#print axioms marks_day
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
