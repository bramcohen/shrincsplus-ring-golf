import Uniform2754HighSourceOrderedEventOrdDateLine

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset
noncomputable section
local notation "C" => ZMod 2049
local notation "U" => (8628 / 100000 : ℚ)
set_option maxHeartbeats 1200000
namespace Date

def pair (x : C) : Finset C := {x,x+2}

theorem activity {s : Cert} {kapt B : ℝ} {orph : Site → ℝ} {rootKid S : Finset Site}
    {a : C → ℚ} (hA : siteAct kapt B orph rootKid S = fun x => ((a (cc x) : ℚ) : ℝ))
    {R : Finset C} (hR : rootKid.image cc ⊆ R)
    (hbg : ∀ z, orph z * B * kapt ≤ ((s.near (cc z) + s.bg : ℚ):ℝ))
    (hk : 0 ≤ kapt) (hkt : kapt + (s.bg:ℝ) ≤ (s.cap : ℝ)) :
    ∀ i, a i ≤ A s ((kids S).image cc) R i := by
  intro i
  obtain ⟨z,rfl⟩ := cc_surj i
  have he := congrFun hA z
  simp only [siteAct] at he
  have hz := hbg z
  push_cast at hz
  have hm : cc z ∈ (kids S).image cc ↔ z ∈ kids S := by
    constructor
    · intro h
      obtain ⟨y,hy,e⟩ := mem_image.mp h
      rwa [← cc_inj e]
    · exact fun h => mem_image_of_mem cc h
  have hb : (0:ℝ) ≤ s.bg := by exact_mod_cast s.rates.2.2.2.2.2.2.1
  have hr : (if z ∈ rootKid then kapt else 0) ≤ (if cc z ∈ R then kapt else 0) := by
    split_ifs with h h'
    · exact le_rfl
    · exact (h' (hR (mem_image_of_mem cc h))).elim
    · exact hk
    · exact le_rfl
  apply (Rat.cast_le (K := ℝ)).mp
  unfold A Table.upper
  by_cases k : z ∈ kids S <;> by_cases r : cc z ∈ R <;>
    simp [hm,k,r] at he hr ⊢ <;> linarith

theorem gap {S : Finset Site} {p : C} (hm : ¬ Meet S (window (p+1023) 4)) :
    let x := 2*p-2
    x+1 ∉ (kids S).image cc ∪ pair x ∧ x-1 ∉ (kids S).image cc ∪ pair x ∧
    x+3 ∉ (kids S).image cc ∪ pair x := by
  intro x
  obtain ⟨v,hv⟩ := cc_surj p
  have hh (e : C) (he : e = 1 ∨ e = -1 ∨ e = 3) : x+e ∉ (kids S).image cc ∪ pair x := by
    intro h
    rcases mem_union.mp h with h | h
    · obtain ⟨z,hz,eq⟩ := mem_image.mp h
      have hex : ∃ b d, (d = (1:C) ∨ d = -1) ∧ cc z = cc (step v b) + d := by
        rcases he with rfl|rfl|rfl
        · exact ⟨true,1,.inl rfl,by simpa [cc_step,hv,x] using eq⟩
        · exact ⟨true,-1,.inr rfl,by simpa [cc_step,hv,x] using eq⟩
        · refine ⟨false,1,.inl rfl,?_⟩
          rw [eq,cc_step,hv]
          simp [x]; ring
      obtain ⟨b,d,hd,eq'⟩ := hex
      obtain ⟨w,hw,hw'⟩ := adj_root_parent_window v b hz d hd eq'
      apply hm
      refine ⟨w,hw,?_⟩
      rw [four_window]
      rw [hv] at hw'
      simp only [mem_insert,mem_singleton]
      rcases hw' with h|h|h|h
      · left; linear_combination h
      · right; left; linear_combination h
      · right; right; left; linear_combination h
      · right; right; right; linear_combination h
    · simp only [pair,mem_insert,mem_singleton,add_eq_left,add_right_inj] at h
      rcases he with rfl|rfl|rfl <;> revert h <;> decide
  exact ⟨hh 1 (.inl rfl),by simpa [sub_eq_add_neg] using hh (-1) (.inr (.inl rfl)),hh 3 (.inr (.inr rfl))⟩

theorem far_kid {K : Finset C} {x : C} (h : ∃ c ∈ K ∪ pair x, Far x c) :
    ∃ c ∈ K, Far x c := by
  obtain ⟨c,hc,hf⟩ := h
  refine ⟨c, (mem_union.mp hc).resolve_right ?_,hf⟩
  obtain ⟨i,hi,hi',rfl⟩ := hf
  simp only [pair,mem_insert,mem_singleton,add_eq_left,add_right_inj]
  rintro (e|e) <;> have h := congrArg ZMod.val e <;>
    rw [ZMod.val_natCast_of_lt (by omega : i < 2049)] at h
  · simp at h; omega
  · rw [show (2:C).val = 2 by decide] at h; omega

def Possible (x : C) (miss : Prop) (i : C) (b : Bool) : Prop :=
  (i ∈ pair x → b = true) ∧ (miss → i = x+1 ∨ i = x-1 ∨ i = x+3 → b = false)

structure Profile (k : ℚ) (kapt B : ℝ) (orph : Site → ℝ) (a0 : C → ℚ)
    (x t : C) (miss : Prop) [Decidable miss] where
  s : Cert
  p : Prices
  c0 : C
  ms : List ℕ
  L : ℚ
  price : Valid s p
  credit : if miss then Uncredited s p else Credited s p
  kap : s.kap = k
  cap : kapt + (s.bg:ℝ) ≤ (s.cap : ℝ)
  bg : ∀ z, orph z * B * kapt ≤ ((s.near (cc z) + s.bg : ℚ):ℝ)
  length : tot ms = 2048
  lower : 0 ≤ L
  split : L ≤ splitE U (fun j => a0 (c0 + (j : C))) ms 0
  corr : (∏ i, s.boost i) * s.q^2049 ≤ p.M * L
  good : t+1023 ∉ s.bad ∧ t+1024 ∉ s.bad ∧ t+1025 ∉ s.bad ∧ t+1026 ∉ s.bad
  size : s.bad.card ≤ 147
  cover : ∀ i b n m, Possible x miss i (b || decide (i ∈ pair x)) →
    Possible x miss (i+1) n → Possible x miss (i+1+1) m →
    s.allow i b (decide (i ∈ pair x)) n m


def Aligned (x t : C) : Prop :=
  Far x (t+1023) ∧ Far x (t+1024) ∧ Far x (t+1025) ∧ Far x (t+1026)

theorem row {k : ℚ} (hk : 0 ≤ k) {kapt B : ℝ} {orph : Site → ℝ} {rootKid : Finset Site}
    (hkt : 0 ≤ kapt) (actQ : Finset Site → C → ℚ) (hact : ∀ S v, 0 ≤ actQ S v)
    (hA : ∀ S, siteAct kapt B orph rootKid S = fun x => ((actQ S (cc x) : ℚ) : ℝ))
    {p t : C} (hR : rootKid.image cc ⊆ pair (2*p-2)) (hf : Aligned (2*p-2) t)
    {miss : Prop} [Decidable miss] (d : Profile k kapt B orph (actQ ∅) (2*p-2) t miss)
    {S : Finset Site} {l : List ℕ} (hl : runsOf S = some l) (hne : S.Nonempty)
    (hm : miss ↔ ¬ Meet S (window (p+1023) 4)) :
    K0Cases.Row k actQ (window (p+1023) 4) (t+1023) (t+1024) (t+1025) (t+1026) S l := by
  classical
  let K := (kids S).image cc
  let x := 2*p-2
  have hfull : ¬ IsFull S := fun h => by rw [runsOf_of_full h] at hl; contradiction
  have hkr : K.card ≤ l.sum + l.length := by
    unfold K
    rw [card_image_cc, runsOf_sum hfull hl]
    exact kids_card_le_runs hfull hl
  have hgap := fun m => gap (hm.mp m)
  have poss (i : C) : Possible x miss i (decide (i ∈ K ∪ pair x)) := by
    refine ⟨fun hi => decide_eq_true (mem_union_right _ hi),?_⟩
    intro m h
    apply decide_eq_false
    rcases h with rfl|rfl|rfl
    · exact (hgap m).1
    · exact (hgap m).2.1
    · exact (hgap m).2.2
  have fit : Fits d.s K (pair x) := by
    intro i
    apply d.cover i _ _ _ _ (poss _) (poss _)
    simpa [K,x] using poss i
  have hr : (pair x).card = 2 := card_pair (by
    intro h
    have : (2:C) = 0 := add_eq_left.mp h.symm
    revert this; decide)
  have hx : x ∈ K ∪ pair x := mem_union_right _ (by simp [pair])
  have hy : x+2 ∈ K ∪ pair x := mem_union_right _ (by simp [pair])
  have hb := activity (hA S) hR d.bg hkt d.cap
  obtain ⟨c,hc⟩ := line_price d.price hr hkr (one_le_runs_length hne hfull hl) hx hy miss
    (fun m => ⟨(hgap m).1,(hgap m).2.1⟩) d.credit
    (fun hr hn hh => short_starts hl hr hn (far_kid hh) hne)
    d.lower d.corr _ _ _ _ hf (by refine ⟨?_,?_,?_⟩ <;> ring) d.good d.size
    _ fit (hact S) hb
  refine ⟨c,d.c0,d.ms,d.length,?_⟩
  have hform : ((Dense.formQ (actQ S) (t+1023) (t+1024) (t+1025) (t+1026) c : ℚ):ℝ) =
      formB U 6 (actQ S) (t+1023) (t+1024) (t+1025) (t+1026) c := by
    unfold Dense.formQ formB
    norm_num
  have hpot : (((if miss then 1 else 6) * budget d.s l.sum l.length : ℚ):ℝ) =
      slicePot 6 (k:ℝ) 6 S (window (p+1023) 4) l := by
    unfold slicePot budget xiW xiInd
    rw [listPot_eq_pow,d.kap]
    by_cases m : Meet S (window (p+1023) 4) <;> simp [hm,m]
  have hk' : (0:ℝ) ≤ k := by exact_mod_cast hk
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Rat.cast_le.mpr d.split)
    (slicePot_nonneg (by norm_num : (0:ℝ) ≤ 6) hk' (by norm_num : (1:ℝ) ≤ 6) _ _ _))
  rw [← hform,← hpot]
  exact_mod_cast hc

end Date
open Date

theorem sliceStep_K0_date {k : ℚ} (hk : 0 ≤ k) {kapt B : ℝ} {orph : Site → ℝ}
    {rootKid : Finset Site} (hkt : 0 ≤ kapt)
    (actQ : Finset Site → C → ℚ) (hact : ∀ S v, 0 ≤ actQ S v)
    (hA : ∀ S, siteAct kapt B orph rootKid S = fun x => ((actQ S (cc x) : ℚ) : ℝ))
    (p t : C) (hR : rootKid.image cc ⊆ pair (2*p-2)) (hf : Aligned (2*p-2) t)
    (miss : Profile k kapt B orph (actQ ∅) (2*p-2) t True)
    (meet : Profile k kapt B orph (actQ ∅) (2*p-2) t False) :
    SliceStep 6 (k:ℝ) kapt 6 (↑U) B (window (p+1023) 4) (window (t+1023) 4)
      orph rootKid curRS nxtRS := by
  classical
  rw [four_window t]
  apply K0Cases.step hk actQ hact hA
  intro S l hl hne
  by_cases m : Meet S (window (p+1023) 4)
  · exact Date.row hk hkt actQ hact hA hR hf meet hl hne (by simp [m])
  · exact Date.row hk hkt actQ hact hA hR hf miss hl hne (by simp [m])

#print axioms sliceStep_K0_date
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
