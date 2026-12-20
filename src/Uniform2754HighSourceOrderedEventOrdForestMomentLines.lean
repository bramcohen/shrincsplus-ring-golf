import Uniform2754HighSourceOrderedEventOrdForestMomentBudget
import Uniform2754HighSourceOrderedEventOrdAnchorCases

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment.Arc
open Finset
noncomputable section
local notation "C" => ZMod 2049
set_option maxRecDepth 4000
set_option maxHeartbeats 800000

structure Model where
  s : Table
  mask : Finset C
  d : ℚ
  u0 : 0 ≤ s.u
  u1 : s.u ≤ 1
  xi1 : 1 ≤ s.xi
  lam1 : 1 ≤ s.lam
  credit1 : 1 ≤ s.credit
  rates : s.Rates
  one : s.disc = 1
  d0 : 0 < d
  d1 : d ≤ 1
  pos : ∀ i, 0 < s.boost i
  ends : ∀ i h n, s.End i h n
  checks : ∀ i k r n m, s.allow i k r n m →
    ({ s with boost := fun j => s.boost j *
      (if j ∈ mask ∧ !(k || r) ∧ n then d else 1) } : Table).Local i k r n m

variable (a : Model) (K R : Finset C)

def paid := Dense.starts (K ∪ R) ∩ a.mask

def adjusted : Table :=
  { a.s with
    boost := fun i => a.s.boost i * (if i ∈ paid a K R then a.d else 1)
    allow := fun i k r n m => a.s.allow i k r n m ∧ k = decide (i ∈ K) ∧
      r = decide (i ∈ R) ∧ n = decide (i+1 ∈ K ∪ R) }

def cert : Cert where
  toTable := adjusted a K R
  u0 := a.u0
  u1 := a.u1
  xi1 := a.xi1
  lam1 := a.lam1
  credit1 := a.credit1
  rates := a.rates
  positive i := mul_pos (a.pos i) (by split; exacts [a.d0,zero_lt_one])
  ends := a.ends
  checks i k r n m h := by
    obtain ⟨h,hk,hr,hn⟩ := h
    have hc := a.checks i k r n m h
    have he : i ∈ paid a K R ↔ i ∈ a.mask ∧ !(k || r) ∧ n := by
      rw [hk,hr,hn]
      simp [paid,Dense.starts,and_comm,and_left_comm,and_assoc]
    simp only [Table.Local,Table.upper,Table.weight,adjusted,he] at hc ⊢
    exact hc

def reduced (p : Prices) (j : ℕ) : Prices := {p with M := p.M * a.d^j}

theorem corr (p : Prices) {L : ℚ}
    (h : (∏ i, a.s.boost i) * a.s.q^2049 ≤ p.M * L)
    {j : ℕ} (hj : j ≤ (paid a K R).card) :
    (∏ i, (cert a K R).boost i) * (cert a K R).q^2049 ≤ (reduced a p j).M * L := by
  change (∏ i, a.s.boost i * (if i ∈ paid a K R then a.d else 1)) * a.s.q^2049 ≤
    p.M * a.d^j * L
  rw [prod_mul_distrib,prod_ite_mem univ (paid a K R) (fun _ => a.d),univ_inter,prod_const,
    mul_right_comm,mul_right_comm p.M]
  have hz := mul_nonneg (prod_nonneg (s := univ) fun i _ => (a.pos i).le) (pow_nonneg a.rates.1.le 2049)
  exact mul_le_mul h (pow_le_pow_of_le_one a.d0.le a.d1 hj)
    (pow_nonneg a.d0.le _) (hz.trans h)

def refCert := cert a ∅ ∅

theorem valid {p : Prices} (h : Valid (refCert a) p) (j : ℕ) :
    Valid (cert a K R) (reduced a p j) :=
  ⟨h.eta0,h.eta1,h.rho0,h.rho1,by simpa only [refCert,cert,adjusted,reduced] using h.rateK,
    by simpa only [refCert,cert,adjusted,reduced] using h.rateR,
    mul_nonneg h.M0 (pow_nonneg a.d0.le _),
    by simpa only [quietFee,refCert,cert,adjusted] using h.quiet0,
    by simpa only [busyFee,refCert,cert,adjusted] using h.busy0⟩

def fee (p : Prices) (f b : ℚ) (t r j : ℕ) :=
  Bill (refCert a) (reduced a p j) f b t r 0

theorem pay_arc {p : Prices} (h : Valid (refCert a) p) (hr : R.card = 2)
    {n r : ℕ} (hkr : K.card ≤ n+r) {L : ℚ} (hL : 0 ≤ L)
    (hcorr : (∏ i, a.s.boost i) * a.s.q^2049 ≤ p.M * L)
    {f credit b : ℚ} (hf : 0 ≤ f) (hb : a.s.rate ≤ b) (hdis : Disjoint K R ∨ a.s.root ≤ b)
    {t u j : ℕ} (ht : t ≤ n+r) (hu : u ≤ r) (hj : j ≤ (paid a K R).card)
    (hc : fee a p f b t u j ≤ credit) :
    f * P (cert a K R) K R ≤ L * (credit * budget (refCert a) n r) := by
  have hbill : Bill (cert a K R) (reduced a p j) f b t u 0 ≤ credit := by
    simpa only [fee,Bill,refCert,cert,adjusted] using hc
  have hz := pay (valid a K R h j) hr hkr hL (corr a K R p hcorr hj) hf hb hdis ht hu (Nat.zero_le _) hbill
  simpa only [budget,refCert,cert,adjusted] using hz

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment.Arc

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment.Arc
open Finset
open Date (Far short_starts short_run pair)
noncomputable section
local notation "C" => ZMod 2049

def Covers (a : Model) (x : C) := ∀ i : ℕ, 95 ≤ i → i ≤ 1954 → x + ↑i ∈ a.mask

theorem one {a : Model} {x : C} (ha : Covers a x)
    {K R : Finset C} (hr : R.card = 2) (hk : K.card < 900)
    (hh : ∃ c ∈ K ∪ R, Far x c) : 1 ≤ (paid a K R).card := by
  obtain ⟨c,hc,i,hi,hi',rfl⟩ := hh
  have h := card_union_le K R
  obtain ⟨j,hj,hj',hm⟩ := Dense.arc_start (K ∪ R) x 95 i (by omega) (by omega) hc
  exact card_pos.mpr ⟨_,mem_inter.mpr ⟨hm,ha j hj (by omega)⟩⟩

theorem two {a : Model} {x : C} (ha : Covers a x)
    {S : Finset Site} {l : List ℕ} (hl : runsOf S = some l) (hr : l.length = 1)
    (hn : l.sum < 450) (hh : ∃ c ∈ (kids S).image cc, Far x c) (hne : S.Nonempty) :
    let K := (kids S).image cc
    Disjoint K (pair x) ∧ 2 ≤ (paid a K (pair x)).card := by
  intro K
  obtain ⟨hdis,h4⟩ := short_starts hl hr (by omega) hh hne
  refine ⟨hdis,?_⟩
  obtain ⟨b,hb⟩ := short_run hl hr
  obtain ⟨c,hc,i,hi,hi',he⟩ := hh
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hc
  obtain ⟨j,hj,ej⟩ := chain_kids_interval hb v hv
  have hs : Dense.starts (K ∪ pair x) ⊆ paid a K (pair x) ∪ ((pair x).image (fun y => y-1)) := by
    intro z hz
    have hz' := (mem_filter.mp hz).2.2
    rcases mem_union.mp hz' with hk|hp
    · refine mem_union_left _ (mem_inter.mpr ⟨hz,?_⟩)
      obtain ⟨w,hw,ew⟩ := mem_image.mp hk
      obtain ⟨k,hk,ek⟩ := chain_kids_interval hb w hw
      have hm := ha (i + 2*k - (2*j+1)) (by omega) (by omega)
      rw [Nat.cast_sub (by omega : 2*j+1 ≤ i+2*k)] at hm
      push_cast at hm
      convert hm using 1
      linear_combination -ew + ek - ej + he
    · exact mem_union_right _ (mem_image.mpr ⟨z+1,hp,add_sub_cancel_right _ _⟩)
  have h := (card_le_card hs).trans (card_union_le _ _)
  have hp : ((pair x).image (fun y => y-1)).card ≤ 2 :=
    card_image_le.trans ((card_insert_le _ _).trans (by simp))
  change 4 ≤ (Dense.starts (K ∪ pair x)).card at h4
  omega

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment.Arc

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment.Arc
open Finset
open Date (Far Aligned)
noncomputable section
local notation "C" => ZMod 2049

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

structure Busy (a : Model) (p : Prices) : Prop where
  huge : fee a p (maxFee (refCert a)) a.s.root 1800 1 0 ≤ 1
  large : fee a p (busyFee (refCert a)) a.s.root 900 1 0 ≤ 1
  long : fee a p (busyFee (refCert a)) a.s.root 450 1 1 ≤ 1
  many : fee a p (busyFee (refCert a)) a.s.root 0 2 1 ≤ 1
  short : fee a p (busyFee (refCert a)) a.s.rate 0 1 2 ≤ 1

structure Quiet (a : Model) (p : Prices) (t : C) : Prop where
  huge : fee a p (maxFee (refCert a)) a.s.root 1800 1 0 ≤ 1
  quiet : fee a p (quietFee (refCert a)) a.s.root 0 1 0 ≤ 1
  good : t+1023 ∉ a.s.bad ∧ t+1024 ∉ a.s.bad ∧ t+1025 ∉ a.s.bad ∧ t+1026 ∉ a.s.bad

def hit (K R : Finset C) (t : C) :=
  Dense.Hit (K ∪ R) (t+1023) (t+1024) (t+1025) (t+1026)

theorem line {a : Model} {p : Prices} (h : Valid (refCert a) p)
    {K R : Finset C} (hr : R.card = 2) {n r : ℕ} (hkr : K.card ≤ n+r) (hr1 : 1 ≤ r)
    {x t : C} (hf : Aligned x t)
    (hb : hit K R t → Busy a p ∧ Covers a x)
    (hq : ¬ hit K R t → Quiet a p t)
    (hs : r = 1 → n < 450 → (∃ c ∈ K ∪ R, Far x c) → Covers a x →
      Disjoint K R ∧ 2 ≤ (paid a K R).card)
    {L : ℚ} (hL : 0 ≤ L) (hcorr : (∏ i, a.s.boost i) * a.s.q^2049 ≤ p.M * L)
    (hbad : a.s.bad.card ≤ 247)
    (v : C → ℚ) (fit : Fits (cert a K R) K R) (ha : ∀ i, 0 ≤ v i)
    (hv : ∀ i, v i ≤ A (cert a K R) K R i) :
    ∃ c, min ((refCert a).xi * cutB (refCert a).u v c) (formQ (refCert a) v (t+1023) (t+1024) (t+1025) (t+1026) c) ≤
      L * (1 * budget (refCert a) n r) := by
  classical
  let s := cert a K R
  have hP : 0 ≤ P s K R := prod_nonneg fun i _ => (wt_pos s i _ _ _).le
  have hroot := a.rates.2.2.1
  by_cases hhuge : 1800 ≤ K.card
  · have hz : ∃ z, z ∉ a.s.bad := by
      by_contra! hall
      rw [eq_univ_of_forall hall] at hbad
      simp at hbad
    obtain ⟨z,hz⟩ := hz
    have hc := (cut_bound s K R fit ha hv (z+1) (by rw [add_sub_cancel_right]; exact hz)).1
    have hm : busyFee (refCert a) ≤ maxFee (refCert a) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (zero_le_one.trans (refCert a).xi1)
    have hc' : (refCert a).xi * cutB (refCert a).u v (z+1) ≤ maxFee (refCert a) * P s K R := by
      have hcost : ∀ b, s.cost b ≤ max (a.s.cost false) (a.s.cost true) := by
        rintro (_|_)
        · exact le_max_left _ _
        · exact le_max_right _ _
      unfold maxFee
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_right (hcost _) hP)) (zero_le_one.trans (refCert a).xi1)
    refine ⟨_, (min_le_left _ _).trans (hc'.trans ?_)⟩
    exact pay_arc a K R h hr hkr hL hcorr (h.busy0.trans hm) hroot (.inr le_rfl)
      (hhuge.trans hkr) hr1 (Nat.zero_le _) (by
        by_cases hh : hit K R t
        · exact (hb hh).1.huge
        · exact (hq hh).huge)
  have hz : ∃ z, z ∉ (K ∪ R) ∪ a.s.bad := by
    by_contra! hall
    have hh : ((K ∪ R) ∪ a.s.bad).card = 2049 := by rw [eq_univ_of_forall hall]; simp
    have := card_union_le K R
    have := card_union_le (K ∪ R) a.s.bad
    omega
  obtain ⟨z,hz⟩ := hz
  rw [mem_union,not_or] at hz
  have hc := (cut_bound s K R fit ha hv (z+1) (by rw [add_sub_cancel_right]; exact hz.2)).1
  simp only [add_sub_cancel_right, decide_eq_false hz.1] at hc
  refine ⟨z+1,?_⟩
  by_cases hh : hit K R t
  · obtain ⟨hp,hm⟩ := hb hh
    have hc' : (refCert a).xi * cutB (refCert a).u v (z+1) ≤ busyFee (refCert a) * P s K R := by
      unfold busyFee
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hc (zero_le_one.trans (refCert a).xi1)
    refine (min_le_left _ _).trans (hc'.trans ?_)
    by_cases hl : 900 ≤ K.card
    · exact pay_arc a K R h hr hkr hL hcorr h.busy0 hroot (.inr le_rfl)
        (hl.trans hkr) hr1 (Nat.zero_le _) hp.large
    have hi : ∃ c ∈ K ∪ R, Far x c := by
      rcases hh with h|h|h|h
      · exact ⟨_,h,hf.1⟩
      · exact ⟨_,h,hf.2.1⟩
      · exact ⟨_,h,hf.2.2.1⟩
      · exact ⟨_,h,hf.2.2.2⟩
    have hd := one hm hr (by omega) hi
    by_cases hn : 450 ≤ n
    · exact pay_arc a K R h hr hkr hL hcorr h.busy0 hroot (.inr le_rfl) (by omega) hr1 hd hp.long
    by_cases hj : 2 ≤ r
    · exact pay_arc a K R h hr hkr hL hcorr h.busy0 hroot (.inr le_rfl) (Nat.zero_le _) hj hd hp.many
    obtain ⟨hdj,h2⟩ := hs (by omega) (by omega) hi hm
    exact pay_arc a K R h hr hkr hL hcorr h.busy0 le_rfl (.inl hdj) (Nat.zero_le _) hr1 h2 hp.short
  · have hp := hq hh
    have hg := hp.good
    simp only [hit,Dense.Hit,not_or] at hh
    have hu := forced_bound s K R fit ha hv
    have h1 := hu [] _ hh.1 hg.1
    have h2 := hu [t+1023] _ hh.2.1 hg.2.1
    have h3 := hu [t+1023,t+1024] _ hh.2.2.1 hg.2.2.1
    have h4 := hu [t+1023,t+1024,t+1025] _ hh.2.2.2 hg.2.2.2
    rw [show t+1023+1 = t+1024 by ring,decide_eq_false hh.2.1] at h1
    rw [show t+1024+1 = t+1025 by ring,decide_eq_false hh.2.2.1] at h2
    rw [show t+1025+1 = t+1026 by ring,decide_eq_false hh.2.2.2] at h3
    have hm4 : ∀ b, s.force false b ≤ s.force false true := by
      rintro (_|_)
      · exact s.rates.2.2.2.2.2.2.2
      · exact le_rfl
    have h4' := h4.trans (mul_le_mul_of_nonneg_right (hm4 _) hP)
    have hu' : formQ s v (t+1023) (t+1024) (t+1025) (t+1026) (z+1) ≤
        quietFee s * P s K R := by
      unfold formQ quietFee
      rw [add_mul,mul_assoc]
      refine add_le_add hc (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr s.xi1))
      linarith only [h1,h2,h3,h4']
    have hu'' : formQ (refCert a) v (t+1023) (t+1024) (t+1025) (t+1026) (z+1) ≤
        quietFee (refCert a) * P s K R := by
      simpa only [formQ,quietFee,s,refCert,cert,adjusted] using hu'
    refine (min_le_right _ _).trans (hu''.trans ?_)
    exact pay_arc a K R h hr hkr hL hcorr h.quiet0 hroot (.inr le_rfl)
      (Nat.zero_le _) hr1 (Nat.zero_le _) hp.quiet

#print axioms line
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment.Arc

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment.Anchor
open Finset
open Date.Anchor (Arcs Choice Realized length child)
open Date (pair)
noncomputable section
local notation "C" => ZMod 2049

set_option maxHeartbeats 800000

variable {x t : C} {a : Arcs x} {d : Choice a t} {K : Finset C} {s : Cert} {p : Prices}

structure PricesOK (d : Choice a t) (s : Cert) (p : Prices) : Prop where
  valid : Valid s p
  busy : d.Y ≠ ∅ → (∃ z, z ∉ s.bad) ∧ Bill s p (maxFee s) s.root (length d) 1 0 ≤ s.credit
  quiet : d.Y = ∅ → Disjoint (child t) s.bad ∧ Bill s p (quietFee s) s.root (length d) 1 0 ≤ s.credit

theorem line (h : Realized d K) (hp : PricesOK d s p)
    {n r : ℕ} (hkr : K.card ≤ n+r) (hr1 : 1 ≤ r)
    {L : ℚ} (hL : 0 ≤ L) (hcorr : (∏ i, s.boost i) * s.q^2049 ≤ p.M * L)
    (v : C → ℚ) (fit : Fits s K (pair x)) (ha : ∀ i, 0 ≤ v i)
    (hv : ∀ i, v i ≤ A s K (pair x) i) :
    ∃ c, min (s.xi * cutB s.u v c) (formQ s v (t+1023) (t+1024) (t+1025) (t+1026) c) ≤
      L * (s.credit * budget s n r) := by
  classical
  let R := pair x
  have hr : R.card = 2 := card_pair (by
    intro e
    have : (2:C) = 0 := add_eq_left.mp e.symm
    revert this; decide)
  have hP : 0 ≤ P s K R := prod_nonneg fun i _ => (wt_pos s i _ _ _).le
  have hroot := s.rates.2.2.1
  have ht := h.count.trans hkr
  by_cases he : d.Y = ∅
  · obtain ⟨hg,hbill⟩ := hp.quiet he
    have hfree := h.quiet he
    simp only [child,disjoint_insert_left,disjoint_singleton_left] at hg hfree
    have hc := (cut_bound s K R fit ha hv (t+1023+1) (by rw [add_sub_cancel_right]; exact hg.1)).1
    rw [add_sub_cancel_right,decide_eq_false hfree.1] at hc
    have hu := forced_bound s K R fit ha hv
    have h1 := hu [] _ hfree.1 hg.1
    have h2 := hu [t+1023] _ hfree.2.1 hg.2.1
    have h3 := hu [t+1023,t+1024] _ hfree.2.2.1 hg.2.2.1
    have h4 := hu [t+1023,t+1024,t+1025] _ hfree.2.2.2 hg.2.2.2
    rw [show t+1023+1 = t+1024 by ring,decide_eq_false hfree.2.1] at h1
    rw [show t+1024+1 = t+1025 by ring,decide_eq_false hfree.2.2.1] at h2
    rw [show t+1025+1 = t+1026 by ring,decide_eq_false hfree.2.2.2] at h3
    have hm4 : ∀ b, s.force false b ≤ s.force false true := by
      rintro (_|_)
      · exact s.rates.2.2.2.2.2.2.2
      · exact le_rfl
    have h4' := h4.trans (mul_le_mul_of_nonneg_right (hm4 _) hP)
    have hu' : formQ s v (t+1023) (t+1024) (t+1025) (t+1026) (t+1023+1) ≤
        quietFee s * P s K R := by
      unfold formQ quietFee
      rw [add_mul,mul_assoc]
      refine add_le_add hc (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr s.xi1))
      linarith only [h1,h2,h3,h4']
    exact ⟨_,(min_le_right _ _).trans (hu'.trans (pay hp.valid hr hkr hL hcorr
      hp.valid.quiet0 hroot (.inr le_rfl) ht hr1 (Nat.zero_le _) hbill))⟩
  · obtain ⟨⟨z,hz⟩,hbill⟩ := hp.busy he
    have hc := (cut_bound s K R fit ha hv (z+1) (by simpa using hz)).1
    have hm : busyFee s ≤ maxFee s := mul_le_mul_of_nonneg_left (le_max_left _ _) (zero_le_one.trans s.xi1)
    have hc' : s.xi * cutB s.u v (z+1) ≤ maxFee s * P s K R := by
      have hcost : ∀ b, s.cost b ≤ max (s.cost false) (s.cost true) := by
        rintro (_|_) <;> simp
      unfold maxFee
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_right (hcost _) hP)) (zero_le_one.trans s.xi1)
    exact ⟨_,(min_le_left _ _).trans (hc'.trans (pay hp.valid hr hkr hL hcorr
      (hp.valid.busy0.trans hm) hroot (.inr le_rfl) ht hr1 (Nat.zero_le _) hbill))⟩

#print axioms line
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment.Anchor
