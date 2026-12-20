import Uniform2754HighSourceOrderedEventOrdAnchorSlice
import Uniform2754HighSourceOrderedEventOrdGasMono
import Uniform2754HighSourceOrderedEventOrdGasPos

/-!
The transfer uses rational upper bounds on individual activities. No
rationality assumption is needed on the actual forest. For the denominator
we use only the contribution from the empty next slice.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset
noncomputable section
local notation "C" => ZMod 2049
local notation "U" => (8628 / 100000 : ℚ)
set_option maxHeartbeats 1000000
namespace Date.Local

structure Bounds (s : Table) (k v : ℚ) (env : C → ℚ) : Prop where
  kap : s.kap = k
  cap : v + s.bg ≤ s.cap
  bg : ∀ i, env i ≤ s.near i + s.bg

def Allowed (x t : C) (busy : Bool) (i : C) (b : Bool) : Prop :=
  Possible x True i b ∧ (busy = false → i ∈ Anchor.child t → b = false)

structure Miss (k v : ℚ) (env : C → ℚ) (x t : C) (busy : Bool) where
  a : Arc.Model
  p : Prices
  bounds : Bounds a.s k v env
  price : Valid (Arc.refCert a) p
  credit : if busy then Arc.Busy a p ∧ Arc.Covers a x else Arc.Quiet a p t
  corr : (∏ i, a.s.boost i) * a.s.q^2049 ≤ p.M
  size : a.s.bad.card ≤ 247
  cover : ∀ i b n m, Allowed x t busy i (b || decide (i ∈ pair x)) →
    Allowed x t busy (i+1) n → Allowed x t busy (i+1+1) m →
    a.s.allow i b (decide (i ∈ pair x)) n m

structure Met (k v : ℚ) (env : C → ℚ) {x t : C} {a : Anchor.Arcs x}
    (pick : Anchor.Choice a t) where
  s : Cert
  p : Prices
  bounds : Bounds s.toTable k v env
  price : Anchor.PricesOK pick s p
  corr : (∏ i, s.boost i) * s.q^2049 ≤ p.M
  cover : ∀ i b n m, Anchor.possible pick i (b || decide (i ∈ pair x)) →
    Anchor.possible pick (i+1) n → Anchor.possible pick (i+1+1) m →
    s.allow i b (decide (i ∈ pair x)) n m

structure Plan (k v : ℚ) (env : C → ℚ) (x t : C) where
  miss : ∀ busy, Miss k v env x t busy
  arcs : Anchor.Arcs x
  met : ∀ pick : Anchor.Choice arcs t, Met k v env pick

variable {k v : ℚ} {env : C → ℚ} {kapt B : ℝ} {orph : Site → ℝ}
  {rootKid S : Finset Site} {x t : C}

structure Background (v : ℚ) (env : C → ℚ) (kapt B : ℝ) (orph : Site → ℝ) : Prop where
  nonneg : 0 ≤ kapt
  cap : kapt ≤ (v:ℝ)
  lo : ∀ z, 0 ≤ orph z * B * kapt
  hi : ∀ z, orph z * B * kapt ≤ (env (cc z):ℝ)

theorem Background.act (h : Background v env kapt B orph) (rootKid S : Finset Site) (z : Site) :
    0 ≤ siteAct kapt B orph rootKid S z := by
  unfold siteAct
  have := h.nonneg
  have := h.lo z
  split_ifs <;> linarith

theorem upper {s : Cert} (h : Background v env kapt B orph) (b : Bounds s.toTable k v env)
    (hr : rootKid.image cc ⊆ pair x) (z : Site) :
    siteAct kapt B orph rootKid S z ≤ (A s ((kids S).image cc) (pair x) (cc z) : ℝ) := by
  have hbg := (h.hi z).trans (Rat.cast_le.mpr (b.bg (cc z)))
  have hk := h.nonneg
  have hh : (v:ℝ) + (s.bg:ℝ) ≤ (s.cap:ℝ) := by exact_mod_cast b.cap
  have hcap := h.cap
  have hb : (0:ℝ) ≤ s.bg := by exact_mod_cast s.rates.2.2.2.2.2.2.1
  have hm : cc z ∈ (kids S).image cc ↔ z ∈ kids S := by
    constructor
    · intro e
      obtain ⟨y,hy,he⟩ := mem_image.mp e
      rwa [← cc_inj he]
    · exact fun e => mem_image_of_mem cc e
  have hr' : (if z ∈ rootKid then kapt else 0) ≤ (if cc z ∈ pair x then kapt else 0) := by
    split_ifs with h h'
    · exact le_rfl
    · exact (h' (hr (mem_image_of_mem cc h))).elim
    · exact hk
    · exact le_rfl
  push_cast at hbg
  unfold siteAct A Table.upper
  by_cases k : z ∈ kids S <;> by_cases r : cc z ∈ pair x <;>
    simp [hm,k,r] at hr' ⊢ <;> linarith

theorem gas {s : Cert} (h : Background v env kapt B orph) (b : Bounds s.toTable k v env)
    (hr : rootKid.image cc ⊆ pair x) (c t : C) :
    let f := A s ((kids S).image cc) (pair x)
    gasZ (U:ℝ) 6 (siteAct kapt B orph rootKid S) (window (t+1023) 4) nxtRS ≤
      ((min (6 * cutB U f c) (Dense.formQ f (t+1023) (t+1024) (t+1025) (t+1026) c) : ℚ):ℝ) := by
  intro f
  have hv := upper (S := S) (s := s) h b hr
  have hf : ∀ i, 0 ≤ f i := by
    intro i
    obtain ⟨z,rfl⟩ := cc_surj i
    exact_mod_cast (h.act rootKid S z).trans (hv z)
  rw [four_window]
  refine (gasZ_mono (a' := fun z => (f (cc z):ℝ)) (by norm_num) (by norm_num)
    (h.act rootKid S) hv _ _).trans ?_
  have ha := gasZ_le_optA (uQ := U) (by norm_num) (by norm_num) hf (by norm_num : (1:ℝ) ≤ 6)
    ({t+1023,t+1024,t+1025,t+1026} : Finset C) c
  have hb := gasZ_le_formB (uQ := U) (by norm_num) (by norm_num) hf (by norm_num : (1:ℝ) ≤ 6)
    (t+1023) (t+1024) (t+1025) (t+1026) c
  have hform : ((Dense.formQ f (t+1023) (t+1024) (t+1025) (t+1026) c : ℚ):ℝ) =
      formB U 6 f (t+1023) (t+1024) (t+1025) (t+1026) c := by
    unfold Dense.formQ formB
    norm_num
  rw [Rat.cast_min,hform,Rat.cast_mul]
  exact le_min (by norm_num; norm_num at ha; exact ha) hb

end Date.Local
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
