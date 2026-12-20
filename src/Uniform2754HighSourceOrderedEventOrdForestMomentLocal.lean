import Uniform2754HighSourceOrderedEventOrdForestMomentLines
import Uniform2754HighSourceOrderedEventOrdLocalReal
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

set_option maxHeartbeats 1000000
namespace ForestMoment.Local
open Date (Possible pair)
open Date.Local (Background)


structure Bounds (s : Table) (k v : ℚ) (env : C → ℚ) : Prop where
  kap : s.kap = k
  cap : v + s.bg ≤ s.cap
  bg : ∀ i, env i ≤ s.near i + s.bg

def Allowed (x t : C) (busy : Bool) (i : C) (b : Bool) : Prop :=
  Possible x True i b ∧ (busy = false → i ∈ Date.Anchor.child t → b = false)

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

structure Met (k v : ℚ) (env : C → ℚ) {x t : C} {a : Date.Anchor.Arcs x}
    (pick : Date.Anchor.Choice a t) where
  s : Cert
  p : Prices
  bounds : Bounds s.toTable k v env
  price : Anchor.PricesOK pick s p
  corr : (∏ i, s.boost i) * s.q^2049 ≤ p.M
  cover : ∀ i b n m, Date.Anchor.possible pick i (b || decide (i ∈ pair x)) →
    Date.Anchor.possible pick (i+1) n → Date.Anchor.possible pick (i+1+1) m →
    s.allow i b (decide (i ∈ pair x)) n m

structure Match (s : Table) (u L xi credit : ℚ) : Prop where
  run : s.u = u
  price : s.lam = L
  hit : s.xi = xi
  parent : s.credit = credit

structure Plan (k v u L xi credit : ℚ) (env : C → ℚ) (x t : C) where
  miss : ∀ busy, Miss k v env x t busy
  miss_eq : ∀ b, Match (miss b).a.s u L xi credit
  arcs : Date.Anchor.Arcs x
  met : ∀ pick : Date.Anchor.Choice arcs t, Met k v env pick
  met_eq : ∀ pick, Match (met pick).s.toTable u L xi credit

variable {k v : ℚ} {env : C → ℚ} {kapt B : ℝ} {orph : Site → ℝ}
  {rootKid S : Finset Site} {x t : C}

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
    gasZ (s.u:ℝ) s.xi (siteAct kapt B orph rootKid S) (window (t+1023) 4) nxtRS ≤
      ((min (s.xi * cutB s.u f c) (formQ s f (t+1023) (t+1024) (t+1025) (t+1026) c) : ℚ):ℝ) := by
  intro f
  have hv := upper (S := S) (s := s) h b hr
  have hf : ∀ i, 0 ≤ f i := by
    intro i
    obtain ⟨z,rfl⟩ := cc_surj i
    exact_mod_cast (h.act rootKid S z).trans (hv z)
  have hu : (0 : ℝ) ≤ s.u := by exact_mod_cast s.u0
  have hx : (1 : ℝ) ≤ s.xi := by exact_mod_cast s.xi1
  rw [Date.four_window]
  refine (gasZ_mono (a' := fun z => (f (cc z):ℝ)) hu hx
    (h.act rootKid S) hv _ _).trans ?_
  have ha := gasZ_le_optA (uQ := s.u) s.u0 s.u1 hf hx
    ({t+1023,t+1024,t+1025,t+1026} : Finset C) c
  have hb := gasZ_le_formB (uQ := s.u) s.u0 s.u1 hf hx
    (t+1023) (t+1024) (t+1025) (t+1026) c
  have hform : ((formQ s f (t+1023) (t+1024) (t+1025) (t+1026) c : ℚ):ℝ) =
      formB s.u s.xi f (t+1023) (t+1024) (t+1025) (t+1026) c := by
    unfold formQ formB
    push_cast
    rfl
  rw [Rat.cast_min,hform,Rat.cast_mul]
  exact le_min ha hb

end ForestMoment.Local
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
