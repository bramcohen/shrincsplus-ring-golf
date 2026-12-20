import Uniform2754HighSourceOrderedEventOrdForestMomentCover
import Uniform2754HighSourceOrderedEventOrdForestMomentEvidence
import Uniform2754HighSourceOrderedEventOrdForestMomentStep

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment.Input.Layout
open Finset
open Date (Aligned pair)
open Date.Recur (remAt rem_eq rem_step rem_bounds rem_separate band mem_band card_band pair_positions arcs)
noncomputable section
local notation "C" => ZMod 2049
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {a : Input} (d : Layout a) (x t : C)

def miss (h : Evidence a) (hm : a.met = false) (hf : Aligned x t) :
    Local.Miss a.k a.v (envelope x t) x t a.busy := by
  let d := noAnchor a
  let z := d.grid x t
  have g : a.Grid d.fb z := d.verified x t h.checks hf
  have hd := a.discount h.standard
  let b := a.model d.fb z g (a.rates d.fb z h.standard) hd.1 hd.2 (mask x) (mask_disc x t)
  have hp : (∏ i, (z i).boost) = a.mult true false * a.mult false false :=
    d.product x t hf
  have hg : ∀ i, 0 < (z i).boost := fun i => (a.localChecks _ _ g i).1
  refine ⟨b,a.pricesFor false false,⟨rfl,le_rfl,d.bg_bound x t hf⟩,
    a.valid_prices z h.standard hp hg rfl rfl rfl rfl rfl,?_,
    a.correction z false false hp hg,few_bad x t hm,?_⟩
  · have h0 : 0 < a.extra := lt_of_lt_of_le (by norm_num : (0:ℚ) < 2) (le_max_right _ _)
    have hgood : ¬ a.busy → t+1023 ∉ b.s.bad ∧ t+1024 ∉ b.s.bad ∧
        t+1025 ∉ b.s.bad ∧ t+1026 ∉ b.s.bad := by
      intro hy
      have hs : ∀ i ∈ Date.Anchor.child t, i ∉ b.s.bad := by
        intro i hi hb
        exact (mem_filter.mp hb).2 (d.good x t hf (by simpa using hy) i hi)
      simpa [Date.Anchor.child] using hs
    have hx : maxFee (Arc.refCert b) = a.xi * max a.low a.high := by
      change a.xi * max (a.cost d.fb false) (a.cost d.fb true) = _
      simp [cost,hm]
    have ht := a.missPrice (b := b) hm h.passes rfl rfl rfl h0 rfl rfl hx hgood
    split_ifs at ht ⊢
    · exact ⟨ht,mask_covers x⟩
    · exact ht
  · intro i k n m hh hn hm'
    exact d.cover x t hf i k n m (free_facts x t hm hh)
      (free_facts x t hm hn) (free_facts x t hm hm')

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment.Input.Layout

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment.Input.Layout
open Finset
open Date (Aligned pair)
open Date.Recur (remAt rem_eq rem_step rem_bounds rem_separate band mem_band card_band pair_positions arcs)
noncomputable section
local notation "C" => ZMod 2049
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {a : Input} (d : Layout a) (x t : C)

theorem point (e : C) {n : ℕ} (hl : 1 ≤ n) (hu : n ≤ 2049) :
    ∃ i, remAt e i = n := by
  refine ⟨e-((n-1 : ℕ):C),?_⟩
  have he := rem_eq e (e-((n-1 : ℕ):C)) (by omega : n-1 < 2049)
  rw [Nat.sub_add_cancel hl] at he
  exact he.mpr (sub_sub_cancel _ _)

theorem good_exists (hf : Aligned x t) (hm : a.met = true) (hy : a.busy = true) :
    ∃ i, (d.grid x t i).good = true := by
  by_cases hp : ∃ b, d.pos b ≠ 0
  · obtain ⟨b,hb⟩ := hp
    have hl := (d.valid b).resolve_left hb
    have hs : size b ≤ 69 := by cases b <;> decide
    obtain ⟨i,hi⟩ := point (endAt x t b) (by omega : 1 ≤ d.pos b) (by omega)
    refine ⟨i,?_⟩
    rw [d.active x t hf b i (by omega),hi]
    simp [cell,not_le.mpr hl.1,anchor]
  · push Not at hp
    obtain ⟨i,hi⟩ := point (t+1031) (by decide : 1 ≤ 915) (by decide)
    refine ⟨i,?_⟩
    rw [d.active x t hf false i (by change remAt (t+1031) i ≤ 915; omega)]
    simp [endAt,hi,cell,size,hp,fb,hm,hy]

theorem amount (hm : a.met = true) (hy : a.busy = true) :
    a.cost d.fb true = (if d.paid true || d.paid false then 0 else a.high) := by
  by_cases hl : d.pos true = 0 <;> by_cases hr : d.pos false = 0 <;>
    simp [cost,fb,paid,hm,hy,hl,hr]

def met (h : Evidence a) {hf : Aligned x t}
    (p : Date.Anchor.Choice (arcs hf) t) (hp : Match p d) :
    Local.Met a.k a.v (envelope x t) p := by
  let z := d.grid x t
  have g : a.Grid d.fb z := d.verified x t h.checks hf
  have hm := hp.met
  have hd : ∀ i, (z i).disc = 1 := by
    have hw : a.disc = 1 := by simp [disc,hm]
    intro i
    have he (b : Bool) (n : ℕ) : (d.cell b n).disc = 1 := by
      unfold cell zone
      split_ifs <;> simp [basic,flat,scaled,raw,anchor,hw]
    simp only [z,grid]
    split_ifs <;> first | exact he _ _ | exact hw
  let s := a.make d.fb z g (a.rates d.fb z h.standard) hd
  have hg : ∀ i, 0 < (z i).boost := fun i => (a.localChecks _ _ g i).1
  have hprod := d.product x t hf
  refine ⟨s,a.pricesFor (d.paid true) (d.paid false),⟨rfl,le_rfl,d.bg_bound x t hf⟩,
    ⟨a.valid_prices z h.standard hprod hg rfl rfl rfl rfl rfl,?_,?_⟩,
    a.correction z _ _ hprod hg,?_⟩
  · intro hy
    have hb := hp.busy.mpr hy
    obtain ⟨i,hi⟩ := d.good_exists x t hf hm hb
    refine ⟨⟨i,fun e => (mem_filter.mp e).2 hi⟩,?_⟩
    have hx : maxFee s = a.xi * (if d.paid true || d.paid false then a.low else max a.low a.high) := by
      change a.xi * max a.low (a.cost d.fb true) = _
      rw [d.amount hm hb]
      have hl : 0 ≤ a.low := by unfold low; split <;> norm_num
      split <;> simp [hl]
    rw [show Date.Anchor.length p = span (d.paid true) (d.paid false) by
      simp [Date.Anchor.length,span,paid,hp.left,hp.right,hy,ite_not]]
    exact a.meetBusy hm hb h.passes _ _ rfl hx
  · intro hy
    have hb : a.busy = false := by
      cases he : a.busy
      · rfl
      · exact (hp.busy.mp he hy).elim
    refine ⟨disjoint_left.mpr (fun i hi e => (mem_filter.mp e).2 (d.good x t hf hb i hi)),?_⟩
    have hr : d.paid false = false := by simp [paid,hp.right.mpr (p.quiet hy)]
    rw [hr,show Date.Anchor.length p = (if d.paid true then 0 else 900) by
      simp [Date.Anchor.length,paid,hp.left,hy,ite_not]]
    exact a.meetQuiet hm hb h.passes _ rfl rfl
  · intro i k n m hh hn hm'
    exact d.cover x t hf i k n m (hp.valid _ _ hh) (hp.valid _ _ hn) (hp.valid _ _ hm')

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment.Input.Layout

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment
open Date (Aligned pair)
open Date.Recur (arcs)
open Input (K lam)
local notation "C" => ZMod 2049
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

def row (i : Fin 15) : Input := ⟨i,false,0⟩

theorem plan_exists (i : Fin 15) (x t : C) (hf : Aligned x t) :
    Nonempty (Local.Plan (row i).k (row i).v (row i).u (row i).L (row i).xi
      (row i).k (envelope x t) x t) := by
  let matchRow (s : Table) := Local.Match s (row i).u (row i).L (row i).xi (row i).k
  have miss (busy : Bool) :
      ∃ m : Local.Miss (row i).k (row i).v (envelope x t) x t busy, matchRow m.a.s := by
    cases busy
    · exact ⟨Input.Layout.miss x t (miss_cases i false) rfl hf,⟨rfl,rfl,rfl,rfl⟩⟩
    · exact ⟨Input.Layout.miss x t (miss_cases i true) rfl hf,⟨rfl,rfl,rfl,rfl⟩⟩
  have met (pick : Date.Anchor.Choice (arcs hf) t) :
      ∃ m : Local.Met (row i).k (row i).v (envelope x t) pick, matchRow m.s.toTable := by
    obtain ⟨n,hn,d,hd⟩ := Input.Layout.choose_layout x t hf pick i
    exact ⟨d.met x t (meet_cases i hn) pick hd,⟨rfl,rfl,rfl,rfl⟩⟩
  exact ⟨⟨fun j => (miss j).choose,fun j => (miss j).choose_spec,arcs hf,
    fun p => (met p).choose,fun p => (met p).choose_spec⟩⟩

theorem moment_active (i : Fin 15) (p t : C)
    {kapt B : ℝ} {orph : Site → ℝ} {rootKid S : Finset Site} {l : List ℕ}
    (h : Date.Local.Background (row i).v (envelope (2*p-2) t) kapt B orph)
    (hR : rootKid.image cc ⊆ pair (2*p-2)) (hf : Aligned (2*p-2) t)
    (hl : runsOf S = some l) (hne : S.Nonempty) :
    gasZ (row i).u (K i.succ) (siteAct kapt B orph rootKid S)
      (window (t+1023) 4) nxtRS ≤
      slicePot (lam i.castSucc) (K i.castSucc) (K i.castSucc) S (window (p+1023) 4) l :=
  active_bound h p t hR hf (Classical.choice (plan_exists i _ _ hf)) hl hne

#print axioms moment_active
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment
