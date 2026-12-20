import Uniform2754HighSourceOrderedEventOrdRecurCover
import Uniform2754HighSourceOrderedEventOrdRecurFees
import Uniform2754HighSourceOrderedEventOrdRecurEvidence

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur.Input.Layout
open Finset
noncomputable section
local notation "C" => ZMod 2049
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {a : Input} (d : Layout a) (x t : C)

def miss (h : Evidence a) (hm : a.met = false) (hf : Aligned x t) :
    Local.Miss a.k a.v (envelope a.date a.hill x t) x t a.busy := by
  let d := noAnchor a
  let z := d.grid x t
  have g : a.Grid d.fb z := d.verified x t h.checks hf
  have hd := a.discount h.standard
  let b := a.model d.fb z g (a.rates d.fb z h.standard) hd.1 hd.2 (mask x) (mask_disc x t)
  have hp : (∏ i, (z i).boost) = a.mult true false * a.mult false false :=
    d.product x t hf
  have hg : ∀ i, 0 < (z i).boost := fun i => (a.localChecks _ _ g i).1
  refine ⟨b,a.pricesFor false false,⟨rfl,le_rfl,d.bg_bound x t hf⟩,
    a.valid z h.standard hp hg rfl rfl rfl rfl,?_,
    a.correction z false false hp hg,few_bad x t hm,?_⟩
  · have h0 : 0 < a.extra := lt_of_lt_of_le (by norm_num : (0:ℚ) < 2) (le_max_right _ _)
    have hgood : ¬ a.busy → t+1023 ∉ b.s.bad ∧ t+1024 ∉ b.s.bad ∧
        t+1025 ∉ b.s.bad ∧ t+1026 ∉ b.s.bad := by
      intro hy
      have hs : ∀ i ∈ Anchor.child t, i ∉ b.s.bad := by
        intro i hi hb
        exact (mem_filter.mp hb).2 (d.good x t hf (by simpa using hy) i hi)
      simpa [Anchor.child] using hs
    have hx : maxFee (Arc.refCert b) = 6 * max a.low a.high := by
      change 6 * max (a.cost d.fb false) (a.cost d.fb true) = _
      simp [cost,hm]
    have ht := a.missPrice (b := b) hm h.passes rfl rfl rfl h0 rfl rfl hx hgood
    split_ifs at ht ⊢
    · exact ⟨ht,mask_covers x⟩
    · exact ht
  · intro i k n m hh hn hm'
    exact d.cover x t hf i k n m (free_facts x t hm hh)
      (free_facts x t hm hn) (free_facts x t hm hm')

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur.Input.Layout
