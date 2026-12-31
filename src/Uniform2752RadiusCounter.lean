import Uniform2754BlockFold
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset
namespace Reuse
namespace Later
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid validated)
namespace Six
set_option autoImplicit false
theorem chain_bill {q : ℕ} {Z : WideFinal.SmallLane.Panel}
    (ok : WideFinal.SmallLane.Prices q Z) (t : Fin 28) (hq : q = t.val + 1)
    (lo : 3 ≤ q) (hi : q ≤ 6)
    {V : Fin 3 → CountFee} (cert : ∀ i, TaggedOK.ReadyEnd q Z (V i))
    (W : Fin 3 → Counter) (h0 : ∀ i, W i 0 = V i)
    (chain : ∀ i, Chain (Event.width i) q [6,5,4,3,2,1] (W i))
    (H : Thresholds) (v : Fin 3 → Fin 8 → ℕ)
    (price_le : ∀ i (p : Fin 8),
      scaled t (H i t).1 (H i t).2 i (W i) (firstPrice (V i)) p.val ≤
        (v i p : ℚ) / 10^9) :
    (∑ p ∈ range 8, subtotal grid H t p) ≤ ∑ i, ∑ p, ((v i p : ℚ) / 10^9) := by
  have hT (i : Fin 3) : TaggedOK q i (W i) (firstPrice (V i)) := by
    refine TaggedOK.readyInvoice ok lo hi (cert i) i (W i) (h0 i) ?_
    intro m hm
    have := chain i m (by simpa using hm)
    interval_cases m <;> exact this
  have valid : ∀ i, TaggedOK (t.val + 1) i (W i) (firstPrice (V i)) :=
    fun i => hq ▸ hT i
  exact TaggedOK.bill t H W (fun i => firstPrice (V i)) v fun i => ⟨valid i, price_le i⟩

#print axioms chain_bill
end Six
end Later
end Reuse
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
