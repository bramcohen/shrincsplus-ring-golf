import Uniform2754LightBillStrips
import Uniform2752LightReceiptPlan
import Uniform2752LightLiveData

/-! UNTESTED. Independent subtotals for fixed k cover the entire triangular prefix without a table of individual cells. -/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace BankLoad


open _root_.Uniform2754.LightNumericBill (Payload Strips packBill fromStrips fromStrips_eq)
open _root_.Uniform2754.LightCost (sumTo)

def stripTest (q : ℕ) (v : PrefixBounds) (s : Strips) (b : ℕ) (i : Fin 3) (k : ℕ) :=
  decide (s b i k = _root_.Uniform2754.LightCost.sumTo (v b i k) (q+1-k))

theorem strips_payload (t : Fin 28) (F : FittedLoad) (hits : Fin 3 → ℕ → ℕ)
    (v : PrefixBounds) (root : Payload) (s : Strips)
    (front : ∀ i, ∀ n < 36, root i n =
      if n < 12 then F.base i 6 (n/2) (n%2) else hits i (n-12))
    (paid : ∀ b, 1 ≤ b → b ≤ 7 → ∀ i, ∀ k ≤ t.val+1,
      stripTest (t.val+1) v s b i k = true) :
    payloadSlice (t.val+1) (fromStrips (t.val+1) root s) =
      payloadSlice (t.val+1) (packBill (pooledInputs t F hits
        (fun b i => tileTotal (t.val+1) (v b i)))) := by
  funext i n
  have hn : n.val < 43 := by
    have h := n.isLt
    split at h <;> omega
  refine fromStrips_eq (t.val+1) root s (pooledInputs t F hits
    (fun b i => tileTotal (t.val+1) (v b i))) ?_ ?_ i n.val hn
  · intro j m hm
    rw [front j m hm, packBill, if_pos hm] <;> rfl
  · intro b lo hi j
    change _root_.Uniform2754.LightCost.sumTo (s b j) (t.val+1+1) = tileTotal (t.val+1) (v b j)
    rw [tileTotal, lightSumTo_eq, lightSumTo_eq]
    refine sum_congr rfl fun k hk => ?_
    have bound := mem_range.mp hk
    simpa only [stripTest, decide_eq_true_eq] using paid b lo hi j k (by omega)

#print axioms strips_payload
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
