import Uniform2754HighSourceOrderedEventOrdSourceCellPay
import Uniform2754HighSourceOrderedEventOrdSourceManyInvoice

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

variable (k : Fin 3) (b : Fin 11) (q : ℕ) (B : Marker.Block) (p : Phase)
  (fee : Fin 4 → ℚ) (v : ℕ → ℚ) {n : ℕ} (z : Population n)

def fixedPay : Value := fun x t =>
  evaluate k b ((B.row p fee).plan q v (Marker.Block.pick p x t)) z

theorem fixed_good (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hv : ∀ i ≤ 16, 0 ≤ v i) :
    Marker.Good (fixedPay k b q B p fee v z) := by
  constructor
  · intro x t
    unfold fixedPay evaluate
    rw [picked_pay]
    exact mul_nonneg (prod_nonneg fun i _ => bit_nn p fee hf i _) (hv _ (min_le_left _ _))
  intro x y h t
  unfold fixedPay evaluate
  rw [picked_pay,picked_pay]
  exact pay_le_pay p fee hf h hv (fun _ _ => le_rfl) _ _

theorem fixed_invoice (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hv : ∀ i ≤ 16, 0 ≤ v i)
    (xs : List Helper) (rs extra : List Schedule)
    (h : List.Forall₂ (priced k z.1 (4*b.val)) xs rs)
    (hp : (extra ++ rs).Perm B.rates) (hz : ∀ R ∈ extra, ∀ d, (R d).low = 0)
    (hx : 0 < (xs.map (fun j => probability j.keep)).prod)
    (value : ℚ)
    (he : (xs.map (fun j => probability j.keep)).prod * value ≤
      iidValue k z.1 (4*b.val) xs (evaluated
        (B.fees.applyDays (fixedPay k b q B p fee v z) [0,1,2,3]) (fun _ => false) 0)) :
    value ≤ ∑ i, (B.row p fee).mass i * evaluate k b ((B.row p fee).plan q v i) z := by
  apply le_of_mul_le_mul_left _ hx
  exact he.trans (many_invoice k z.1 _ xs B p fee rs extra h hp hz _
    _ (fixed_good k b q B p fee v z hf hv) (fun _ _ _ => rfl))

#print axioms fixed_invoice
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
