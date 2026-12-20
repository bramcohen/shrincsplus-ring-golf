import Uniform2754HighSourceOrderedEventOrdBillSingle
import Uniform2754HighSourceOrderedEventOrdIntegerFold

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Bill
variable {D : ℕ} (S : Res) (r : ℕ)

theorem word_prod (rs : List (Days4 D)) :
    markerWord S r rs = (rs.map fun R => point S R 0 + point S R 1 * r).prod := by
  induction rs with
  | nil => rfl
  | cons R rs ih => rw [markerWord,ih,List.map_cons,List.prod_cons]

theorem chain_prod (a b : ℕ → ℕ → ℕ) (hit : ℕ → Bool) (m : ℕ) :
    chain D r a b hit m = ∏ i ∈ range m, single D r (a i) (b i) hit := by
  induction m with
  | zero => simp [chain]
  | succ m ih => rw [chain,ih,prod_range_succ]

theorem chain_eq {m : ℕ} (rs : Fin m → Days4 D)
    (a b : ℕ → ℕ → ℕ) (hit : ℕ → Bool)
    (ha : ∀ i : Fin m, ∀ d : Fin 4, a i.val d.val = (rs i d).resolve)
    (hb : ∀ i : Fin m, ∀ d : Fin 4, b i.val d.val = (rs i d).arrive)
    (hz : ∀ i d, (rs i d).low = 0) (hh : ∀ d : Fin 4, hit d.val = S d) :
    chain D r a b hit m = markerWord S r (List.ofFn rs) := by
  rw [chain_prod,←Fin.prod_univ_eq_prod_range,word_prod,List.map_ofFn,List.prod_ofFn]
  apply prod_congr rfl
  intro i _
  exact single_eq S (rs i) r _ _ _ (ha i) (hb i) (hz i) hh

#print axioms chain_eq
end Packed.Markers.Bill
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
