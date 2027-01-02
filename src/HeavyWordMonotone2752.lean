import HeavyWordExact2752
import HeavyRowBridge2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff

theorem scalar_nn {s x : Amount} (hs : 0 ≤ s) (hx : 0 ≤ x) : 0 ≤ scalar s x :=
  ⟨mul_nonneg hs.1 hx.1,
    add_nonneg (mul_nonneg hs.2 hx.1) (mul_nonneg hs.1 hx.2)⟩

theorem scalar_le {s t x y : Amount} (hs : 0 ≤ s) (hx : 0 ≤ x)
    (a : s ≤ t) (b : x ≤ y) : scalar s x ≤ scalar t y :=
  ⟨mul_le_mul a.1 b.1 hx.1 (hs.1.trans a.1),add_le_add
    (mul_le_mul a.2 b.1 hx.1 (hs.2.trans a.2))
    (mul_le_mul a.1 b.2 hx.2 (hs.1.trans a.1))⟩

theorem fold_le {n : ℕ} (x y : Fin n → Amount)
    (nn : ∀ i, 0 ≤ x i) (le : ∀ i, x i ≤ y i)
    (s t : Amount) (hs : 0 ≤ s) (a : s ≤ t) :
    (List.ofFn x).foldl scalar s ≤ (List.ofFn y).foldl scalar t := by
  induction n generalizing s t with
  | zero => simpa using a
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.foldl_cons,List.foldl_cons]
    exact ih (fun i => x i.succ) (fun i => y i.succ) (fun i => nn i.succ)
      (fun i => le i.succ) _ _ (scalar_nn hs (nn 0)) (scalar_le hs (nn 0) a (le 0))

theorem local_nn (p : Rates) (j : ℕ) (z : Fin 11) (l : Entry) :
    0 ≤ localRates p j z l := by
  unfold localRates
  refine ⟨p.hp z l,add_nonneg (p.hc z l) ?_⟩
  split
  · exact mul_nonneg p.hn (p.hp z l)
  exact le_rfl

theorem local_le (v : Data) (k : Fin 3) (j : ℕ) (z : Fin 11) (l : Entry) :
    localRates (rates (exactData v) k j) j z l ≤ localRates (rates v k j) j z l := by
  have h := exact_le v k j z l none none
  unfold localRates
  refine ⟨h,add_le_add (modified_le v k j z l) ?_⟩
  split
  · exact mul_le_mul_of_nonneg_left h (normal_nn v)
  exact le_rfl

#print axioms scalar_nn
#print axioms scalar_le
#print axioms fold_le
#print axioms local_nn
#print axioms local_le
end WordTariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
