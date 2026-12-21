import Uniform2754HighSourceOrderedEventOrdEarlyBlocks
import Uniform2754HighSourceOrderedEventOrdEarlyTransfers

/-! Concatenate the three days of transfer tables in any certified
order and apply the individual block bounds. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Blocks
open Finset RunChain
open _root_.Uniform2754.EarlyReplay
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
local notation "normCost" => _root_.Uniform2754.EarlyReplay.normalized

structure Inputs where
  order : Fin 3 ≃ ↥days
  day : ↥days → List Scan.Input

def Inputs.factors (x : Inputs) :=
  (List.ofFn x.order).flatMap fun i => (x.day i).map Scan.Input.factor

theorem normalized_all (k : ℕ) (u : Env) (l : List ↥days) (f : ↥days → List Table) :
    normCost k u (l.flatMap f) = (l.map fun i => normCost k u (f i)).prod := by
  induction l with
  | nil => simp [_root_.Uniform2754.EarlyReplay.normalized]
  | cons i l ih =>
    rw [List.flatMap_cons,normalized_append,ih,List.map_cons,List.prod_cons]

variable {R : ℕ → Slice} {b : ℕ → ℚ} {r : Pin → ℝ} {A : Finset Pin} {u : Env} {k : ℕ}

def Priced (B : Blocks R) (b : ℕ → ℚ) (r : Pin → ℝ) (A : Finset Pin)
    (σ : B.States) (k : ℕ) (u : Env) (x : Inputs) : Prop :=
  ∀ i, Scan.Fits (Scan.product (matrix b r A i.val.val)) k u (B.n i) (B.sites i) (σ i) 0 0 (x.day i)

theorem price_days {B : Blocks R} {σ : B.States} {x : Inputs}
    (hk : 0 < k) (hb : ∀ i, 0 ≤ b i) (hr : ∀ p, 0 ≤ r p)
    (h : B.Priced b r A σ k u x) :
    B.cost b r A σ ≤ normCost k u x.factors := by
  rw [Inputs.factors,normalized_all,List.map_ofFn,List.prod_ofFn,cost]
  rw [← Equiv.prod_comp x.order (fun i => B.entry b r A i (σ i))]
  exact prod_le_prod (fun i _ => Scan.pathCost_nn _ (Scan.product_nn _ (matrix_nn hb hr)) _ _ _ _ _)
    (fun i _ => Scan.path_bound _ hk (Scan.product_nn _ (matrix_nn hb hr)) (h (x.order i)))

#print axioms price_days
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Blocks
