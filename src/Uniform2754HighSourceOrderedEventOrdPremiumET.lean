import Uniform2754HighSourceOrderedEventOrdPremiumStep
import Uniform2754HighSourceOrderedEventOrdPremiumChain

/-! Block transitions on real buckets, priced by a sequence of grid
certificates. This estimates the resulting ET. Identifying the residual
law after a step is a separate requirement. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

structure BlockData (q : ℕ) (X : Type) where
  index : ℕ → ℕ
  days : ℕ → Finset (Fin 4)
  hist : ℕ → X → Fin q → Ticket → Prop
  read : ℕ → X → Ticket → RE
  dest : ℕ → X → ℕ → X

variable {q : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    (k : Fin 3) (x : Ticket) (D : BlockData q X)

def kernelT (i : ℕ) (z : X) :=
  transition k x (D.index i) (D.days (D.index i)) (D.hist i z) (D.read i z) (D.dest i z)

structure RowInput (u j : ℕ) (V : ℕ → X → ℚ) (i : ℕ) (z : X) where
  p : ↥(D.days (D.index i)) → ℚ
  date : 4 * D.index i + 4 ≤ 46
  direct : ∀ y d, (D.read i z y).r d = true ↔ resolves k x y (4 * D.index i + d.val)
  cert : PriceCertificate k x (D.index i) (D.days (D.index i)) (D.hist i z)
    (D.read i z) (fun n => V i (D.dest i z n)) u j p
  price : reference (D.days (D.index i)) (D.hist i z) (D.read i z) p
    (fun e => V i (D.dest i z (countC e))) ≤ probability (history (D.hist i z)) * V (i+1) z

def cellScale (u j : ℕ) (days : ℕ → Finset (Fin 4)) : ℚ :=
  if cutoffCell u j then (if suffixDays (days (firstQ j)) then 2 else 4) else 1

theorem kernel_bound (u j n : ℕ) (V : ℕ → X → ℚ) (g : X → ℚ)
    (hi : Set.InjOn D.index ↑(range n)) (hv : ∀ i z, 0 ≤ V i z)
    (h0 : ∀ z, g z ≤ V 0 z)
    (rows : ∀ i < n, ∀ z, RowInput k x D u j V i z) (z : X) :
    ET (kernelT k x D) g n z ≤ cellScale u j D.days * V n z := by
  refine cell_et u j D.days D.index (kernelT k x D) g V n hi
    (fun i _ z w => transition_nn _ _ _ _ _ _ _ _) h0 ?_ (hv n) z
  intro i h y
  let r := rows i h y
  exact certified_step k x (D.index i) (D.days (D.index i)) (D.hist i y) (D.read i y)
    (D.dest i y) u j r.p r.date r.direct (V i) (V (i+1) y) (hv _ _) r.cert r.price

#print axioms kernel_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
