import Uniform2754ChainOrderedProofTwin
import Uniform2754ChainOrderedProofLaw
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

namespace Auxiliary
variable {H : Ticket → Prop} {t d : ℕ}

/-- The new slot has no incoming restrictions. Only the physical slot
has to preserve the marked prefix. -/
def pool (H : Ticket → Prop) := batchOf H ×ˢ (univ : Finset Ticket)

theorem twinsPool (out : Bool) (stable : Exposed k d H) (z : Ticket × Ticket)
    (m : z ∈ pool H) : twins d out z ∈ pool H := by
  simp only [pool, mem_product, mem_univ, and_true, takeTicket] at m ⊢
  unfold twins
  split
  · exact stable _ (by omega : d ≤ d+1) _ _ _ m
  exact m

theorem twinsSum (out : Bool) (stable : Exposed k d H) (l : d < 46)
    (F : Ticket × Ticket → ℚ) :
    (∑ z ∈ pool H, F (twins d out z)) = ∑ z ∈ pool H, F z :=
  sum_bij' (fun z _ => twins d out z) (fun z _ => twins d out z)
    (twinsPool out stable) (twinsPool out stable)
    (fun z _ => twinsSelf out l z) (fun z _ => twinsSelf out l z) (fun _ _ => rfl)

/-- Swap only directions starting at the common child edge d. In
particular the original ranks stay with the physical ticket. -/
def exchange (d : ℕ) (z : Ticket × Ticket) :=
  (graft (d-1) z.1 z.2, graft (d-1) z.2 z.1)

theorem exchangePool (stable : Exposed k d H) (z : Ticket × Ticket)
    (m : z ∈ pool H) : exchange d z ∈ pool H := by
  simp only [pool, mem_product, mem_univ, and_true, takeTicket] at m ⊢
  exact stable _ (by omega : d ≤ d-1+1) _ _ _ m

theorem exchangeSelf (d : ℕ) (z : Ticket × Ticket) : exchange d (exchange d z) = z :=
  Prod.ext (ungraft _ _ _) (ungraft _ _ _)

theorem exchangeSum (stable : Exposed k d H) (F : Ticket × Ticket → ℚ) :
    (∑ z ∈ pool H, F (exchange d z)) = ∑ z ∈ pool H, F z :=
  sum_bij' (fun z _ => exchange d z) (fun z _ => exchange d z)
    (exchangePool stable) (exchangePool stable)
    (fun z _ => exchangeSelf d z) (fun z _ => exchangeSelf d z) (fun _ _ => rfl)

def edge (d t : ℕ) (b : Bool) := if t = d then !b else b

def encode (j d : ℕ) (x v : Ticket) : Ticket :=
  Wide.draw.symm ((Wide.draw v).1, (fun i =>
    if d ≤ i.val then
      if Event.turn v j = Event.turn x i.val then !(edge d i.val (Event.turn v i.val))
      else edge d i.val (Event.turn v i.val)
    else Event.turn v i.val), (Wide.draw v).2.2)

theorem readCode (j d : ℕ) (x v : Ticket) (ht : t < 46) :
    Event.turn (encode j d x v) t =
      if d ≤ t then
        if Event.turn v j = Event.turn x t then !(edge d t (Event.turn v t))
        else edge d t (Event.turn v t)
      else Event.turn v t := by
  change (Wide.draw (encode j d x v)).2.1 ⟨t,ht⟩ = _
  rw [encode,Equiv.apply_symm_apply]

theorem encodeSelf (lo : j < d) (hi : d < 46) (x v : Ticket) :
    encode j d x (encode j d x v) = v := by
  apply Wide.draw.injective
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [encode,Equiv.apply_symm_apply]
  · funext i
    change Event.turn (encode j d x (encode j d x v)) i.val = Event.turn v i.val
    rw [readCode _ _ _ _ i.isLt, readCode _ _ _ _ (lo.trans hi), if_neg (by omega : ¬d ≤ j),
      readCode _ _ _ _ i.isLt]
    unfold edge
    split_ifs <;> simp
  simp only [encode,Equiv.apply_symm_apply]

theorem encodeSum (lo : j < d) (hi : d < 46) (H : Ticket → Prop) (x : Ticket)
    (F : Ticket × Ticket → ℚ) :
    (∑ z ∈ pool H, F (z.1,encode j d x z.2)) = ∑ z ∈ pool H, F z := by
  unfold pool
  rw [sum_product,sum_product]
  refine sum_congr rfl fun a _ => ?_
  exact Equiv.sum_comp (Function.Involutive.toPerm (encode j d x) (encodeSelf lo hi x))
    (fun v => F (a,v))

def couple (j d : ℕ) (x : Ticket) (out : Bool) (z : Ticket × Ticket) :=
  let w := exchange d (twins d out z)
  (w.1,encode j d x w.2)

theorem coupleSum (lo : j < d) (hi : d < 46) (stable : Exposed k d H)
    (x : Ticket) (out : Bool) (F : Ticket × Ticket → ℚ) :
    (∑ z ∈ pool H, F (couple j d x out z)) = ∑ z ∈ pool H, F z := by
  let G := fun z : Ticket × Ticket => F (z.1, encode j d x z.2)
  exact (twinsSum out stable hi (fun z => G (exchange d z))).trans
    ((exchangeSum stable G).trans (encodeSum lo hi H x F))

theorem relative (lo : j < d) (start : d ≤ t) (hi : t < 46)
    (x : Ticket) (out : Bool) (z : Ticket × Ticket) :
    let v := (couple j d x out z).2
    Event.turn v t = Event.turn v j ↔
      edge d t (Event.turn (twins d out z).1 t) ≠ Event.turn x t := by
  simp only [couple,exchange,readCode _ _ _ _ hi,readCode _ _ _ _ (show j < 46 by omega),
    if_pos start,if_neg (not_le.mpr lo),graftDir _ _ _ hi,if_pos (show d-1 < t by omega)]
  generalize edge d t _ = b
  generalize Event.turn (graft _ _ _) j = c
  cases b <;> cases c <;> cases Event.turn x t <;> decide

#print axioms coupleSum
#print axioms relative
end Auxiliary
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
