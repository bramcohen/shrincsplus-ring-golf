import Uniform2754HighSourceOrderedEventOrdSourceJournal
import Uniform2754HighSourceOrderedEventOrdSourceChargeNN

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

def consecutive (a : ℕ) : ℕ → List (Fin 4) → Prop
  | _, [] => True
  | t, d :: ds => a+d.val = t ∧ consecutive a (t+1) ds

def supports (k : Fin 3) (r s : Ticket) (a : ℕ)
    (P A : Fin 4 → Ticket → Prop) (ds : List (Fin 4)) :=
  ∀ d ∈ ds, ¬onS k r s (a+d.val) →
    (resolves k r s (a+d.val) → P d s) ∧ (onS k r s (a+d.val+1) → A d s)

def excess (r : Ticket) (f : Value) (x : Res) (n a : ℕ)
    (P A : Fin 4 → Ticket → Prop) (s : Ticket) (d : Fin 4) (ds : List (Fin 4)) :=
  (if P d s then f (paid d x) n - f x n else 0) +
    (if A d s then carry r f x n a d ds s else 0)

theorem excess_parts (r : Ticket) {f : Value} (hf : Marker.Good f) (x : Res) (n a : ℕ)
    (P A : Fin 4 → Ticket → Prop) (s : Ticket) (d : Fin 4) (ds : List (Fin 4)) :
    let v := excess r f x n a P A s d ds
    0 ≤ v ∧ (P d s → f (paid d x) n - f x n ≤ v) ∧
      (A d s → carry r f x n a d ds s ≤ v) := by
  have hp := sub_nonneg.mpr (hf.mono (pay_le d x) n)
  have ha : 0 ≤ carry r f x n a d ds s := escort_nn _ hf _ _ _ _ _
  dsimp only [excess]
  by_cases h : P d s <;> by_cases g : A d s <;> simp [h,g,hp,ha,add_nonneg hp ha]

#print axioms excess_parts
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
