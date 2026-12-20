import Uniform2754HighSourceOrderedEventOrdMarkerEnclose

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Marker

inductive State
  | active
  | companion
  | spent

abbrev Schedule := Fin 4 → Rate
abbrev Value := Res → ℕ → ℚ
abbrev Price := State → Value

def paid (d : Fin 4) (x : Res) : Res := fun i => if i = d then true else x i

theorem pay_le (d : Fin 4) (x : Res) : x ≤ paid d x := by
  intro i
  by_cases he : i = d <;> simp [paid,he]

theorem pay_mono (d : Fin 4) {x y : Res} (h : x ≤ y) : paid d x ≤ paid d y := by
  intro i
  unfold paid
  split
  · exact le_rfl
  exact h i

def tick (d : Fin 4) (r : Rate) (p : Price) : Price
  | .active, x, n => r.active (p .active x n) (p .active (paid d x) n) (p .companion x n)
  | .companion, x, n => r.scale * ((p .companion (paid d x) n + p .spent (paid d x) n)/2)
  | .spent, x, n => r.scale * p .spent x n

def roll (R : Schedule) (f : Value) : List (Fin 4) → Price
  | [] => fun s x n => match s with
    | .companion => f x (n+1)
    | _ => f x n
  | d :: ds => tick d (R d) (roll R f ds)

structure Good (f : Value) : Prop where
  nn : ∀ x n, 0 ≤ f x n
  mono : ∀ {x y : Res}, x ≤ y → ∀ n, f x n ≤ f y n

#print axioms pay_mono
end Marker
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
