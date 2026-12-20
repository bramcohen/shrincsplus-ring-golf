import Uniform2754LatePrefixTree
import Uniform2754LatePrefixBranch

/-! Charge a node only for completions agreeing with its trace prefix.
A local witness for each positive completion suffices for a list cover. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
abbrev Tariff (n j : ℕ) := Trace n j → Bill n

structure Frame (n j : ℕ) where
  prefixTrace : Trace n j
  P : Ticket → Prop
  H : Conditions n
  state : State
  factor : ℚ

namespace Frame
variable (q : Tariff n j) (t : ℕ) (u : Frame n j)

def node : Node n :=
  ⟨u.P,u.H,fun x y => slice t u.prefixTrace (fun b => q b x y),u.state,u.factor⟩

def holds (t : ℕ) (u : Frame n j) (x : Ticket) (y : Fin n → Ticket) (b : Trace n j) :=
  u.P x ∧ history u.H y ∧ agrees t u.prefixTrace b

theorem cut_eq (x : Ticket) (y : Fin n → Ticket) :
    (node q t u).cut x y = ∑ b, if holds t u x y b then q b x y else 0 := by
  by_cases p : u.P x
  · by_cases h : history u.H y <;> simp [Node.cut,node,holds,p,h,slice]
  · simp [Node.cut,node,holds,p]

theorem cover (l : List (Frame n j)) (nn : ∀ b x y, 0 ≤ q b x y)
    (hit : ∀ x y b, 0 < q b x y → holds t u x y b →
      ∃ v ∈ l, holds (t+1) v x y b) :
    (node q t u).charge ≤ ((l.map (node q (t+1))).map Node.charge).sum := by
  apply child_list
  intro x y
  rw [List.map_map]
  simp only [Function.comp_def,cut_eq]
  exact branch_cover l (holds t u x y) (fun v => holds (t+1) v x y)
    (fun b => q b x y) (fun b => nn b x y) (hit x y)

theorem finish (f : State → ℚ)
    (last : ∀ x y, u.P x → history u.H y → q u.prefixTrace x y ≤ u.factor * f u.state) :
    (node q (j+1) u).charge ≤ (node q (j+1) u).cap f := by
  apply Node.leaves
  intro x y p h
  simp only [node,slice_done (Nat.le_succ j)]
  exact last x y p h

def first (k : Fin 3) (o : Fin (Event.width k)) (S : Finset (Fin n)) : Frame n j :=
  ⟨fun _ => none,parentEvent k o,ownerLane k (fixedOwner k o) S,startState S.card,1⟩

theorem first_node (k : Fin 3) (o : Fin (Event.width k)) (S : Finset (Fin n)) :
    node q 0 (first k o S) = rootNode k (fun x y => ∑ b, q b x y) o S := by
  simp only [node,first,slice_root,rootNode]

#print axioms cover
#print axioms first_node
end Frame
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
