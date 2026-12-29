import SignLogCapStream2752
import SignLogCapDirectory2752

/-! See docs/reduction/SignLogCapAlternation2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket
open ShrincsGolfCandidate.Match (newp)
open Uniform2752.GiveUp.LogRows (offers)
open Uniform2752.GiveUp.LogRows.Orders (Index Root pack width)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.GiveUp.LogRows.Orders.Stream (Model Run Rounds block prefixList)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {S U : Type} {r : Model S U} {root : Root} {i : Fin 4}
    {A : ℕ → S → Prop} {tag : RowLabel → Fin 128}

def leftPairs (tag : RowLabel → Fin 128) (root : Root) (j : ℕ) :=
  root.left[j]?.toList.flatMap fun x =>
    (group tag (tag x) (root.right.take j)).map fun y => pack (x,y)

def rightPairs (tag : RowLabel → Fin 128) (root : Root) (j : ℕ) :=
  root.right[j]?.toList.flatMap fun y =>
    (group tag (tag y) (root.left.take (j+1))).map fun x => pack (x,y)

def Agrees (root : Root) (tag : RowLabel → Fin 128) :=
  ∀ x y, root.agree x y = decide (tag x = tag y)

theorem Agrees.even (h : Agrees root tag) (j : ℕ) :
    block root (2*j) = leftPairs tag root j := by
  rw [block,newp,if_pos (show 2*j%2 = 0 by omega),show 2*j/2 = j by omega]
  unfold leftPairs group
  cases root.left[j]? with
  | none => rfl
  | some x =>
    have eq : (fun y => root.agree x y) = (fun y => decide (tag y = tag x)) := by
      funext y
      simp only [h x y,eq_comm (a := tag x)]
    simp only [eq,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.map_map,Function.comp_def]

theorem Agrees.odd (h : Agrees root tag) (j : ℕ) :
    block root (2*j+1) = rightPairs tag root j := by
  rw [block,newp,if_neg (show ¬ (2*j+1)%2 = 0 by omega),show (2*j+1)/2 = j by omega]
  unfold rightPairs group
  cases root.right[j]? with
  | none => rfl
  | some y =>
    have eq : (fun x => root.agree x y) = (fun x => decide (tag x = tag y)) :=
      funext fun x => h x y
    simp only [eq,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.map_map,Function.comp_def]

def room (root : Root) (i : Fin 4) (j : ℕ) :=
  offers i.val - (prefixList root j).length

structure Alternating (r : Model S U) (root : Root) (i : Fin 4) (tag : RowLabel → Fin 128)
    (A : ℕ → S → Prop) : Prop where
  left : ∀ j, j < width i.val → ∀ t, A (2*j) t →
    Run r (A (2*j+1)) t (room root i (2*j)) (leftPairs tag root j)
  right : ∀ j, j < width i.val → ∀ t, A (2*j+1) t →
    Run r (A (2*j+1+1)) t (room root i (2*j+1)) (rightPairs tag root j)

theorem Alternating.rounds (a : Alternating r root i tag A) (h : Agrees root tag) :
    Rounds r root i A := by
  intro j limit
  have split : ∃ k, k < width i.val ∧ (j = 2*k ∨ j = 2*k+1) := ⟨j/2,by omega,by omega⟩
  obtain ⟨k,small,rfl|rfl⟩ := split
  · rw [h.even]
    exact a.left k small
  · rw [h.odd]
    exact a.right k small

end
end Alias29.U2752.LogHeads.Bucket
