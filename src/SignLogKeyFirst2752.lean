import Top2752Scan
import Uniform2752KeyTreeLayer

/-! Static queries of the first scan pass, see SignLogKeyScan2752. -/
namespace Alias29.U2752.Top
open ShrincsGolf OracleComp
open Alias29.Images.FieldTree (Node)
open Uniform2752.KeyTreeSep (QAll KeyWord keyWord_wireCircuit qall_bind qall_query qall_pure)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

variable (T : List (Node × Node × Node))

theorem word_tip (j n : Nat) : QAll KeyWord (tipP T j n) :=
  qall_query _ _ _ (keyWord_wireCircuit _ _ _ _ _ _) fun _ => qall_pure _ _

theorem word_ask (j : Nat) (l r : St) (p : Nat × Nat) : QAll KeyWord (askP j l r p) :=
  qall_query _ _ _ (keyWord_wireCircuit _ _ _ _ _ _) fun _ => qall_pure _ _

theorem word_fill (j : Nat) {nl nr : St → OracleComp HashSpec (Bool × St)}
    (left : ∀ s, QAll KeyWord (nl s)) (right : ∀ s, QAll KeyWord (nr s)) :
    ∀ n x, QAll KeyWord (fillP j nl nr n x) := by
  intro n
  induction n with
  | zero => intro x; exact qall_pure _ _
  | succ n ih =>
    intro x
    unfold fillP
    split
    · exact qall_pure _ _
    split
    · refine qall_bind _ _ _ (left _) ?_
      intro a
      split
      · exact ih _
      · exact qall_pure _ _
    · refine qall_bind _ _ _ (right _) ?_
      intro a
      split
      · exact ih _
      · exact qall_pure _ _

theorem word_next (u : Shape) : ∀ s, QAll KeyWord (nextP T u s) := by
  induction u with
  | tip j =>
    intro s
    cases s with
    | join => exact qall_pure _ _
    | tip es =>
      unfold nextP
      split
      · exact qall_bind _ _ _ (word_tip T _ _) fun _ => qall_pure _ _
      · exact qall_pure _ _
  | join j l r il ir =>
    intro s
    cases s with
    | tip => exact qall_pure _ _
    | join es a b n ps =>
      unfold nextP
      split
      · refine qall_bind _ _ _ (word_fill j il ir _ _) ?_
        intro x
        split
        · exact qall_bind _ _ _ (word_ask _ _ _ _) fun _ => qall_pure _ _
        all_goals exact qall_pure _ _
      · exact qall_pure _ _

theorem word_first : QAll KeyWord (firstPass T) :=
  qall_bind _ _ _ (word_fill 1 (word_next T _) (word_next T _) _ _) fun _ => qall_pure _ _

#print axioms word_tip
#print axioms word_ask
#print axioms word_fill
#print axioms word_next
#print axioms word_first
end Alias29.U2752.Top
