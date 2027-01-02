import Top2752Scan
import Uniform2752KeyTreeLayer
import Top2752Recovery
namespace Alias29.U2752.Top
section
open ShrincsGolf OracleComp
open Alias29.Images.FieldTree (Node)
open Uniform2752.KeyTreeSep (QAll KeyWord keyWord_wireCircuit qall_bind qall_query qall_pure)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

/-- The scan can only request a tip or a join. Keep the predicate
abstract so that the key test and the startup guard share the same induction. -/
structure ScanQueries (P : Query → Prop) : Prop where
  tip : ∀ j n t, P (tipQuery j n t)
  join : ∀ j l r, P (joinQuery j l r)

variable {P : Query → Prop} (g : ScanQueries P)
include g
variable (T : List (Node × Node × Node))

theorem word_tip (j n : Nat) : QAll P (tipP T j n) :=
  qall_query _ _ _ (g.tip _ _ _) fun _ => qall_pure _ _

theorem word_ask (j : Nat) (l r : St) (p : Nat × Nat) : QAll P (askP j l r p) :=
  qall_query _ _ _ (g.join _ _ _) fun _ => qall_pure _ _

omit g in
theorem word_fill (j : Nat) {nl nr : St → OracleComp HashSpec (Bool × St)}
    (left : ∀ s, QAll P (nl s)) (right : ∀ s, QAll P (nr s)) :
    ∀ n x, QAll P (fillP j nl nr n x) := by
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

theorem word_next (u : Shape) : ∀ s, QAll P (nextP T u s) := by
  induction u with
  | tip j =>
    intro s
    cases s with
    | join => exact qall_pure _ _
    | tip es =>
      unfold nextP
      split
      · exact qall_bind _ _ _ (word_tip g T _ _) fun _ => qall_pure _ _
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
        · exact qall_bind _ _ _ (word_ask g _ _ _ _) fun _ => qall_pure _ _
        all_goals exact qall_pure _ _
      · exact qall_pure _ _

theorem word_first : QAll P (firstPass T) :=
  qall_bind _ _ _ (word_fill 1 (word_next g T _) (word_next g T _) _ _) fun _ => qall_pure _ _
end
section
open ShrincsGolf OracleComp
open Alias29.Images.FieldTree (Node)
open Uniform2752.KeyTreeSep (QAll KeyWord keyWord_wireCircuit qall_bind qall_query qall_pure)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

variable {P : Query → Prop} (g : ScanQueries P)
include g
variable (T : List (Node × Node × Node))

theorem word_askB (j : Nat) (le re : List Ent) (p : Nat × Nat) : QAll P (askB j le re p) :=
  qall_query _ _ _ (g.join _ _ _) fun _ => qall_pure _ _

theorem word_tips (j : Nat) : ∀ m es, QAll P (tipsB T j m es) := by
  intro m
  induction m with
  | zero => intro es; exact qall_pure _ _
  | succ m ih =>
    intro es
    unfold tipsB
    exact qall_bind _ _ _ (word_tip g T j _) fun _ => ih _

theorem word_more (j n : Nat) (le re X Y : List Ent) :
    ∀ f es s q, QAll P (moreB j n le re X Y f es s q) := by
  intro f
  induction f with
  | zero => intro es s q; exact qall_pure _ _
  | succ f ih =>
    intro es s q
    unfold moreB
    split
    · exact qall_pure _ _
    cases q with
    | cons => exact qall_bind _ _ _ (word_askB g _ _ _ _) fun _ => ih _ _ _
    | nil =>
      dsimp only
      split
      · exact ih _ _ _
      · exact qall_pure _ _

theorem word_use (j : Nat) (le re F : List Ent) :
    ∀ ps es out, QAll P (useB j le re F ps es out) := by
  intro ps
  induction ps with
  | nil => intro es out; exact qall_pure _ _
  | cons p ps ih =>
    intro es out
    unfold useB
    split
    · exact ih _ _
    · exact qall_bind _ _ _ (word_askB g _ _ _ _) fun _ => ih _ _

theorem word_node (j : Nat) (H : Heap) : QAll P (batchNode T j H) := by
  unfold batchNode
  split
  · exact qall_bind _ _ _ (word_tips g T _ _ _) fun _ => qall_pure _ _
  · exact qall_bind _ _ _ (word_more g _ _ _ _ _ _ _ _ _ _) fun _ =>
      qall_bind _ _ _ (word_use g _ _ _ _ _ _ _) fun _ => qall_pure _ _

theorem word_down : ∀ n H, QAll P (batchDown T n H) := by
  intro n
  induction n with
  | zero => intro H; exact qall_pure _ _
  | succ n ih =>
    intro H
    unfold batchDown
    exact qall_bind _ _ _ (word_node g T _ _) ih

theorem word_recover (x : Half) : QAll P (recover T x) :=
  qall_bind _ _ _ (word_down g T _ _) fun _ => qall_pure _ _

theorem scan_queries : QAll P (scanFull.run T) := by
  change QAll P (fullPass T)
  unfold fullPass
  refine qall_bind _ _ _ (word_first g T) ?_
  intro o
  cases o with
  | picked => exact qall_pure _ _
  | retry x => exact word_recover g T x

omit g in
theorem word_scan : QAll KeyWord (scanFull.run T) :=
  scan_queries (P := KeyWord)
    ⟨fun _ _ _ => keyWord_wireCircuit _ _ _ _ _ _,
     fun _ _ _ => keyWord_wireCircuit _ _ _ _ _ _⟩ T
end
end Alias29.U2752.Top
