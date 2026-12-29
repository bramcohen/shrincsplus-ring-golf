import SignLogKeyFirst2752
import Top2752Recovery

/-! The recovery scan also reads only layer-three key words. -/
namespace Alias29.U2752.Top
open ShrincsGolf OracleComp
open Alias29.Images.FieldTree (Node)
open Uniform2752.KeyTreeSep (QAll KeyWord keyWord_wireCircuit qall_bind qall_query qall_pure)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

variable (T : List (Node × Node × Node))

theorem word_askB (j : Nat) (le re : List Ent) (p : Nat × Nat) : QAll KeyWord (askB j le re p) :=
  qall_query _ _ _ (keyWord_wireCircuit _ _ _ _ _ _) fun _ => qall_pure _ _

theorem word_tips (j : Nat) : ∀ m es, QAll KeyWord (tipsB T j m es) := by
  intro m
  induction m with
  | zero => intro es; exact qall_pure _ _
  | succ m ih =>
    intro es
    unfold tipsB
    exact qall_bind _ _ _ (word_tip T j _) fun _ => ih _

theorem word_more (j n : Nat) (le re X Y : List Ent) :
    ∀ f es s q, QAll KeyWord (moreB j n le re X Y f es s q) := by
  intro f
  induction f with
  | zero => intro es s q; exact qall_pure _ _
  | succ f ih =>
    intro es s q
    unfold moreB
    split
    · exact qall_pure _ _
    cases q with
    | cons => exact qall_bind _ _ _ (word_askB _ _ _ _) fun _ => ih _ _ _
    | nil =>
      dsimp only
      split
      · exact ih _ _ _
      · exact qall_pure _ _

theorem word_use (j : Nat) (le re F : List Ent) :
    ∀ ps es out, QAll KeyWord (useB j le re F ps es out) := by
  intro ps
  induction ps with
  | nil => intro es out; exact qall_pure _ _
  | cons p ps ih =>
    intro es out
    unfold useB
    split
    · exact ih _ _
    · exact qall_bind _ _ _ (word_askB _ _ _ _) fun _ => ih _ _

theorem word_node (j : Nat) (H : Heap) : QAll KeyWord (batchNode T j H) := by
  unfold batchNode
  split
  · exact qall_bind _ _ _ (word_tips T _ _ _) fun _ => qall_pure _ _
  · exact qall_bind _ _ _ (word_more _ _ _ _ _ _ _ _ _ _) fun _ =>
      qall_bind _ _ _ (word_use _ _ _ _ _ _ _) fun _ => qall_pure _ _

theorem word_down : ∀ n H, QAll KeyWord (batchDown T n H) := by
  intro n
  induction n with
  | zero => intro H; exact qall_pure _ _
  | succ n ih =>
    intro H
    unfold batchDown
    exact qall_bind _ _ _ (word_node T _ _) ih

theorem word_recover (x : Half) : QAll KeyWord (recover T x) :=
  qall_bind _ _ _ (word_down T _ _) fun _ => qall_pure _ _

theorem word_scan : QAll KeyWord (scanFull.run T) := by
  change QAll KeyWord (fullPass T)
  unfold fullPass
  refine qall_bind _ _ _ (word_first T) ?_
  intro o
  cases o with
  | picked => exact qall_pure _ _
  | retry x => exact word_recover T x

#print axioms word_askB
#print axioms word_tips
#print axioms word_more
#print axioms word_use
#print axioms word_node
#print axioms word_down
#print axioms word_recover
#print axioms word_scan
end Alias29.U2752.Top
