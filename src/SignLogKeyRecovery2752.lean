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

#print axioms word_scan
#print axioms word_askB
#print axioms word_tips
#print axioms word_more
#print axioms word_use
#print axioms word_node
#print axioms word_down
#print axioms word_recover
#print axioms scan_queries
end Alias29.U2752.Top
