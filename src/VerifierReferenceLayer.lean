import VerifierReferenceExit
import VerifierPathFull2752

/-! Compose an arbitrary passing layer with its tree. A rejected
draw, reconstructed sibling or coverage test bypasses the tree. -/
namespace Alias29.U2752.Verifier.Reference
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.Digest (Accepted)
open Keygen.RootPackets (Pair)
open Descriptors (profileIndex)
open LayerBudget (Before After blocks charges)
open FirstPlain (bits)
open PathBudget (treeBlocks)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000

def dispatch (h : Hash) (a : Accepted) (w : Wire.Sig2752 (profileIndex a))
    (l : Fin 4) (p : Pair) (next : Children → Option PublicKey) : Option PublicKey :=
  match screen w l (bits h a l p) with
  | none => none
  | some v => next (children h a w l v)

def Children.inputs (c : Children) (s : MachineState) :=
  TreeHead.Inputs s c.lf c.tree c.leaf c.sibling

variable {h : Hash} {s z : MachineState} {a : Accepted} {w : Wire.Sig2752 (profileIndex a)}
  {l : Fin 4} {i : Fin 3} {p : Pair} {pk : PublicKey} {n : Nat}
  {kg sg : Image} {input : ShrincsGolf.Input size .verify}

theorem dispatch_run
    (d : Before (initialState (submission kg sg image) .verify input) input.2.1 a w l s)
    (r : Order.PairAt s p) (next : Children → Option PublicKey)
    (tail : ∀ t c, After (initialState (submission kg sg image) .verify input)
      input.2.1 a w l t → Children.inputs c t → Finishes h t input.2.1 (next c) n) :
    Finishes h s input.2.1 (dispatch h a w l p next) (blocks l + n) := by
  have e := enter d r
  unfold dispatch
  cases eq : screen w l (bits h a l p) with
  | none =>
    obtain ⟨_,_,_,bad⟩ := screen_none eq
    obtain ⟨_,stop⟩ := FirstPlain.reject e d.records bad
    exact failure stop.status stop.execute
  | some v =>
    obtain ⟨_,_,t,_,pe,ld,atTree,run⟩ := d.compose_blocks rfl e (screen_some.mp eq)
    exact (tail t _ atTree (inputs e d.records.fixed pe ld)).prepend run

def path (h : Hash) (w : Wire.Sig2752 (profileIndex a)) (i : Fin 3)
    (c : Children) (next : Pair → Option PublicKey) : Option PublicKey :=
  (PathFull.lower h w i c.lf c.tree c.leaf c.sibling).value.bind next

private theorem path_cases {out : PathFull.Report Pair} {next : Pair → Option PublicKey}
    (d : After z pk a w i.castSucc s)
    (run : (∀ p, out.value = some p → ∃ t, PathFull.Next s t w i p ∧
      Unary.Run h s t out.steps out.ordinary out.blocks) ∧
      (out.value = none → PathFull.Rejected h s out))
    (limit : PathFull.Limits (profileIndex a) i.castSucc out)
    (tail : ∀ t p, Before z pk a w i.succ t → Order.PairAt t p → Finishes h t pk (next p) n) :
    Finishes h s pk (out.value.bind next) (treeBlocks (profileIndex a) i.castSucc + n) := by
  cases ok : out.value with
  | none =>
    obtain ⟨t,_,status,halt⟩ := (run.2 ok).execute
    exact failure status halt
  | some p =>
    obtain ⟨t,r,exec⟩ := run.1 p ok
    have eq := limit.full (by rw [ok]; simp)
    rw [eq] at exec
    exact (tail t p ⟨d.toSaved.keep r.mem,r.draw⟩ r.toPairAt).prepend exec

def lower (h : Hash) (a : Accepted) (w : Wire.Sig2752 (profileIndex a))
    (i : Fin 3) (next : Pair → Option PublicKey) (p : Pair) :=
  dispatch h a w i.castSucc p fun c => path h w i c next

theorem lower_run
    (d : Before (initialState (submission kg sg image) .verify input)
      input.2.1 a w i.castSucc s) (r : Order.PairAt s p) (next : Pair → Option PublicKey)
    (tail : ∀ t p, Before (initialState (submission kg sg image) .verify input)
      input.2.1 a w i.succ t → Order.PairAt t p → Finishes h t input.2.1 (next p) n) :
    Finishes h s input.2.1 (lower h a w i next p) (charges (profileIndex a) i.castSucc + n) := by
  rw [charges,Nat.add_assoc]
  refine dispatch_run d r _ ?_
  intro t c atTree pos
  exact path_cases atTree (PathFull.lower_run atTree.tree pos h)
    (PathFull.lower_limits h w i c.lf c.tree c.leaf c.sibling) tail

#print axioms dispatch_run
#print axioms lower_run
end Alias29.U2752.Verifier.Reference
