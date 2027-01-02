import Top2752ScanNode
import Uniform2752KeyTreeSep

/-!
# The keygen prefix asks no scan query

Statement and proofs; built by the lead before landing.

New module. Every hash query of the keygen prefix `Top.leaves sk` (the 412 HT3 leaves with all
chain marks, `Top2752Leaves`) has `scanNode q = none`: the chain steps are `wireF` / `wireFold`
(kind 0, through `stepQuery`) and the coefficient requests are `wirePrf` (tag 1, through
`coefsM`). Stated with `Uniform2752.KeyTreeSep.QAll`, by the same walk as `qall_leaves` there.

* `qall_leaves_scanNode : QAll (fun q => scanNode q = none) (leaves sk)`;
* `leaves_footprint_scanNode`: the same for every query in the footprint of `liftM (leaves sk)`.
-/

namespace Alias29.U2752.Top
open ShrincsGolf OracleComp
open Uniform2752.KeyTreeSep (QAll qall_pure qall_query qall_bind footprint_of_qall)
open Alias29.Images.FieldTree (Node coefsM seqM)
open Alias29.Contest (footprint)
set_option autoImplicit false
set_option maxRecDepth 8000

/-- Not a scan call. -/
def NoScan (q : Query) : Prop := scanNode q = none

theorem noScan_step (lf c st : Nat) (ends : List Node) (x : Node) :
    NoScan (stepQuery lf c st ends x) := by
  unfold NoScan stepQuery
  split
  · exact scanNode_wireF _ _ _ _ _ _
  · exact scanNode_wireFold _ _ _ _ _ _ _

theorem qall_chain_noScan (lf c : Nat) (ends : List Node) :
    ∀ n st x, QAll NoScan (chain lf c ends st n x) := by
  intro n
  induction n with
  | zero => intro st x; exact qall_pure _ _
  | succ n ih =>
    intro st x
    exact qall_query _ _ _ (noScan_step lf c st ends x) fun a =>
      qall_bind _ _ _ (ih _ _) fun _ => qall_pure _ _

theorem qall_chains_noScan (lf : Nat) (co : List Nat) :
    ∀ k c ends, QAll NoScan (chains lf co k c ends) := by
  intro k
  induction k with
  | zero => intro c ends; exact qall_pure _ _
  | succ k ih =>
    intro c ends
    exact qall_bind _ _ _ (qall_chain_noScan lf c ends _ _ _) fun _ =>
      qall_bind _ _ _ (ih _ _) fun _ => qall_pure _ _

theorem qall_seqM_noScan {α : Type} (f : Nat → OracleComp HashSpec α)
    (hf : ∀ i, QAll NoScan (f i)) : ∀ n i, QAll NoScan (seqM f n i) := by
  intro n
  induction n with
  | zero => intro i; exact qall_pure _ _
  | succ n ih =>
    intro i
    exact qall_bind _ _ _ (hf i) fun _ => qall_bind _ _ _ (ih _) fun _ => qall_pure _ _

theorem qall_coefs_noScan (seed : BitVec 128) (l tree g : Nat) :
    QAll NoScan (coefsM seed l tree g) :=
  qall_bind _ _ _ (qall_seqM_noScan _ (fun _ => qall_query _ _ _ (scanNode_wirePrf _ _ _ _ _ _)
    fun _ => qall_pure _ _) _ _) fun _ => qall_pure _ _

theorem qall_walk_noScan (sk : SecretKey) : ∀ k i co, QAll NoScan (walk sk k i co) := by
  intro k
  induction k with
  | zero => intro i co; exact qall_pure _ _
  | succ k ih =>
    intro i co
    refine qall_bind _ _ _ ?_ fun _ =>
      qall_bind _ _ _ (qall_chains_noScan _ _ _ _ _) fun _ =>
        qall_bind _ _ _ (ih _ _) fun _ => qall_pure _ _
    unfold refresh
    split
    · exact qall_coefs_noScan _ _ _ _
    · exact qall_pure _ _

/-- Every query of the keygen prefix has `scanNode q = none`. -/
theorem qall_leaves_scanNode (sk : SecretKey) : QAll (fun q => scanNode q = none) (leaves sk) :=
  qall_walk_noScan sk _ _ _

theorem leaves_footprint_scanNode (sk : SecretKey) :
    ∀ q ∈ footprint (liftM (leaves sk) : OracleComp World _), scanNode q = none :=
  footprint_of_qall NoScan (leaves sk) (qall_walk_noScan sk _ _ _)

end Alias29.U2752.Top
