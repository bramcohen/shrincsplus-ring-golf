import SignLogStartupClass2752
import Uniform2752KeyTreeSep

namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf OracleComp
open Alias29.Images.FieldTree (Node seqM coefsM)
open Alias29.U2752.Top (chain chains stepQuery walk leaves refresh)
open Uniform2752.KeyTreeSep (QAll qall_pure qall_bind qall_query)
set_option autoImplicit false
set_option maxRecDepth 8000

theorem common_step (lf c st : Nat) (ends : List Node) (x : Node) :
    common (stepQuery lf c st ends x) := by
  unfold stepQuery
  split
  · exact common_circuit 0 _ _ _ _ _ (Or.inl rfl)
  · exact common_circuit 0 _ _ _ _ _ (Or.inl rfl)

theorem qall_chain_common (lf c : Nat) (ends : List Node) :
    ∀ n st x, QAll common (chain lf c ends st n x) := by
  intro n
  induction n with
  | zero => intro st x; exact qall_pure _ _
  | succ n ih =>
    intro st x
    exact qall_query _ _ _ (common_step lf c st ends x) fun _ =>
      qall_bind _ _ _ (ih _ _) fun _ => qall_pure _ _

theorem qall_chains_common (lf : Nat) (co : List Nat) :
    ∀ k c ends, QAll common (chains lf co k c ends) := by
  intro k
  induction k with
  | zero => intro c ends; exact qall_pure _ _
  | succ k ih =>
    intro c ends
    exact qall_bind _ _ _ (qall_chain_common lf c ends _ _ _) fun _ =>
      qall_bind _ _ _ (ih _ _) fun _ => qall_pure _ _

theorem qall_seqM_common {α : Type} (f : Nat → OracleComp HashSpec α)
    (hf : ∀ i, QAll common (f i)) : ∀ n i, QAll common (seqM f n i) := by
  intro n
  induction n with
  | zero => intro i; exact qall_pure _ _
  | succ n ih =>
    intro i
    exact qall_bind _ _ _ (hf i) fun _ => qall_bind _ _ _ (ih _) fun _ => qall_pure _ _

theorem qall_coefs_common (seed : BitVec 128) (tree g : Nat) : QAll common (coefsM seed 3 tree g) :=
  qall_bind _ _ _ (qall_seqM_common _ (fun _ => qall_query _ _ _ (common_prf _ _ _ _ _)
    fun _ => qall_pure _ _) _ _) fun _ => qall_pure _ _

theorem qall_walk_common (sk : SecretKey) : ∀ k i co, QAll common (walk sk k i co) := by
  intro k
  induction k with
  | zero => intro i co; exact qall_pure _ _
  | succ k ih =>
    intro i co
    refine qall_bind _ _ _ ?_ fun _ =>
      qall_bind _ _ _ (qall_chains_common _ _ _ _ _) fun _ =>
        qall_bind _ _ _ (ih _ _) fun _ => qall_pure _ _
    unfold refresh
    split
    · exact qall_coefs_common _ _ _
    · exact qall_pure _ _

theorem qall_leaves_common (sk : SecretKey) : QAll common (leaves sk) := qall_walk_common sk _ _ _

#print axioms common_step
#print axioms qall_chain_common
#print axioms qall_chains_common
#print axioms qall_seqM_common
#print axioms qall_coefs_common
#print axioms qall_walk_common
#print axioms qall_leaves_common
end Alias29.U2752.SignerLog.Scan.TargetStages
