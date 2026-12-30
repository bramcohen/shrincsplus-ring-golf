import SignLogLinkedFold2752

/-! Lower handoff and terminal comparison of SignLogLinkedCuts2752. -/
namespace Alias29.U2752.Verifier.Reference.Selected
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Images.Startup (Node)
open Alias29.U2752.Signer.Scan.PathWire.Selected (Opp)
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
open PathBudget (repeats start handoff leafIndex treeKind shallow)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {h : Hash} {k : Fin 4} {sig : Wire.Sig2752 k} {o : Opp}
  {n : ℕ} {j : Fin 36} {d b : Word} {x z : Node}

variable {lf tree : Word} {y : Node}

def Edges (h : Hash) (k : Fin 4) (o : Opp) (l : Fin 4)
    (lf tree : Word) (x y z : Node) : Prop :=
  Fold h k o (treeKind l) tree (repeats k l.succ) (start k l.succ)
    (leafIndex l lf >>> (1 : ℕ)) (BitVec.ofNat 64 (shallow k l + 1))
    (TreeHead.result h k l lf tree x y) z

theorem Edges.climb {l : Fin 4} (f : Edges h k o l lf tree x y z)
    (eq : sig.path = o.fields k) :
    (PathFull.climb h sig l lf tree x y).value = some z :=
  Fold.eval f eq

theorem Edges.lower {i : Fin 3} (f : Edges h k o i.castSucc lf tree x y z)
    (eq : sig.path = o.fields k) (last : Label k o (handoff k i.succ) z) :
    (PathFull.lower h sig i lf tree x y).value =
      some (pairAt o (handoff k i.succ) (PathFull.direction k i.castSucc lf) z) := by
  obtain ⟨recov,good⟩ := last.read eq
  have split := (PathLast.moduli k i).2
  have low : PathLast.low sig i z < 2^120 := good.resolve_left split
  have sib : PathLast.sibling sig i z = o.val (handoff k i.succ) := by
    unfold recover at recov
    rw [if_neg split] at recov
    unfold PathLast.sibling PathLast.low Sibling.body
    exact recov
  unfold PathFull.lower
  refine (PathFull.Report.finish_iff _ _ _).mpr ⟨z,f.climb eq,?_⟩
  rw [PathFull.handoff,if_pos low,PathLast.children,sib]
  rfl

open Alias29.Images.Startup Alias29.Images.Pk
open Uniform2752.Digest (Token)

theorem root_residue (h : Hash) (dir : Word) (x y : Node) :
    (evalWithAnswerFn h (root (Last.ordered dir x y))).toNat % 5 = pkSumOf x y := by
  simp only [root, Alias29.Images.Pk.repeats, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
    pkRootOf_nat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pkSumOf_lt _ _)]
  unfold Last.ordered
  split
  · rfl
  · exact congrArg (· % 5) (Nat.add_comm _ _)

theorem Edges.top {m : Token} {pk : PublicKey} (f : Edges h k o 3 lf tree x y z)
    (eq : sig.path = o.fields k) (v : Node) (bound : v.toNat < 131 * 2^120)
    (field : sig.top.val = v.toNat / 2^19 / (5 * 75723))
    (mark : m.val = v.toNat / 2^19 / 5 % 75723)
    (label : z.toNat % 2^19 = v.toNat % 2^19)
    (key : evalWithAnswerFn h (root (Last.ordered (PathFull.direction k 3 lf) z v)) = pk) :
    (PathFull.top h sig lf tree x y m pk).value = some pk := by
  have recov := Last.recover sig.top m z v pk field mark label (by rw [← key,root_residue])
  refine (PathFull.accepts_iff _ _ _ _ _ _ _ _).mpr ⟨z,f.climb eq,recov.trans_lt bound,?_⟩
  rw [PathLast.calculated,Last.pair,recov,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  exact key

#print axioms Edges.climb
#print axioms Edges.lower
#print axioms root_residue
#print axioms Edges.top
end Alias29.U2752.Verifier.Reference.Selected
