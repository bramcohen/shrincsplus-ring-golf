import Alias29SrVerified
import Uniform2754LightScreenLinks

/-! UNTESTED. The root of the physical signer begins with a hash query, so it makes at least one call on every answer path.

`root sk = (topOps sk fullNode).compute searchTop`, and `compute` is `loop 412 0 [] [] >>= searchTop`. The first round of the loop prepares the coefficients of group zero,
`coefsM (seed128 sk) 3 0 0`, which is `seqM` of pseudo-random function queries with `grpCalls 3 0 = grpLeaves 3 0 + 1` calls, so its first step is one query. Every later step is
a bind after it, and `hashCalls` of a bind is at least that of its head. No `Links` is used: the bound is a statement about the program `root sk` for every answer function and every key.
Together with `usedAt_eq_physical` this leaves, for the first charged request of the signer, only the `attempts` and `guard` premises of the linking. -/
namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Scheme
open Dp FieldTree FieldTree.Sr Startup
noncomputable section

/-- UNTESTED. A bind charges at least its head. -/
theorem hashCalls_le_bind {alpha beta : Type} (h : Hash) (p : OracleComp HashSpec alpha)
    (k : alpha → OracleComp HashSpec beta) : hashCalls h p ≤ hashCalls h (p >>= k) := by
  rw [hashCalls_bind]
  exact Nat.le_add_right _ _

/-- UNTESTED. A sequence of at least one query makes a call. -/
theorem seqM_pos {alpha : Type} (h : Hash) (f : Nat → OracleComp HashSpec alpha) (n i : Nat)
    (hf : ∀ j, 1 ≤ hashCalls h (f j)) : 1 ≤ hashCalls h (seqM f (n+1) i) := by
  simp only [seqM]
  exact (hf i).trans (hashCalls_le_bind h _ _)

/-- UNTESTED. The coefficient routine makes a call. -/
theorem coefsM_pos (h : Hash) (seed : BitVec 128) (l tree g : Nat) :
    1 ≤ hashCalls h (coefsM seed l tree g) := by
  unfold coefsM
  refine le_trans ?_ (hashCalls_le_bind h _ _)
  have e : grpCalls l g = grpLeaves l g + 1 := rfl
  rw [e]
  exact seqM_pos h _ _ _ fun j => by simp only [hashCalls_hQuery,le_refl]

/-- UNTESTED. The root of the physical plan makes a call on every answer path, for every key. -/
theorem root_pos (h : Hash) (sk : SecretKey) : 1 ≤ hashCalls h (root sk) := by
  unfold root Routines.compute
  refine le_trans ?_ (hashCalls_le_bind h _ _)
  have e : (topOps sk fullNode).loop 412 0 [] [] =
      (topOps sk fullNode).prepare 0 [] >>= fun a => (topOps sk fullNode).node 0 a >>= fun v =>
        (topOps sk fullNode).loop 411 1 a ([]++[v]) := rfl
  rw [e]
  refine le_trans ?_ (hashCalls_le_bind h _ _)
  exact coefsM_pos h _ _ _ _

/-- UNTESTED. The root field of the physical plan is `root`, by its definition only. -/
theorem plan_root (sk : SecretKey) (step : Picked → BitVec 256 → Loop.Body) :
    (plan sk step).root = root sk := by
  simp only [plan]

/-- UNTESTED. The first charged request of the physical signer, from the linking premises alone. -/
theorem usedAt_pos_physical (sk : SecretKey) (step : Picked → BitVec 256 → Loop.Body)
    (P : Picked → BitVec 256 → Loop.Guard) (h : Hash)
    (attempts : ∀ msg v a, Loop.Implements (step v a)
      (stream (initialState candidate .sign (sk,msg)) a) (P v a))
    (guard : ∀ msg v u, Pass (initialState candidate .sign (sk,msg)) u
        ((plan sk step).left v) ((plan sk step).right v) → Picked.At v u → ∀ t,
      Loaded (st10 u) t ((plan sk step).left v) ((plan sk step).right v) →
        ∀ a, P v a (done t a)) :
    ∀ msg, 1 ≤ Short2755.Primary.RootGame.Alias29.External.Projection.usedAt h sk msg :=
  by
  intro msg
  have H := Startup.usedAt_ge_root h sk msg
    (links (sharedPhysical sk step) P (attempts msg) (guard msg))
  rw [plan_root] at H
  exact (root_pos h sk).trans H

#print axioms root_pos
#print axioms usedAt_pos_physical
end
end Alias29.Images.Tree
