import SignRowsTail2752

/-! The address and leaf projections of the three lower tree searches.
See docs/reduction/SignAddressStages2752.md. -/
namespace Uniform2752.SignRows
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Digest (Place)
open Uniform2752.Loop (History)
open Uniform2752.GiveUp Uniform2752.GiveUp.Phys
open ShrincsGolfCandidate.Match
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- The tree flag precedes leaf selection. The debit and carry can depend on the leaf. -/
abbrev TreeResult (L O : Type) := Bool × (L → ℕ × O)

structure AddressStages (O Out : Type) where
  ht2 : Fin 412 → OracleComp HashSpec (TreeResult (Fin 512) O)
  ht1 : Fin 512 × Fin 412 → O → OracleComp HashSpec (TreeResult (Fin 992) O)
  ht0 : Fin 992 × Fin 512 × Fin 412 → O → OracleComp HashSpec (TreeResult (Fin 512) O)
  owner : Salt → BitVec 256 → Place → O → OracleComp HashSpec (ℕ × Option Out)

namespace AddressStages
variable {O Out L : Type}

def selectLeaf (tree : OracleComp HashSpec (TreeResult L O)) (i : L) :
    OracleComp HashSpec (ℕ × Bool × O) :=
  tree >>= fun r => pure ((r.2 i).1, r.1, (r.2 i).2)

theorem select_eval (h : Hash) (tree : OracleComp HashSpec (TreeResult L O)) (i : L) :
    evalWithAnswerFn h (selectLeaf tree i) =
      let r := evalWithAnswerFn h tree
      ((r.2 i).1, r.1, (r.2 i).2) := by
  simp only [selectLeaf, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

theorem select_within {A : Set Query} {h : Hash}
    {tree : OracleComp HashSpec (TreeResult L O)} (i : L) (w : Within A h tree) :
    Within A h (selectLeaf tree i) :=
  within_bind tree _ w (within_pure _ _ _)

variable (P : AddressStages O Out)

def S (sa : Salt) (a : BitVec 256) : Stages O Out where
  s3 p := selectLeaf (P.ht2 p.2.2.2) p.2.2.1
  s2 p o := selectLeaf (P.ht1 p.2.2 o) p.2.1
  s1 p o := selectLeaf (P.ht0 p.2 o) p.1
  s0 := P.owner sa a

def visit (sa : Salt) (a : BitVec 256) (p : Place) : OracleComp HashSpec (Stage ⊕ Out) :=
  (P.S sa a).compose p

variable {D : Finset Query} (s : MachineState) (C : Set D) (R : ℕ → Place → Set D)

structure Regions : Prop where
  top : ∀ (x : RetryPrefix.Env D (2^25)) p,
    Within (liftD (C ∪ R 3 p)) (RetryPrefix.table s x) (P.ht2 p.2.2.2)
  middle : ∀ (x : RetryPrefix.Env D (2^25)) p o,
    Within (liftD (C ∪ R 3 p ∪ R 2 p)) (RetryPrefix.table s x) (P.ht1 p.2.2 o)
  bottom : ∀ (x : RetryPrefix.Env D (2^25)) p o,
    Within (liftD (C ∪ R 3 p ∪ R 2 p ∪ R 1 p)) (RetryPrefix.table s x) (P.ht0 p.2 o)
  noMsgC : ∀ d ∈ C, d.val ∉ Set.range (message s)
  noMsgR : ∀ k p, ∀ d ∈ R k p, d.val ∉ Set.range (message s)

theorem replay (w : P.Regions s C R) : ReplayFacts s P.visit P.S C R where
  compose _ _ _ := rfl
  ok3 _ _ _ _ p q e t := by
    change p.2.2.2 = q.2.2.2 at e
    simp only [S, select_eval, e]
  ok2 _ _ _ _ p q e t o := by
    change p.2.2 = q.2.2 at e
    simp only [S, select_eval, e]
  ok1 _ _ _ _ p q e t o := by
    change p.2 = q.2 at e
    simp only [S, select_eval, e]
  carry3 _ _ _ _ p q e t := by
    change p.2.2 = q.2.2 at e
    simp only [S, select_eval, e]
  carry2 _ _ _ _ p q e t o := by
    change p.2 = q.2 at e
    simp only [S, select_eval, e]
  loc3 x _ _ p := select_within _ (w.top x p)
  loc2 x _ _ p o := select_within _ (w.middle x p o)
  loc1 x _ _ p o := select_within _ (w.bottom x p o)
  noMsgC := w.noMsgC
  noMsgR := w.noMsgR

theorem rowsCover (mark : Digest.Mark) (lost : OracleComp HashSpec Bool)
    (w : P.Regions s C R)
    (rows : ∀ (n k : ℕ) (fs : History Place) (x : RetryPrefix.Env D (2^25)),
      ReadyPhys s mark P.visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
        (n+1) (k+1) fs x →
      ∀ a p, selectPhys mark fs a = some p →
        StageRows (s := s) (S := P.S) (C := C) (R := R) n fs x a p) :
    RowsCover2752 s mark P.visit lost C R :=
  rowsCover_of_tail (P.replay s C R w) (tail_of_stageRows rows)

end AddressStages
end
end Uniform2752.SignRows
