import SignLogRowRate2752
import SignLogImage2752

namespace Uniform2752.GiveUp.LogRows
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire
open Alias29.Shortage (Ans)
open Alias29.U2752.SignerLog (sub)
open Short2755.Primary.RootGame.Alias29.External.Experiment (Placement)
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (History)
open Uniform2752.SignRows (idx Stages)
open Uniform2752.Digest (Place)
open Uniform2752.Reuse.Mask (FirstPass)
open DirectRows (eligible Fields)
open Phys (ReplayFacts ReadyPhys footPhys selectPhys RegionsApart tail_unlocked)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000

variable {D : Finset Query} {O Out : Type} {s : MachineState} {mark : Digest.Mark}
    {S : Salt → BitVec 256 → Stages O Out}
    {visit : Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out)}
    {lost : OracleComp HashSpec Bool} {C : Set D} {R : ℕ → Place → Set D}

def place (J : Set D) : Placement D J :=
  ⟨fun _ => Function.Embedding.subtype _,fun _ _ _ => rfl⟩

def failed (s : MachineState) (S : Salt → BitVec 256 → Stages O Out) (n : ℕ)
    (x : RetryPrefix.Env D (2^25)) (a : BitVec 256) (p : Place) (i : Fin 4)
    (y : D → Ans) : Prop :=
  let sa := Loop.nonce (Loop.baseOf s (extend D ∅ y)) (2^25) n
  let env : RetryPrefix.Env D (2^25) := (y,Function.update x.2 (Refresh.pos (2^25) n) a)
  ∃ st, idx st = i.val ∧ (S sa a).outcome (Refresh.prefixHash s n env) p = Sum.inl st

structure RowInput (s : MachineState) (mark : Digest.Mark)
    (visit : Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out))
    (S : Salt → BitVec 256 → Stages O Out) (lost : OracleComp HashSpec Bool)
    (C : Set D) (R : ℕ → Place → Set D) where
  replay : ReplayFacts s visit S C R
  apart : RegionsApart R
  common : ∀ k p, Disjoint (R k p) C
  seedOff : ∀ k p d, d ∈ R k p → d.val ≠ seed s
  first : ∀ (n k : ℕ) (fs : History Place) (x : RetryPrefix.Env D (2^25)),
    ReadyPhys s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
      (n+1) (k+1) fs x →
    ∀ a p, selectPhys mark fs a = some p →
    ∀ i : Fin 4, eligible fs p i → ∀ w : D → Ans,
      FirstPass i.val (R i.val p) (fun y =>
        failed s S n x a p i ((place (R i.val p)).install
          (Refresh.paint (lockedRun s C (footPhys C R) fs) x.1 w) y))

theorem RowInput.bound (e : RowInput s mark visit S lost C R) : Rate s mark visit lost C R := by
  apply rate e.replay
  intro n k fs x ready a p sel
  refine ⟨⟨failed s S n x a p,?_,fun w st ev _ => ⟨st,rfl,ev⟩⟩⟩
  intro i active
  have dis := tail_unlocked s e.apart e.common e.seedOff sel (k := i.val) active
  exact ⟨R i.val p,inferInstance,inferInstance,place (R i.val p),
    fun _ j => Set.disjoint_left.mp dis j.property,
    fun w => (e.first n k fs x ready a p sel i active w).toLocal⟩

theorem signerRate {sk : SecretKey} {m : Message}
    (e : RowInput (initialState sub .sign (sk,m)) mark visit S lost C R) :
    Rate (initialState sub .sign (sk,m)) mark visit lost C R :=
  e.bound

end
end Uniform2752.GiveUp.LogRows
