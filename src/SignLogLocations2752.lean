import SignLogRowInput2752
import SignLogRowRegions2752

namespace Uniform2752.GiveUp.LogRows
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire
open Alias29.Shortage (Ans)
open Alias29.U2752.SignerLog (sub)
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (History)
open Uniform2752.SignRows (Stages Within)
open Uniform2752.Digest (Place)
open Uniform2752.Reuse.Mask (FirstPass)
open DirectRows (eligible)
open Phys (ReplayFacts ReadyPhys footPhys selectPhys liftD)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000

variable {D : Finset Query} {O Out : Type} {s : MachineState} {mark : Digest.Mark}
    {S : Salt → BitVec 256 → Stages O Out}
    {visit : Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out)}
    {lost : OracleComp HashSpec Bool}

theorem within_of_calls {X : Type} {L : Set Query} {h : Hash} {p : OracleComp HashSpec X}
    (e : ∀ q ∈ Asked.calls h p, q ∈ L) : Within L h p := by
  induction p using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind q k ih =>
    change ∀ v ∈ q :: Asked.calls h (k (h q)), v ∈ L at e
    change q ∈ L ∧ Within L h (k (h q))
    exact ⟨e q (List.mem_cons_self ..),ih (h q) fun v hv => e v (List.mem_cons_of_mem _ hv)⟩

structure Locations (s : MachineState) (D : Finset Query)
    (S : Salt → BitVec 256 → Stages O Out) : Prop where
  third : ∀ (x : RetryPrefix.Env D (2^25)) sa a p,
    ∀ q ∈ Asked.calls (RetryPrefix.table s x) ((S sa a).s3 p),
      q ∈ liftD (C s D ∪ R D 3 p)
  second : ∀ (x : RetryPrefix.Env D (2^25)) sa a p o,
    ∀ q ∈ Asked.calls (RetryPrefix.table s x) ((S sa a).s2 p o),
      q ∈ liftD (C s D ∪ R D 3 p ∪ R D 2 p)
  first : ∀ (x : RetryPrefix.Env D (2^25)) sa a p o,
    ∀ q ∈ Asked.calls (RetryPrefix.table s x) ((S sa a).s1 p o),
      q ∈ liftD (C s D ∪ R D 3 p ∪ R D 2 p ∪ R D 1 p)

theorem Locations.replay (loc : Locations s D S) (f : DirectReplay.Flags visit S) :
    ReplayFacts s visit S (C s D) (R D) :=
  ⟨f.compose,f.ok3,f.ok2,f.ok1,f.carry3,f.carry2,
    fun x sa a p => within_of_calls (loc.third x sa a p),
    fun x sa a p o => within_of_calls (loc.second x sa a p o),
    fun x sa a p o => within_of_calls (loc.first x sa a p o),
    noMsgC s,noMsgR s⟩

def Locations.input (loc : Locations s D S) (flags : DirectReplay.Flags visit S)
    (fp : ∀ (n k : ℕ) (fs : History Place) (x : RetryPrefix.Env D (2^25)),
    ReadyPhys s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
      (n+1) (k+1) fs x →
    ∀ a p, selectPhys mark fs a = some p →
    ∀ i : Fin 4, eligible fs p i → ∀ w : D → Ans,
      FirstPass i.val (R D i.val p) (fun y =>
        failed s S n x a p i ((place (R D i.val p)).install
          (Refresh.paint (lockedRun s (C s D) (footPhys (C s D) (R D)) fs) x.1 w) y))) :
    RowInput s mark visit S lost (C s D) (R D) :=
  ⟨loc.replay flags,regionsApart D,common s,noSeedR s,fp⟩

end
end Uniform2752.GiveUp.LogRows
