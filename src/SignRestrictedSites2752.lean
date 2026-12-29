import SignRestrictedSame2752
import SignStageSites2752

/-! Derive the reached-stage checks from physical HASH instructions.
See docs/reduction/SignTargetStages2752.md. -/
namespace Alias29.U2752.Signer.Scan.TargetStages.Restriction
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base (ExecCost)
open Alias29.Contest.SaltWire (Salt)
open Alias29.U2752.KeygenPath (selfRunUntil)
open Uniform2752.Digest (Place)
open Uniform2752.Reuse.Mask (Addr)
open Uniform2752.SignRows (AddressStages Stages Record)
open Uniform2752.Asked (calls calls_bind calls_pure)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

variable {h : Hash} {v : MachineState} {sa : Salt} {a : BitVec 256} {p : Place}

theorem record_calls {α : Type} (x : OracleComp HashSpec α) (g : Hash) :
    calls h (Record.run x g) = calls h x := by
  induction x using OracleComp.inductionOn generalizing g with
  | pure _ => rfl
  | query_bind q k ih =>
    exact congrArg (List.cons q) (ih (h q) (Function.update g q (h q)))

theorem leaf_calls {L : Type} (f : L → OracleComp HashSpec (MachineState × ExecCost))
    (base i : L) (l : Attached.Layer) :
    calls h (AddressStages.selectLeaf (fromLeaf f base l) i) = calls h (f base) := by
  simp only [AddressStages.selectLeaf, fromLeaf, calls_bind, calls_pure, List.append_nil,
    record_calls]

theorem owner_calls (t : ℕ) :
    calls h (owner v sa a p t) =
    calls h (selfRunUntil image (fun s => s.pc = 0x1450 ∨ s.pc = 0x136c)
      CYCLE_LIMIT (ownerStart v sa a p t)) := by
  unfold owner
  rw [calls_bind, calls_pure, List.append_nil]

def TreeSites (h : Hash) (v : MachineState) (l : Attached.Layer) (t : ℕ) (x : Place)
    (u : Addr) : Prop :=
  Sites (stop l) h (start v x t l) {q | permitted u q}

theorem leaf_range {L : Type} (x : L → Place) (base i : L) (l : Attached.Layer)
    (t : ℕ) {u : Addr} (ok : TreeSites h v l t (x base) u) :
    InRange h u (AddressStages.selectLeaf (fromLeaf (fun j => run v l t (x j)) base l) i) := by
  unfold InRange
  rw [leaf_calls]
  exact Sites.trace ok CYCLE_LIMIT

def OwnerSites (h : Hash) (v : MachineState) (sa : Salt) (a : BitVec 256) (p : Place)
    (t : ℕ) : Prop :=
  Sites (fun s => s.pc = 0x1450 ∨ s.pc = 0x136c) h (ownerStart v sa a p t)
    {q | permitted (.leaf p) q}

theorem reached_of_sites
    (top : TreeSites h v .ht2 0 (0,0,0,p.2.2.2) (.top p.2.2.2))
    (middle : ((S v sa a).r3 h p).2.1 = true →
      TreeSites h v .ht1 ((S v sa a).r3 h p).2.2 (0,0,p.2.2) (.suffix p.2.2))
    (bottom : ((S v sa a).r3 h p).2.1 = true → ((S v sa a).r2 h p).2.1 = true →
      TreeSites h v .ht0 ((S v sa a).r2 h p).2.2 (0,p.2) (.branch p.2))
    (last : ((S v sa a).r3 h p).2.1 = true → ((S v sa a).r2 h p).2.1 = true →
      ((S v sa a).r1 h p).2.1 = true → OwnerSites h v sa a p ((S v sa a).r1 h p).2.2) :
    Reached h (S v sa a) p where
  top := leaf_range (fun c => (0,0,c,p.2.2.2)) 0 p.2.2.1 .ht2 0 top
  middle e := leaf_range (fun b => (0,b,p.2.2)) 0 p.2.1 .ht1 _ (middle e)
  bottom e f := leaf_range (fun i => (i,p.2)) 0 p.1 .ht0 _ (bottom e f)
  owner e f g := by
    change InRange h (.leaf p) (owner v sa a p ((S v sa a).r1 h p).2.2)
    unfold InRange
    rw [owner_calls]
    exact Sites.trace (last e f g) CYCLE_LIMIT

end
end Alias29.U2752.Signer.Scan.TargetStages.Restriction
