import SignRowsReplay2752
import Uniform2752DigestRates

namespace Uniform2752.GiveUp.DirectSelected
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.SignRows (Stages)
open Uniform2752.Digest (Place)
open Uniform2754.Calls.Digest (Stage)
open Phys (ReplayFacts)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

variable {O Out : Type} (S : Salt → BitVec 256 → Stages O Out)
    {a : BitVec 256} {p : Place} {mark : Digest.Mark} {fs : Loop.History Place}

def Valid (a : BitVec 256) (p : Place) := ∃ μ, Digest.pick μ a = some p

theorem valid (hit : Digest.select mark fs a = some p) : Valid a p :=
  ⟨mark,((Digest.select_iff _ _ _ _).mp hit).1⟩

def choose (sa : Salt) (a : BitVec 256) : Stages O Out where
  s3 := (S sa a).s3
  s2 := (S sa a).s2
  s1 := (S sa a).s1
  s0 p o := if Valid a p then (S sa a).s0 p o else pure (0,none)

theorem selected (v : Valid a p) (sa : Salt) :
    (choose S sa a).compose p = (S sa a).compose p := by
  simp only [choose,Stages.compose,if_pos v]

theorem outcome (v : Valid a p) (sa : Salt) (h : Hash) :
    (choose S sa a).outcome h p = (S sa a).outcome h p := by
  rw [← Stages.compose_eval,← Stages.compose_eval,selected S v]

theorem calls (sa : Salt) (a : BitVec 256) (p : Place) (o : O) (h : Hash)
    (P : Query → Prop)
    (good : Valid a p → ∀ q ∈ Asked.calls h ((S sa a).s0 p o), P q) :
    ∀ q ∈ Asked.calls h ((choose S sa a).s0 p o), P q := by
  by_cases ok : Valid a p
  · simpa only [choose,if_pos ok] using good ok
  · simp [choose,ok]

theorem replay {s : MachineState} {D : Finset Query} {C : Set D} {R : ℕ → Place → Set D}
    {visit : Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out)}
    (r : ReplayFacts s visit S C R) :
    ReplayFacts s (fun sa b => (choose S sa b).compose) (choose S) C R :=
  ⟨fun _ _ _ => rfl,r.ok3,r.ok2,r.ok1,r.carry3,r.carry2,
    r.loc3,r.loc2,r.loc1,r.noMsgC,r.noMsgR⟩

end
end Uniform2752.GiveUp.DirectSelected
