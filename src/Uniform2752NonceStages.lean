import Uniform2752NonceIsolated

/-! Replay the installed upper records and every other owner. See NonceRun2752.md. -/
namespace Uniform2752.Reader.PM.Fibre
open ShrincsGolf OracleComp Alias29.Contest
open Alias29.Contest.SaltWire (Salt)
open Short2755.Primary.RootGame.FitsCert (P)
open Alias29.U2752.SignerLog.Scan.TargetStages (S visit stage3 stage2 stage1 stage0)
open Uniform2752.SignRows (Stages)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {D : Finset Query} {B : Type} {p : P} {f g : Tab D} (r : Fibre B p f g)
    (sk : SecretKey) (m : Message) (sa : Salt) (a : BitVec 256) (q : P)
include r

theorem third :
    (S sk m sa a).r3 (extend D ∅ f) q = (S sk m sa a).r3 (extend D ∅ g) q :=
  r.isolated (awayStage (by intro e; cases e) (stage3 sk m sa a q))

theorem second :
    (S sk m sa a).r2 (extend D ∅ f) q = (S sk m sa a).r2 (extend D ∅ g) q := by
  rw [Stages.r2,Stages.r2,r.third sk m sa a q]
  exact r.isolated (awayStage (by intro e; cases e) (stage2 sk m sa a q _))

theorem first :
    (S sk m sa a).r1 (extend D ∅ f) q = (S sk m sa a).r1 (extend D ∅ g) q := by
  rw [Stages.r1,Stages.r1,r.second sk m sa a q]
  exact r.isolated (awayStage (by intro e; cases e) (stage1 sk m sa a q _))

theorem owner (ne : p ≠ q) :
    (S sk m sa a).r0 (extend D ∅ f) q = (S sk m sa a).r0 (extend D ∅ g) q := by
  rw [Stages.r0,Stages.r0,r.first sk m sa a q]
  exact r.isolated (awayStage (fun e => ne (Uniform2752.Reuse.Mask.Addr.leaf.inj e))
    (stage0 sk m sa a q _))

theorem otherVisit (ne : p ≠ q) :
    evalWithAnswerFn (extend D ∅ f) (visit sk m sa a q) =
      evalWithAnswerFn (extend D ∅ g) (visit sk m sa a q) :=
  r.isolated (awayVisit ne sk m sa a)

#print axioms third
#print axioms second
#print axioms first
#print axioms owner
#print axioms otherVisit
end Uniform2752.Reader.PM.Fibre
