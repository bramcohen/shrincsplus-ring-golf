import Uniform2752NonceRunPopulation
import Top2752KeygenTieFull

/-! The public key agrees on a retained fibre. See NonceRun2752.md. -/
namespace Uniform2752.Reader.PM
open ShrincsGolf OracleComp
open Alias29.Contest (extend machinePrograms)
open Alias29.U2752
open Alias29.U2752.MaskClasses (G2752 hG inG)
open Alias29.U2752.PacketClassifier (classifyQuery classify_merge classify_repeat)
open Alias29.Images.Pk (root merge repeatQ repeats)
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter (programs)
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000

variable {D : Finset Query} {B : Type} {p : P} {f g : Tab D} (r : Fibre B p f g)
include r

theorem Fibre.keyCell (q : Query) (mem : q ∈ G2752) :
    extend D ∅ f q = extend D ∅ g q := by
  apply r.off
  rintro ⟨j,rfl⟩
  exact absurd (packetRow p r.zeros j) (by rw [hG _ mem]; simp)

theorem Fibre.finalKey (x : BitVec 128 × BitVec 128) :
    evalWithAnswerFn (extend D ∅ f) (root x) =
      evalWithAnswerFn (extend D ∅ g) (root x) := by
  have first := r.keyCell (merge x) (by
    change inG (classifyQuery _)
    rw [classify_merge]
    trivial)
  have second (a : BitVec 256) := r.keyCell (repeatQ 0 a) (by
    change inG (classifyQuery _)
    rw [(classify_repeat a).1]
    trivial)
  have last (a : BitVec 256) := r.keyCell (repeatQ 1 a) (by
    change inG (classifyQuery _)
    rw [(classify_repeat a).2]
    trivial)
  simp only [root,repeats,evalWithAnswerFn_bind,evalWithAnswerFn_pure,evalWithAnswerFn_hQuery,
    first,second,last]

theorem Fibre.keygen (sk : SecretKey) :
    evalWithAnswerFn (extend D ∅ f) (programs .keygen sk) =
      evalWithAnswerFn (extend D ∅ g) (programs .keygen sk) := by
  have run : Keygen.Local SignerLog.sub (KeygenTie.budgetOf (KeygenTie.tie sk)) KeygenTie.plan sk :=
    KeygenTie.path_of_tie_at (KeygenTie.tie sk) rfl (KeygenTie.tie_hm sk)
  have out (h : Hash) := (run.run (KeygenTie.tie_fits sk) h).1
  simp only [programs,machinePrograms,evalWithAnswerFn_map,out,KeygenTie.model,r.top sk]
  exact congrArg some (r.finalKey _)

#print axioms Fibre.keyCell
#print axioms Fibre.finalKey
#print axioms Fibre.keygen
end
end Uniform2752.Reader.PM
