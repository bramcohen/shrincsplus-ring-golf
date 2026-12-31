import Uniform2752NonceFocusedInput
import Uniform2752NonceActiveVector

/-! Check the full focused answers at present ranks. See NonceCheckedObservation2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open ShrincsGolf OracleComp
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open CappedWriter (Trial size programs)
open Channel Channel.Live
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
open Uniform2752.Reader.PM
open _root_.Alias29.U2754.Images
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book
open Installed
variable {V : Type} {d : Menu V} {S : Loc → BitVec 256} {h H : Hash}
    {sk : SecretKey} {G : ReaderGateP size Empty V} {D : Finset Query}


open Uniform2754.Calls.Wire (Ring widen)
open Physical (packed)
variable {p : P} (a : Attached d S h sk G) (keep : Keeps G D H)
    (hb : Bank.book ⊆ D) (off : ¬ d.active p)

namespace Count.Ordered
open RiscvZkvm.Rv64

def observed (p : P) (z : Zeros p) (h : Hash) (b : MachineState) (upper : Prop) :=
  checked p (focused p z h) b upper (allowed (vectorAt p z h))

variable {b : MachineState} {U W : Prop} {r : Snapshot p}

include a keep hb in
theorem focusedMiddle (x : Ring) (pos : x.p = widen (packed p))
    (low : x.row = 0 ∨ x.degree.val < 7) (visit : MiddleVisit d h x) :
    focused p (physicalZeros sk H p) H (ringQuery x) =
      focused p (ordinaryZeros S h p) h (ringQuery x) := by
  have yes : lowAt p (ringQuery x) := ⟨x,pos,low,rfl⟩
  rw [focusedSame _ _ (.inr yes),focusedSame _ _ (.inr yes)]
  exact readMiddle a keep hb x visit

include a keep hb in
theorem focusedRank {o : Owner p} {t : Fin 6} {i : Rank p t}
    (seen : ExaminedRank d S h p o t i) (k : Option (Fin 7)) :
    let x := dependency (vectorAt p (ordinaryZeros S h p) h) o t i k
    focused p (physicalZeros sk H p) H (ringQuery x) =
      focused p (ordinaryZeros S h p) h (ringQuery x) := by
  intro x
  dsimp only [x,dependency,vectorAt]
  dsimp only [ExaminedRank,RankVisits] at seen
  by_cases ht : t.val < 2
  · rw [dif_pos ht] at seen
    rw [dif_pos ht]
    cases k with
    | none =>
      simp only [tipValue]
      refine focusedMiddle a keep hb _ ?_ ?_ seen.2.1
      · rfl
      · exact .inl rfl
    | some j =>
      simp only [labels,dif_pos ht]
      refine focusedMiddle a keep hb _ ?_ ?_ (seen.2.2 j.val j.isLt)
      · rfl
      · exact .inr (by change 6-j.val < 7; omega)
  · rw [dif_neg ht] at seen
    rw [dif_neg ht]
    cases k with
    | none =>
      have z : physicalZeros sk H p = ordinaryZeros S h p := by
        rw [actualZeros a keep hb p,Physical.siteZeros,a.quarter] <;> rfl
      change focused p (physicalZeros sk H p) H (ringQuery (packets p (canonical p)
          (cell o (Nat.le_of_not_lt ht) i))) =
        focused p (ordinaryZeros S h p) h (ringQuery (packets p (canonical p)
          (cell o (Nat.le_of_not_lt ht) i)))
      rw [z,focusedQuarter,focusedQuarter]
      exact readExamined a keep hb _ seen.1
    | some j =>
      simp only [labels,dif_neg ht]
      refine focusedMiddle a keep hb _ ?_ ?_ (seen.2 j.val j.isLt)
      · rfl
      · exact .inr (by change 6-j.val < 7; omega)

include a keep hb in
theorem activeObserved (fixed : DirectGate.Fixed d)
    (ok : observed p (ordinaryZeros S h p) h b U = some r) (upper : W)
    (seen : ∀ o t i, r.present o t i → ExaminedRank d S h p o t i) :
    observed p (physicalZeros sk H p) H b W = some r := by
  unfold observed at ok ⊢
  refine replayAllowed ok upper (fun o t k i mem =>
    (examinedVector a keep hb (seen o t i mem) k).symm) ?_
  intro q hit
  rcases hit with pub|⟨o,t,i,k,mem,rfl⟩
  · rw [focusedSame _ _ (.inl pub),focusedSame _ _ (.inl pub)]
    exact (DirectGate.read a keep hb fixed pub.1).symm
  · exact (focusedRank a keep hb (seen o t i mem) k).symm

include a keep hb off in
theorem inactiveObserved (fixed : DirectGate.Fixed d) (record : RecordsLeaf d p)
    (b : MachineState) (U : Prop) :
    observed p (physicalZeros sk H p) H b U = observed p (ordinaryZeros S h p) h b U := by
  unfold observed
  rw [inactiveFocused a keep hb off fixed record,inactiveVector a keep hb off record]

#print axioms focusedMiddle
#print axioms focusedRank
#print axioms activeObserved
#print axioms inactiveObserved
end Count.Ordered
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
