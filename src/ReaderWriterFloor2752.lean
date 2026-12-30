import ReaderWriterTrace2752
import Uniform2752ReaderProgram
import Uniform2752ReaderRetained
import HonestSuccessIff
import SignCallFloor2752

/-! Transfer the actual honest test and use F at every invocation.
See R9aWriter2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest _root_.Alias29.U2752
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open Uniform2752.Reader.Program (queryList queryList_cons)
open Uniform2752.Machine.Retained (failed)
open ReaderService (pad)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1700000
noncomputable section

theorem covered {β : Type} (h g : Hash) (u : OracleComp HashSpec β)
    (agree : ∀ q ∈ queryList h u, h q = g q) :
    evalWithAnswerFn h u = evalWithAnswerFn g u ∧ queryList h u = queryList g u := by
  induction u using OracleComp.inductionOn with
  | pure a => exact ⟨rfl,rfl⟩
  | query_bind q f ih =>
    rw [queryList_cons] at agree
    have head := agree q List.mem_cons_self
    obtain ⟨value,tail⟩ := ih (h q) (fun z hz => agree z (List.mem_cons_of_mem _ hz))
    change evalWithAnswerFn h (f (h q)) = evalWithAnswerFn g (f (g q)) ∧
      q :: queryList h (f (h q)) = q :: queryList g (f (g q))
    rw [← head]
    exact ⟨value,congrArg (List.cons q) tail⟩

theorem honest_outputs (s : Submission) (D : Finset Query) (sk : SecretKey) (h : Hash)
    (cover : ∀ m q, q ∈ queryList h (s.honest sk m) → q ∈ D)
    (ok : ¬ failed s D sk (fun q => h q.val)) (m : Message) :
    ∃ pk z, evalWithAnswerFn h (machinePrograms s .keygen sk) = some pk ∧
      evalWithAnswerFn h (machinePrograms s .sign (sk,m)) = some z ∧
      (evalWithAnswerFn h (machinePrograms s .verify (m,pk,z))).isSome = true := by
  unfold failed at ok
  have agree := covered h (extend D ∅ (fun q => h q.val)) (s.honest sk m)
    (fun q hq => by simp [extend,cover m q hq])
  have good := (not_not.mp ok) m
  rw [← agree.1] at good
  simpa only [machinePrograms,evalWithAnswerFn_map] using
    (s.honest_success_iff h sk m).mp good

theorem counted {sz : Sizes} (pg : Programs sz) (sk : SecretKey) (h : Hash)
    (c : Coins) (adv : Adversary sz) (pk : PublicKey) (Q : ℕ)
    (kg : evalWithAnswerFn h (pg .keygen sk) = some pk)
    (floor : 380724 ≤ calls h (pg .keygen sk))
    (low : ∀ m, 3217187 ≤ calls h (pg .sign (sk,m)))
    (win : let r := execute h c (count (after pg sk adv) 0) 0
           r.1 = true ∧ r.2 ≤ Q) :
    let u := compile pg (underCap adv (Q-2)) c pk
    let v := Raw.eval h pg sk u
    let w := Raw.eval h pg sk (pad starQuery 3115008 u)
    w.1 = true ∧ w.2.2 = expand h 3115008 v.2.2 ∧
      w.2.2.length + 102178 * issues v.2.2 ≤ Q-6 := by
  have one (m : Message) := le_trans (by decide : 1 ≤ 3217187) (low m)
  have same := under_exact pg h c sk adv pk Q kg (by omega) one win
  rw [← same,compile_eq pg h c sk (underCap adv (Q-2)) pk kg] at win
  let u := compile pg (underCap adv (Q-2)) c pk
  have room := count_pad pg sk h u 3115008 102178 low
  have cost : calls h (pg .keygen sk) + (Raw.eval h pg sk u).2.1 ≤ Q := win.2
  have path := trace pg sk h u 3115008
  refine ⟨path.1.trans win.1,path.2,?_⟩
  exact room.trans (by omega)

theorem capped_floor (boot : SignFloor.BootGoal) (D : Finset Query)
    (sk : SecretKey) (h : Hash)
    (cover : ∀ m q, q ∈ queryList h (SignerLog.sub.honest sk m) → q ∈ D)
    (ok : ¬ failed SignerLog.sub D sk (fun q => h q.val)) (m : Message) :
    3217187 ≤ calls h (machinePrograms SignerLog.sub .sign (sk,m)) := by
  obtain ⟨_,z,_,out,_⟩ := honest_outputs SignerLog.sub D sk h cover ok m
  apply successful_sign_calls_of_boot boot
  exact congrArg Option.isSome out

#print axioms covered
#print axioms honest_outputs
#print axioms counted
#print axioms capped_floor
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter
