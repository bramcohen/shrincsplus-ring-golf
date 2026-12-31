import ReaderPhysicalEntry2752
import ReaderInstalledFirstPaid2752
import Uniform2752NonceCellRow

/-! ReaderPhysicalSuccess2752.md. Success and rejection use the same restricted visit. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Uniform2752.Reader.PM (Away awayVisit)
open Uniform2752.SignRows (Stages)
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count (entryWords)
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

variable {x y : Paid} {j v t : MachineState} {p : P}

theorem ModelRun.won (run : ModelRun x j) :
    ((Payment.stages x).r0 x.h x.p).2 = some () := by
  obtain ⟨typed,n,path,budget⟩ := run
  obtain ⟨e,k,tail,_,done,yes,room⟩ := packed x.h j typed
  have state := (Issue.owner_result (path.1.trans tail) done (by omega)).1
  change (evalWithAnswerFn x.h (owner x.v x.r x.a x.p (Payment.result x .ht0).2.2)).2 = some ()
  unfold owner
  rw [evalWithAnswerFn_bind,evalWithAnswerFn_pure]
  change (if issued (Issue.haltRun x.h (model x (Payment.result x .ht0).2.2)).1
    then some () else none) = some ()
  rw [state,if_pos yes]

theorem ReturnedOffer.visitSuccess (out : ReturnedOffer x v t) :
    evalWithAnswerFn x.h (visit x.sk x.m x.r x.a x.p) = Sum.inr () := by
  obtain ⟨_,_,_,_,_,run,_⟩ := out.pairedHit
  obtain ⟨_,_,_,_,_,_,launch,cut,_⟩ := out
  have clean := (launchVisit launch).1
  rw [compose,Stages.compose_eval,x.started.result clean]
  obtain ⟨_,_,bits,h1⟩ := cut.facts
  change ((Payment.stages x).r3 x.h x.p).2.1 = true ∧
    ((Payment.stages x).r2 x.h x.p).2.1 = true at bits
  change ((Payment.stages x).r1 x.h x.p).2.1 = true at h1
  change (Payment.stages x).outcome x.h x.p = Sum.inr ()
  rw [Stages.outcome,if_pos bits.1,if_pos bits.2,if_pos h1,run.won]

def HasOffer (x : Paid) := ∃ v t, ReturnedOffer x v t

theorem hasOffer_iff (bank : TopBank x.old) :
    HasOffer x ↔ evalWithAnswerFn x.h (visit x.sk x.m x.r x.a x.p) = Sum.inr () := by
  constructor
  · rintro ⟨v,t,out⟩
    exact out.visitSuccess
  · intro win
    rcases paidSplit x bank with ⟨_,_,_,lose⟩ | out
    · rw [win] at lose
      contradiction
    · exact out

theorem successAway (same : ∀ q, Away p q → x.h q = y.h q)
    (ne : p ≠ x.p) (key : x.sk = y.sk) (msg : x.m = y.m)
    (idx : x.i = y.i) (place : x.p = y.p)
    (bx : TopBank x.old) (by' : TopBank y.old) : HasOffer x ↔ HasOffer y := by
  obtain ⟨_,salt,digest⟩ := entryWords same key msg idx
  have eq := LostBound.eval_eq_of_qall (Away p) _ (awayVisit ne x.sk x.m x.r x.a) same
  rw [hasOffer_iff bx,hasOffer_iff by',eq,key,msg,salt,digest,place]

#print axioms ModelRun.won
#print axioms ReturnedOffer.visitSuccess
#print axioms hasOffer_iff
#print axioms successAway

open Alias29.Contest.SaltWire (seed index reveal_here reveal_other)
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.Top (root scanFull)
open Signer.TopTokens (mark)
open LogCap (tailEntry)
open Uniform2752.Digest (pick)
open Uniform2752.GiveUp.Phys.LogCapTail (seed_row)

variable {h g : Hash} {sk : SecretKey} {m : Message} {a : BitVec 256}
    {pair : Node × Node} {z : P}

theorem firstHashAway (same : ∀ q, Away p q → h q = g q) :
    ∀ q, Away p q → firstHash sk m h a q = firstHash sk m g a q := by
  let s := tailEntry sk m
  have seedEq : h (seed s) = g (seed s) := by
    apply same
    unfold Away
    rw [seed_row]
    simp
  have idx : index s h 0 = index s g 0 := by unfold index; rw [seedEq]
  intro q ok
  by_cases eq : q = index s h 0
  · subst q
    exact (reveal_here s h 0 a).trans (by rw [idx]; exact (reveal_here s g 0 a).symm)
  · have ne : q ≠ index s g 0 := fun e => eq (e.trans idx.symm)
    exact (reveal_other a eq).trans ((same q ok).trans (reveal_other a ne).symm)

structure FirstTrial (x : Paid) (sk : SecretKey) (m : Message) (h : Hash)
    (pair : Node × Node) (a : BitVec 256) (z : P) : Prop where
  key : x.sk = sk
  msg : x.m = m
  hash : x.h = firstHash sk m h a
  roots : x.roots = pair
  idx : x.i = 0
  off : x.j = 0
  prior : x.fs = []
  place : x.p = z
  digest : x.a = a
  bank : TopBank x.old

theorem pairedFirst (m : Message) (same : ∀ q, Away p q → h q = g q)
    (top : evalWithAnswerFn h (root scanFull sk) = some pair)
    (hit : pick (mark pair) a = some z) (ne : p ≠ z) :
    ∃ x y : Paid, FirstTrial x sk m h pair a z ∧ FirstTrial y sk m g pair a z ∧
      (∀ q, Away p q → x.h q = y.h q) ∧ (HasOffer x ↔ HasOffer y) := by
  have top' : evalWithAnswerFn g (root scanFull sk) = some pair := by
    refine (LostBound.eval_eq_of_qall common _ (root_common sk) ?_).trans top
    intro q ok
    apply Eq.symm
    apply same
    unfold Away
    rw [ok.2]
    simp
  obtain ⟨x,k,b,c,d,e,f,i,j,l,r⟩ := firstPaid m top hit
  obtain ⟨y,k',b',c',d',e',f',i',j',l',r'⟩ := firstPaid m top' hit
  have agree : ∀ q, Away p q → x.h q = y.h q := by
    rw [c,c']
    exact firstHashAway same
  exact ⟨x,y,⟨k,b,c,d,e,f,i,j,l,r⟩,⟨k',b',c',d',e',f',i',j',l',r'⟩,agree,
    successAway agree (by rw [j]; exact ne) (k.trans k'.symm) (b.trans b'.symm)
      (e.trans e'.symm) (j.trans j'.symm) r r'⟩

#print axioms firstHashAway
#print axioms pairedFirst
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
