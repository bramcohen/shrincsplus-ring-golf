import R9aDuo2752
import R9aIndexed2752

/-! See R9aTraversal2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open Alias29.Shortage (Ans)
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place Mark pick)
open Alias29.U2752.Signer.Scan
open Attached.Route (height)
open Tickets (BothSeeks Openable)
open Alias29.Images.FieldTree (Node)

open Issue (haltRun)
open Issue.Opening (log_not_issued)
open Uniform2752.Asked (restrict_eval)
open InstalledRows (mask)
variable {sk : SecretKey} {m : Message} {h : Hash} {p : Place} {mark : Mark}
    {a b : BitVec 256} {x : Duo} {u w : MachineState}

theorem Starting.present (start : Starting x u w)
    (tail : pairBudget x.h x.p u w 666311421 (CYCLE_LIMIT - 33688580))
    (first : (evalWithAnswerFn x.h (owner x.v x.sa x.a x.p x.y)).2.isSome = true) :
    (evalWithAnswerFn x.h (owner x.v x.sb x.b x.p x.y)).2.isSome = true := by
  obtain ⟨l,r,i,j,left,right,alt⟩ := tail
  have room : 33688580 + 666311421 ≤ CYCLE_LIMIT := by decide
  rcases alt with ⟨_,typed,_,cost⟩ | ⟨k,m,cut,_,_,_,_,_,cost,_⟩
  · obtain ⟨n,pre,lim⟩ := start.run.right
    obtain ⟨t,z,last,_,done,yes,le⟩ := packed x.h r typed
    have eq := (Issue.owner_result (pre.trans (right.1.trans last)) done (by omega)).1
    unfold owner
    rw [evalWithAnswerFn_bind,evalWithAnswerFn_pure]
    change (if issued (haltRun x.h (ownerStart x.v x.sb x.b x.p x.y)).1
      then some () else none).isSome = true
    simp only [eq,yes,if_true,Option.isSome_some]
  · obtain ⟨n,pre,lim⟩ := start.run.left
    obtain ⟨t,last,_,pc,_,_,_⟩ := ownerCut x.h l k cut
    have eq := (Issue.owner_result (pre.trans (left.1.trans last)) (.inl (.inl pc)) (by omega)).1
    unfold owner at first
    rw [evalWithAnswerFn_bind,evalWithAnswerFn_pure] at first
    change (if issued (haltRun x.h (ownerStart x.v x.sa x.a x.p x.y)).1
      then some () else none).isSome = true at first
    rw [eq,log_not_issued t pc,if_neg (by decide)] at first
    cases first

theorem ownerEval (sk : SecretKey) (m : Message) (h : Hash) (p : Place)
    (sa : Salt) (a : BitVec 256) :
    ((S sk m sa a).r0 h p).2 =
      (evalWithAnswerFn (mask p h) (owner (evalWithAnswerFn h (launch sk m))
        sa a p ((S sk m sa a).r1 h p).2.2)).2 := by
  change (evalWithAnswerFn h (segment sk m (.leaf p)
    (fun w => owner w sa a p ((S sk m sa a).r1 h p).2.2))).2 = _
  simp only [segment,evalWithAnswerFn_bind,restrict_eval,mask]

theorem Traversal.presence (search : Traversal) {pair : Node × Node} {tree : MachineState}
    (root : evalWithAnswerFn h (Top.root Top.scanFull sk) = some pair)
    (boot : LogCap.BootProof.Returned sk m h pair tree)
    (sa sb : Salt) (l : pick mark a = some p) (r : pick mark b = some p)
    (first : ((S sk m sa a).r0 h p).2.isSome = true) :
    ((S sk m sb b).r0 h p).2.isSome = true := by
  obtain ⟨u,w,start⟩ := startingOfReturned root boot sa sb l r
  rw [ownerEval] at first ⊢
  exact start.present (search start) first

open Alias29.U2752.SignerLog.Reader.Replay (Indexed Witness)

theorem Traversal.indexed (search : Traversal) {pair : Node × Node} {tree : MachineState}
    (root : evalWithAnswerFn h (Top.root Top.scanFull sk) = some pair)
    (boot : LogCap.BootProof.Returned sk m h pair tree)
    {retained : Place → Bool}
    (live : ∀ v, retained v = true → ∃ t, Witness sk m mark h v t)
    (word : ℕ → BitVec 256) (salt : ℕ → Salt) (active : ℕ → Prop) :
    Indexed sk m mark h retained word salt active := by
  refine ⟨live,?_⟩
  intro i _ v _ pickI t ticket
  exact search.presence root boot t.1 (salt i) ticket.1 pickI

#print axioms Starting.present
#print axioms ownerEval
#print axioms Traversal.presence
#print axioms Traversal.indexed
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
