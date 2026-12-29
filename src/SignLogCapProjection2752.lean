import SignLogCapActive2752
import SignRouteOfferFrame

/-! See docs/reduction/SignLogCapProjection2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.Signer.Scan.Attached.Route.LowerCall (parent)
open ShrincsGolfCandidate.S2795.Wire (unpackWord query_word)
open Uniform2752.SignRows (AddressStages)
open Uniform2752.Reuse.Mask (Addr)
open Uniform2752.Digest (Place)
open Uniform2752.Asked (projected restrict_eval)
open Uniform2752.GiveUp.LogRows (localFailure)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

variable {sk : SecretKey} {m : Message} {h ref : Hash} {p : Place} {l : Layer}
    {sa : Salt} {a : BitVec 256}

def rowIndex (l : Layer) : Fin 4 := ⟨(parent l).idx,(parent l).lt⟩

def basePlace (p : Place) : Layer → Place
  | .ht2 => (0,0,0,p.2.2.2)
  | .ht1 => (0,0,p.2.2)
  | .ht0 => (0,p.2)

def rowTarget (sk : SecretKey) (m : Message) (sa : Salt) (a : BitVec 256)
    (ref : Hash) (p : Place) : Layer → ℕ
  | .ht2 => 0
  | .ht1 => ((S sk m sa a).r3 ref p).2.2
  | .ht0 => ((S sk m sa a).r2 ref p).2.2

def rowHash (p : Place) (l : Layer) (h : Hash) : Hash :=
  projected (permitted (addr (rowIndex l).val p)) h


theorem packet_projected {D : Finset Query} {i : Fin 4} {b c : ℕ}
    (hdr : Uniform2752.GiveUp.LogRows.Header D i p b c)
    (g : Hash) (x : Uniform2752.GiveUp.LogRows.Payload) :
    projected (permitted (addr i.val p)) g (OfferClass.packet i.val b c x) =
      g (OfferClass.packet i.val b c x) := by
  unfold projected
  apply if_pos
  constructor
  · intro e
    have eq := congrArg BitVec.toNat e
    unfold OfferClass.packet at eq
    rw [query_word 1 (by decide) _ (by decide),OfferClass.word0_toNat i.isLt hdr.leaf] at eq
    change _ = 3 at eq
    omega
  · intro v found
    have here : MaskClasses.row2752 (OfferClass.packet i.val b c x) = some (addr i.val p) :=
      (hdr.member x).2.1
    exact Option.some.inj (found.symm.trans here)

theorem flag {L : Type} (u : Addr) (f : L → Place) (z y : L) (l : Layer)
    (target : ℕ) (sk : SecretKey) (m : Message) (h : Hash) :
    (evalWithAnswerFn h (AddressStages.selectLeaf
      (segment sk m u (fun v => fromLeaf (fun x => run v l target (f x)) z l)) y)).2.1 =
      decide ((evalWithAnswerFn (projected (permitted u) h)
        (run (evalWithAnswerFn h (launch sk m)) l target (f z))).1.pc = successPC l) := by
  simp only [AddressStages.select_eval,segment,evalWithAnswerFn_bind,restrict_eval,fromLeaf,
    evalWithAnswerFn_pure,Uniform2752.SignRows.Record.value]

theorem lower_miss (l : Layer) (bad : localFailure (rowIndex l) p (S sk m sa a) h ref) :
    (evalWithAnswerFn (rowHash p l h)
      (run (evalWithAnswerFn h (launch sk m)) l (rowTarget sk m sa a ref p l)
        (basePlace p l))).1.pc ≠ successPC l := by
  intro ok
  cases l with
  | ht2 =>
    have fail := (flag (.top p.2.2.2) (fun x => (0,0,x,p.2.2.2)) 0 p.2.2.1 .ht2
      0 sk m h).symm.trans bad
    exact (by decide : true ≠ false) ((decide_eq_true ok).symm.trans fail)
  | ht1 =>
    have fail := (flag (.suffix p.2.2) (fun x => (0,x,p.2.2)) 0 p.2.1 .ht1
      ((S sk m sa a).r3 ref p).2.2 sk m h).symm.trans bad
    exact (by decide : true ≠ false) ((decide_eq_true ok).symm.trans fail)
  | ht0 =>
    have fail := (flag (.branch p.2) (fun x => (x,p.2)) 0 p.1 .ht0
      ((S sk m sa a).r2 ref p).2.2 sk m h).symm.trans bad
    exact (by decide : true ≠ false) ((decide_eq_true ok).symm.trans fail)

end
end Alias29.U2752.SignerLog.Scan.TargetStages
