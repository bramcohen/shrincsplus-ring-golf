import SignLogCapRetain2752
import SignLogCapTopEnter2752
import SignLogIndexedBoot2752
import SignLogTargetMatch2752

/-! See docs/reduction/SignLogCapRowBoot2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest
open Alias29.Shortage (Ans)
open Alias29.U2752.Signer.Scan
open Uniform2752.Digest (Place Mark)
open Uniform2752.CountScreen (newCT)
open Uniform2752.GiveUp.LogRows (oracleAt)
open Attached (Layer)
open Attached.Route (Request)
open Attached.Route.LowerCall (parent)
open LogCap (extra boot_front boot_before_scan bootRun)
open Offers (OrderedAfter)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000

variable {sk : SecretKey} {m : Message} {h g : Hash} {mark : Mark}
    {l : Layer} {p : Place} {ι : Type}

theorem launch_ready (paths : LogCap.BootPaths sk m)
    (good : evalWithAnswerFn g (markedLost sk mark) = false) :
    ∃ tree, LogCap.Ready (initialState sub .sign (sk,m)) tree g mark 0 0
      (evalWithAnswerFn g (launch sk m)) := by
  obtain ⟨p,pair,eq⟩ := marked_pair sk mark g good
  obtain ⟨tree,d,room,safe,span,_⟩ := paths g p pair
  have limit := room.trans (show 4416150000 ≤ CYCLE_LIMIT by decide +kernel)
  obtain ⟨same,_⟩ := LogCap.boot_before_scan d.pc (by omega)
  have frame : LogCap.BootFrame (LogCap.tailEntry sk m) tree g p (LogCap.bootRun sk m g).1 := by
    rw [same]
    exact d
  have start := (d.front room safe span pair).2
  obtain ⟨l,r⟩ := Top.root_small g sk pair
  have pads : LogCap.PadZero (LogCap.bootRun sk m g).1 := by rw [same]; exact span.pads
  refine ⟨tree,?_⟩
  rw [start.launch_eq.1,← eq]
  exact (LogCap.boot_front (tree := tree) (mark := Signer.TopTokens.mark p) d.pc limit
    frame.state frame.counter frame.paid ⟨frame.bitmap,logInv_nil frame.log⟩
    ⟨frame.saved,frame.table,frame.tokens.tokens,frame.path,frame.high,frame.seed,frame.counts,
      ⟨p,⟨rfl,frame.identity⟩,frame.tokens,Top.quotient_lt l,Top.quotient_lt r⟩,pads⟩).1

local instance : DecidableEq Layer := Classical.typeDecidableEq _

def RowEntry (p : Place) (l : Layer) (v : MachineState) (target : ℕ) (t : MachineState) : Prop :=
  let d := canonical v p
  Request extra d d p (2^25-1) 25 l t ∧ allCounts (Bitmap.mem t) ∧
    (if l = .ht2 then HT3.Output p.2.2.2.val d t else t.getMem 0x18f0 = BitVec.ofNat 64 target)

theorem row_prepared_of_ready {tree : MachineState} {c : Fin (newCT (parent l).idx)} {f : ι → Ans} {xs : List ι}
    (ready : LogCap.Ready (initialState sub .sign (sk,m)) tree g mark 0 0
      (evalWithAnswerFn g (launch sk m)))
    (target : ℕ)
    (order : ∀ t, RowEntry (basePlace p l) l (evalWithAnswerFn g (launch sk m)) target t →
      OrderedAfter h (basePlace p l) l c f xs t) :
    Offers.Prepared h (basePlace p l) l c f xs
      (start (evalWithAnswerFn g (launch sk m)) (basePlace p l) target l) := by
  have zero : (basePlace p l).1.val = 0 := by cases l <;> rfl
  by_cases top : l = .ht2
  · subst l
    apply Offers.Reentry.top_prepared (sk,m) ready zero target
    exact fun t req tab out => order t ⟨req,tab,by rw [if_pos rfl]; exact out⟩
  · apply Offers.Reentry.prepared (sk,m) ready top zero target
    exact fun t req tab out => order t ⟨req,tab,by rw [if_neg top]; exact out⟩

theorem row_prepared {c : Fin (newCT (parent l).idx)} {f : ι → Ans} {xs : List ι}
    (paths : LogCap.BootPaths sk m) (good : evalWithAnswerFn g (markedLost sk mark) = false)
    (target : ℕ)
    (order : ∀ t, RowEntry (basePlace p l) l (evalWithAnswerFn g (launch sk m)) target t →
      OrderedAfter h (basePlace p l) l c f xs t) :
    Offers.Prepared h (basePlace p l) l c f xs
      (start (evalWithAnswerFn g (launch sk m)) (basePlace p l) target l) := by
  obtain ⟨tree,ready⟩ := launch_ready paths good
  exact row_prepared_of_ready ready target order

#print axioms row_prepared_of_ready
#print axioms launch_ready
#print axioms row_prepared
end
end Alias29.U2752.SignerLog.Scan.TargetStages
