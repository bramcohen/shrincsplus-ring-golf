import SignLogCapOrders2752
import SignLogStageLocations2752
import SignLogMarkGate2752
import Alias29Query
import SignLogCapRowIndex2752
import SignLogCapLand2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages
open Alias29.Contest Alias29.Contest.SaltWire
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

section
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base (hashInput_eq_mkQuery)
open Alias29.Shortage (Ans)
open Uniform2752 Uniform2752.GiveUp Uniform2752.GiveUp.Phys
open Uniform2752.GiveUp.DirectRows (eligible)
open Uniform2752.GiveUp.Phys.LogCapPrefix (CapRowInput ReadyCap remFuel)
open LogRows (header)
open LogRows.Orders (CapReached)
open scoped Classical
noncomputable section

variable {D : Finset Query}

theorem packet_mem (cover : Covers D) (l b c : ℕ) (x : LogRows.Payload) :
    OfferClass.packet l b c x ∈ D := by
  let w := OfferClass.words l b c x
  let s := (initialMachine.setReg .x11 64).writeWords 0
    [w 0,w 1,w 2,w 3,w 4,w 5,w 6,w 7]
  have eq : hashInput s = OfferClass.packet l b c x := by
    refine hashInput_eq_mkQuery s 0 1 (by decide) w rfl rfl (by decide) (by decide) ?_
    intro j hj
    interval_cases j <;> rfl
  exact eq ▸ cover s

variable (sk : SecretKey) (m : Message) (mark : Digest.Mark)

def CapSearch (cover : Covers D) : Prop :=
  ∀ (i j : ℕ) (fs : Loop.History Digest.Place) (x : RetryPrefix.Env D (2^25)),
    SignLogCapPotential.Active i j →
    ReadyCap (initialState sub .sign (sk,m)) mark (visit sk m)
      (fun z => evalWithAnswerFn (extend D ∅ z.1) (markedLost sk mark) = false) i j fs x →
    ∀ a p, selectPhys mark fs a = some p →
    ∀ k : Fin 4, eligible fs p k → ∀ w : D → Ans,
      CapReached (header (p := p) (i := k) (packet_mem cover _ _ _)) (initialState sub .sign (sk,m))
        (S sk m) (remFuel i) x a
        (Refresh.paint (lockedRun (initialState sub .sign (sk,m)) (LogRows.C (initialState sub .sign (sk,m)) D)
          (footPhys (LogRows.C (initialState sub .sign (sk,m)) D) (LogRows.R D)) fs) x.1 w)

def cap_input (cover : Covers D) (work : CapSearch sk m mark cover) :
    CapRowInput (initialState sub .sign (sk,m)) mark (visit sk m) (S sk m) (markedLost sk mark)
      (LogRows.C (initialState sub .sign (sk,m)) D) (LogRows.R D) where
  replay := logReplay sk m (initialState sub .sign (sk,m)) cover
  apart := LogRows.regionsApart D
  common := LogRows.common (initialState sub .sign (sk,m))
  seedOff := LogRows.noSeedR (initialState sub .sign (sk,m))
  first i j fs x live ready a p sel k active w :=
    (work i j fs x live ready a p sel k active w).pass (logReplay sk m (initialState sub .sign (sk,m)) cover)

end
end

section
open ShrincsGolf OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan.Attached (Layer)
open ShrincsGolfCandidate.S2795.Wire (query_word)
open Uniform2752.SignRows (AddressStages)
open Uniform2752.Reuse.Mask (Addr)
open Uniform2752.Digest (Place)
open Uniform2752.Asked (projected restrict_eval)
open Uniform2752.GiveUp.LogRows (localFailure)
open scoped Classical
noncomputable section

variable {sk : SecretKey} {m : Message} {h ref : Hash} {p : Place} {l : Layer}
    {sa : Salt} {a : BitVec 256}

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
end

section
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.Shortage (Ans)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Uniform2752.GiveUp.LogRows (Header drawSplit oracleAt payload offers)
open Uniform2752.GiveUp.LogRows.Orders (Root CapEvents CapLocal)
open Offers (Prepared credit)
open scoped Classical
noncomputable section

variable {D : Finset Query} {s : MachineState} {l : Layer} {p : Place}
    {sk : SecretKey} {m : Message} {ref : Hash} {sa : Salt} {a : BitVec 256}
    {n b c : ℕ} {u : D → Ans} {tape : Fin (2^25) → Ans}

theorem fits_credit (r : Root) (l : Layer) :
    (r.order (rowIndex l)).length ≤ credit l := by
  have eq : offers (rowIndex l).val = credit l := by cases l <;> decide +kernel
  rw [Root.order,List.length_take,← eq]
  exact Nat.min_le_left _ _

def LowerMachine (hdr : Header D (rowIndex l) p b c) (s : MachineState) (n : ℕ)
    (u : D → Ans) (tape : Fin (2^25) → Ans) (sk : SecretKey) (m : Message)
    (sa : Salt) (a : BitVec 256) (ref : Hash) : Prop :=
  let Z := (drawSplit hdr.draw).N → Ans
  ∃ (carry : Z → Fin (newCT (rowIndex l).val)) (root : Z → Root) (ovf : Z → Prop),
    CapEvents (rowIndex l) root ovf ∧
    ∀ v : Uniform2752.GiveUp.LogRows.R D (rowIndex l).val p → Ans,
      let z := ((drawSplit hdr.draw).equiv v).1
      let g := oracleAt s n u tape v
      let f := rowHash p l g
      (root z).Good (rowIndex l) → ¬ ovf z →
      Offers.Prepared f (basePlace p l) l (carry z)
        (fun j => f (OfferClass.packet (rowIndex l).val b c (payload j)))
        ((root z).order (rowIndex l))
        (start (evalWithAnswerFn g (launch sk m)) (basePlace p l)
          (rowTarget sk m sa a ref p l) l)

theorem LowerMachine.local_order {hdr : Header D (rowIndex l) p b c}
    (machine : LowerMachine hdr s n u tape sk m sa a ref) :
    CapLocal hdr s n u tape (S sk m sa a) ref := by
  obtain ⟨carry,root,ovf,events,steps⟩ := machine
  refine ⟨carry,root,ovf,events,?_⟩
  refine fun v ok clear bad => ?_
  let g := oracleAt s n u tape v
  have eq : (fun j => g (OfferClass.packet (rowIndex l).val b c (payload j))) =
      (fun j => rowHash p l g (OfferClass.packet (rowIndex l).val b c (payload j))) :=
    funext fun j => (packet_projected hdr g (payload j)).symm
  unfold g at eq
  rw [eq]
  exact (steps v ok clear).failure (fits_credit _ l) (lower_miss l bad)

end
end

end Alias29.U2752.SignerLog.Scan.TargetStages
