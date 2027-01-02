import SignLogA5OwnerCounters2752
import SignLogA5Clear2752
import SignLogA5Lower2752
import SignLogRingAfterClear2752
import SignHeadTransfer
import SignLogRingPaidSearch2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open Alias29.U2752.Signer.Scan
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores.Owner (Height OutsideMenu)
open Stores.Owner.LogRows (Dispatched Beyond dispatch)
open Stores.Menu (Parameters)
open Attached.Route (Counter)
open RingRows.LogCharge (AtClear ExtraFrame)
open RowWindow (Charge)
variable {s u v t : MachineState} {d : Height}

theorem extraInstalled (first : AtSelect d s u) (second : Dispatched d u t) :
    ExtraFrame s t := by
  obtain ⟨w,tree,_,_,_,_,mem⟩ := second.tree
  intro q hq
  have ne : q ≠ 0x18f8 := by rintro rfl; exact absurd hq (by decide)
  refine Eq.trans ?_ ((mem q ne).trans (first.frame q (by unfold OutsideMenu; omega)))
  by_cases high : 0x800000 ≤ q.toNat
  · exact tree.high q high
  · exact tree.frame q ⟨by rintro rfl; exact absurd hq (by decide),by omega,by omega⟩
      (by unfold Beyond; omega)

def FreshCounters (s : MachineState) : Prop :=
  Stores.OwnerOffer.count s = 1150000 ∧ s.getMem 0x18f8 = 0

theorem seekHeaders (h : Hash) (a : Parameters s) (r : AtClear d.value.toNat s u) :
    ∃ t, Charge h u t 0 28099 ∧ SearchStart d s t ∧ KeptCopy u t ∧
      ExtraFrame u t ∧ FreshCounters t ∧ Stores.Owner.LogRows.JoinHeaders.Installed d t ∧
      ∃ i, Dry h u t i ∧ i ≤ 28099 := by
  have lim : d.count ≤ 64 := by cases d <;> decide
  have count : (u.getReg .x26).toNat = d.count := by rw [r.owners]; cases d <;> rfl
  obtain ⟨v,prep,pc,stack,mem,flags⟩ :=
    Stores.Owner.LogMenu.quietClear h r.pc (by cases d <;> decide) lim count
  have start : AtSelect d u v :=
    ⟨pc,stack.trans r.state,
     (mem 4376 (by unfold OutsideMenu; decide)).trans (BitVec.eq_of_toNat_eq r.height),flags,mem⟩
  obtain ⟨t,run,out⟩ := Stores.Owner.LogRows.dispatch start.pc start.stack start.depth
  have endpc : t.pc = d.seek := by
    obtain ⟨_,tree,_⟩ := out.tree
    exact tree.seek.pc
  have pre := Issue.OwnerExit.stopped h run (by rw [endpc]; cases d <;> decide)
  have both := prep.trans (Quiet.ofSteps run pre)
  have cost : 4+384*d.count+(d.total+390) ≤ 28099 := by cases d <;> decide
  have facts := Stores.Owner.LogRows.Counters.dispatchFacts start.pc start.stack start.depth run
  exact ⟨t,both.bill.weaken cost,search_start a ⟨u,r,start⟩ out,installed start out,
    extraInstalled start out,⟨facts.1,
      Stores.Owner.LogRows.Counters.dispatchPad out⟩,facts.2,_,both.dry,cost⟩

theorem seekQuiet (h : Hash) (a : Parameters s) (r : AtClear d.value.toNat s u) :
    ∃ t, Charge h u t 0 28099 ∧ SearchStart d s t ∧ KeptCopy u t ∧
      ExtraFrame u t ∧ FreshCounters t ∧ ∃ i, Dry h u t i ∧ i ≤ 28099 := by
  obtain ⟨t,bill,start,copy,extra,fresh,_,dry⟩ := seekHeaders h a r
  exact ⟨t,bill,start,copy,extra,fresh,dry⟩

theorem seekFrame (out : SearchStart d s t) (extra : ExtraFrame s t) : LowerFrame s t := by
  apply LowerFrame.of_full
  intro x hx
  rcases hx with retry|history|other|counter|fields
  · exact out.ready.retry x retry
  · exact out.ready.history x history
  · rcases other with (saved|seed|pack)|⟨i,hi,rfl⟩
    · apply out.storage
      unfold SavedPath.region at saved
      unfold RingRows.InputStorage RingRows.PathStorage RingRows.Storage
      omega
    · exact extra _ (by rcases seed with rfl|rfl <;> decide)
    · rcases pack.bounds with low|high
      · exact out.ready.fields x (by omega) (by omega)
      · apply out.storage
        unfold RingRows.InputStorage RingRows.PathStorage RingRows.Storage
        omega
    · apply extra
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
  · simp only [Counter,List.mem_cons,List.not_mem_nil,or_false] at counter
    rcases counter with rfl|rfl|rfl|rfl|rfl <;>
      exact out.ready.saved _ (by decide) (by decide) (by decide)
  · rcases fields with data|data|rfl
    · exact out.ready.fields _ (by omega) (by omega)
    · exact out.ready.fields _ (by omega) (by omega)
    · exact out.ready.saved _ (by decide) (by decide) (by decide)
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place)
open Stores.RingMeta (SameInputs digitAt)
open Attached.Route (Ring height)
open RingRows.Twin (Legal)
attribute [local irreducible] RingRows.price

open Issue (Prefix ownerStop)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark)

structure TracedSearch (h : Hash) (p : Place) (a : BitVec 256) (sa : Salt)
    (s t u v : MachineState) : Prop where
  pair : ComparedSearch h p a sa s t u v
  frame : LowerFrame s u
  high : highFrame s u
  modelHigh : highFrame t v
  fresh : FreshCounters u ∧ FreshCounters v
  headers : Stores.Owner.LogRows.JoinHeaders.Installed (height p) u ∧
    Stores.Owner.LogRows.JoinHeaders.Installed (height p) v
  fields : ∀ k, RingFields k u
  actual : ∃ i, good h ownerStop (.leaf p) s u i ∧ i ≤ 33688579
  trace : ∃ j, good h ownerStop (.leaf p) t v j ∧ j ≤ 33688579

section
variable {s t u v old dec entry : MachineState} {n k d : ℕ} {sa : Salt} {p : Place} {a : BitVec 256}

theorem tracedSearch (ring : Ring retryExtra old dec p n k s) (primed : Primed p a sa t)
    (eq : SameInputs s t) (base : OfferBase s t) (guard : t.getByte 5166 = s.getByte 5166)
    (legal : Legal (height p).value.toNat s) (digit : (s.getByte (digitAt 45)).toNat ≤ 13)
    (salt : SaltWords sa s)
    (seed : Seeded entry old) (other : Seeded entry t) (h : Hash) :
    ∃ u v, TracedSearch h p a sa s t u v := by
  have lo : 4 ≤ (height p).value.toNat := by cases height p <;> decide
  have hi : (height p).value.toNat ≤ 6 := by cases height p <;> decide
  have low : Seeded entry s :=
    fun x hx => (ring.extra x (.inl (.inr (.inl hx)))).trans (seed x hx)
  obtain ⟨x,y,run,extra,modelExtra,fields,physical,trace⟩ := RingRows.Twin.clearTraced (d := (height p).value.toNat) (s := s) (t := t) h (RingRows.ringPosition ring)
    ⟨ring.pc,ring.base,congrArg BitVec.toNat ring.height,ring.parameters.caps⟩
    ⟨primed.pc,primed.stack,congrArg BitVec.toNat primed.height,primed.parameters.caps⟩
    lo hi eq guard low other legal digit
  obtain ⟨u,lu,fu,ku,ex,lc,lh,ia,da,la⟩ := seekHeaders (d := height p) h ring.parameters run.l
  obtain ⟨v,rv,fv,kv,mex,rc,rh,j,dry,jl⟩ := seekHeaders (d := height p) h primed.parameters run.r
  obtain ⟨_,_,data⟩ := run.copied
  have fix := data.left.fixed data.right ((salt.seek run.l.storage).eq (primed.salt.seek run.r.storage))
    data.guard data.sibling
  have labels : SameLabels (height p).value.toNat x y := data.label
  have full := extra.trans ex
  have price := RingRows.LogCharge.price_bound lo hi
  obtain ⟨ib,tb,lb⟩ := physical
  have out : good h ownerStop (.leaf p) x u ia := ⟨da.1,[],da.2,by simp⟩
  have actual : ∃ k, good h ownerStop (.leaf p) s u k ∧ k ≤ 33688579 :=
    ⟨_,goodTrans _ _ _ _ _ _ _ _ tb out,by omega⟩
  obtain ⟨i,tr,il⟩ := trace
  have post : good h ownerStop (.leaf p) y v j := ⟨dry.1,[],dry.2,by simp⟩
  have keptFields (k : Fin 4) : RingFields k u := by
    intro m hm
    rw [ku.inputs.triple m (by omega)]
    exact fields k m hm
  refine ⟨u,v,⟨run.left.trans lu,run.right.trans rv,fu,fv,?_,base.seek fu.ready fv.ready,
    primed.seek fv.ready fv.storage,fix.move ku.inputs kv.inputs,labels.move hi ku kv⟩,
    seekFrame fu full,fun q hq => full q (.inr (.inr hq)),
    fun q hq => (modelExtra.trans mex) q (.inr (.inr hq)),⟨lc,rc⟩,⟨lh,rh⟩,keptFields,actual,_,
    goodTrans _ _ _ _ _ _ _ _ tr post,by omega⟩
  intro i hi j hj
  rw [fv.ready.records i hi,fu.ready.records i hi,eq.byte_eq i hi j hj]

end

variable {entry tree old t d s : MachineState} {p : Place} {n k i j : ℕ}
  {mark : Mark} {h : Hash} {fs : Uniform2752.Loop.History Place} {a : BitVec 256}

theorem paidTraced {sk : SecretKey} {m : Message}
    (top : OwnerStartup sk m h)
    (live : LogCap.ScanAt (LogCap.tailEntry sk m) tree h mark fs i j old)
    (paid : Paying old t i a p) (run : Steps image t 310 424 d)
    (ring : Ring retryExtra old d p n k s)
    (pick : Uniform2752.Digest.pick mark a = some p)
    (sa : Salt) (salt : SaltWords sa s) :
    let z := ownerStart (evalWithAnswerFn h (startup sk m)) sa a p (readTarget s)
    Prefix image h ownerStop z (z.setPC 0x69cc) 1 ∧
      ∃ u v, TracedSearch h p a sa s (z.setPC 0x69cc) u v := by
  intro z
  have high : Stores.Menu.High (LogCap.tailEntry sk m) (evalWithAnswerFn h (startup sk m)) := top.high
  have init : LogCap.tailEntry sk m = initialState legacy2752 .sign (sk,m) := legacy_initial _
  rw [init] at high
  obtain ⟨jump,primed⟩ := top.primed sa (readTarget s) pick
  obtain ⟨eq,guard⟩ := paid_inputs_guard (sk,m) live init paid run ring high pick sa (readTarget s)
  have legal := legal_left eq guard (legal_owner (sk,m) high pick sa (readTarget s))
  have other : Seeded (LogCap.tailEntry sk m) z :=
    owner_seed top.seed sa a p (readTarget s)
  have same : SameInputs s (z.setPC 0x69cc) :=
    ⟨eq.packedPos,eq.bitsWord,eq.row,eq.height,eq.caps,eq.digits⟩
  have digit : (s.getByte (digitAt 45)).toNat ≤ 13 := by
    let v := evalWithAnswerFn h (startup sk m)
    have before : FieldConstants (pay v sa a p) :=
      ((FieldConstants.initial (sk,m)).keep high).keep fun q hq => pay_above v sa a p q (by omega)
    rw [← eq.digits 45 (by decide),MachineState.getByte,ownerStart,
      install_low _ _ _ _ _ (by decide)]
    exact RingDigits.decoder45 rfl before
  exact ⟨jump,tracedSearch ring primed same (base_of_ring ring eq pick rfl) guard
    legal digit salt live.carry.seed (fun q hq => other q hq) h⟩
end

#print axioms paidTraced
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
