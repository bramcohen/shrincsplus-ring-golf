import ReaderPosteriorPaidLaunch2752
import ReaderFocusedOwnerPublic2752

/-! See ReaderPosteriorOwnerReturn2752.md. -/
namespace Uniform2752.Reader.Prep.Measure.Snapshot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Finset
open Alias29.U2752 (legacy2752 SignerLog)
open Alias29.U2752.Signer.Scan
open Alias29.U2752.MaskClasses (row2752)
open Stores.OwnerOffer.Callback (Back)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (result)
open Alias29.U2752.SignerLog.Scan.TargetStages.Isolated (focusedEntry focusedEntry_spec focusedEntry_localSeek)
open Alias29.U2754.Images (Bank request untouched)
open Alias29.Images.Tree (seed128)
open Alias29.Contest (extend)
open Uniform2752.Digest (Place)
open Uniform2752.Reader.ConcreteKernel.InstalledPosterior (shift rowDecisions Payload)
open Uniform2752.Reader.FocusedOwner (E focus)
open Uniform2752.Reader.PM (quarter_book mask Nonces packets tupleCells packetRow)
open Uniform2752.Reader.PaidCylinder (paidBase)
open Uniform2752.Reader.PlaceLayers (allSched total treesL)
open Uniform2752.Reader.QuarterShift (phiShift phiShift_off_quarter phiShift_at_zero deepZeros)
open Uniform2752.Reuse.Mask (layoutDeep)
open Uniform2752.Reuse.Mask.LogRows (ownerCarry clearAt mem_keep_decisions_iff leaves q_end)
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.LogHeap.Logical.Upper (layerNumber)
open Alias29.U2752.LogHeap.Logical.Traverse (treeNumber)
open Short2755.Primary.RootGame.Alias29.Census (keep)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ringQuery ring_low DCell deepQuery deep_low cellVal)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (isQuarter packed ring_inj)
open Uniform2754.Calls.Wire (Ring widen)
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel (Atom)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce (Count)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Menu.Transport.QueueSite (Loc)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
  (Ordered vectorAt physicalZeros)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered
  (publicAt canonical atOne)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter (Trial size)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid (Tables)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling.DirectColumn
  (SeedWords)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
  (request_low)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 2900000


open Alias29.U2752.SignerLog.CapIssue (Arrived)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (RingCut)


theorem returnedOffer_of_active_observation (a : Adversary SignerLog.sub.sizes) (Q : ℕ)
    {V : Type} (src : ReturnChoice.Source V) {trial : Trial Empty}
    (fit : src.Fits (domain a Q) trial) (fixed : DirectGate.Fixed src.menu)
    {x : Paid} {d w u : MachineState} (launch : Launch x d w) (cut : RingCut x d w u)
    (sameKey : x.sk = trial.sk) (sameHash : x.h = trial.h)
    (active : src.ActiveObservation x.p (result x .ht0).2.2) :
    ∃ v t, ReturnedOffer x v t := by
  obtain ⟨s,input,U,e,start,high,ordinary,seen⟩ := active
  obtain ⟨_,_,_,_,_,_,_,f,att,_,kept⟩ := fit
  rw [← sameKey] at att
  rw [← sameHash] at kept
  have seen' : ∀ o t i, e.present o t i →
      ExaminedRank (f.menu src.menu src.hash) src.seed src.hash x.p o t i := seen
  have physical := Ordered.activeObserved att kept (bank a Q)
    (show DirectGate.Fixed (f.menu src.menu src.hash) from fixed) ordinary True.intro seen'
  unfold Ordered.observed at physical
  obtain ⟨n,checked,_⟩ := Ordered.checkedSome physical
  obtain ⟨_,ready,_,_⟩ := cut.facts
  obtain ⟨b,i,j,front,rows⟩ := firstSeeksWithRows launch ready
  obtain ⟨t,v,_,_,left,_,alt⟩ := front.receipts launch ready rows
  rcases alt with ⟨⟨q,n₁,m,pre,post,_,sel⟩,_⟩ | ⟨k,_,⟨stopAt,eq⟩,_⟩
  · exact ⟨q,t,d,w,u,b,i,j,launch,cut,front,n₁,m,pre,post,sel⟩
  · subst k
    have no := front.mixedZero (input := input)
      (g := Ordered.focused x.p (physicalZeros x.sk x.h x.p) x.h)
      launch rows left.1 stopAt start high
      (Ordered.focusedVector _ _).symm (fun _ pub => Ordered.focusedSame _ _ (.inl pub))
    exact (no ⟨n,checked.1⟩).elim

theorem posterior_active_of_eligible
    (a : Adversary SignerLog.sub.sizes) (Q : ℕ) (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (payload : Payload)
    (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var)
    {x : Paid} (eligible : ReturnChoice.Source.EligiblePaid u.raw (u.reference (bank a Q)) x) :
    let s := posteriorSourceWith a Q I u payload owner baseMenu
    s.menu.active x.p → s.ActiveObservation x.p (result x .ht0).2.2 := by
  intro s active
  let h := u.reference (bank a Q)
  let Y := SignedRow.PointOwner.offers I {owner with seed := payload.1} u.raw h
  have fit : Y.Fits h s.menu := by
    have F := SignedRow.AllRow.fits I (bank a Q) u.raw {owner with seed := payload.1} baseMenu h
    exact ⟨F.fixed,F.visits,F.active,F.record,F.exam⟩
  have carry : (ReturnChoice.Source.offerCarryOf u.raw h x.p).val =
      (result x .ht0).2.2 := by
    let e : ∃ x₀ : Paid, x₀.p = x.p ∧ ReturnChoice.Source.EligiblePaid u.raw h x₀ :=
      ⟨x,rfl,eligible⟩
    unfold ReturnChoice.Source.offerCarryOf
    rw [dif_pos e]
    exact e.choose_spec.2.carry eligible e.choose_spec.1
  have live : (Y.requests h).active x.p := fit.active ▸ active
  obtain ⟨e,yes⟩ := live.1
  obtain ⟨seek,high,_⟩ :=
    SignedRow.ownerStartAt_spec I x.p (ReturnChoice.Source.offerCarryOf u.raw h x.p)
  rw [carry] at seek
  exact ⟨Y.start x.p,I,Y.higher x.p,e,seek,high,yes,fit.examinedRank live yes⟩


#print axioms posterior_active_of_eligible

theorem posterior_active_of_cut
    (a : Adversary SignerLog.sub.sizes) (Q : ℕ) (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (payload : Payload)
    (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var)
    {trial : Trial Empty} {x : Paid} {d w v : MachineState}
    (launch : Launch x d w) (cut : RingCut x d w v)
    (sameKey : x.sk = trial.sk) (sameHash : x.h = trial.h)
    (pack : u.packet (bank a Q) =
      (Uniform2752.Reader.PM.UpperWalk.undo u.raw (u.reference (bank a Q))
        (domain a Q)).packet (bank a Q)) :
    let s := posteriorSourceWith a Q I u payload owner baseMenu
    s.Fits (domain a Q) trial → s.menu.active x.p →
      s.ActiveObservation x.p (result x .ht0).2.2 := by
  intro s fitted active
  let h := u.reference (bank a Q)
  let Y := SignedRow.PointOwner.offers I {owner with seed := payload.1} u.raw h
  have fit : Y.Fits h s.menu := by
    have F := SignedRow.AllRow.fits I (bank a Q) u.raw {owner with seed := payload.1} baseMenu h
    exact ⟨F.fixed,F.visits,F.active,F.record,F.exam⟩
  have eligible : ReturnChoice.Source.EligiblePaid u.raw h x := by
    obtain ⟨_,_,co,_,_,_,_,r,att,_,kept⟩ := fitted
    have packet : (r.menu s.menu s.hash).chainPacket =
        (Uniform2752.Reader.PM.UpperWalk.undo u.raw h (domain a Q)).packet (bank a Q) := pack
    refine ⟨⟨d,w,v,launch,cut⟩,?_,?_,?_,?_⟩
    · rw [sameHash,sameKey]
      exact TopReplay.trueLeaf att kept (bank a Q) co packet
    · rw [sameKey,sameHash]
      exact co
    · rw [sameHash]
      exact TopReplay.scheduled att kept (bank a Q) packet
    · intro q direct
      rw [sameHash]
      exact DirectGate.read att kept (bank a Q)
        (show DirectGate.Fixed (r.menu s.menu s.hash) from fit.fixed) direct
  exact posterior_active_of_eligible a Q I u payload owner baseMenu eligible active

theorem posterior_returned_of_keep_active
    (a : Adversary SignerLog.sub.sizes) (Q : ℕ) (I : Input legacy2752.sizes .sign)
    {coin : Draw} (u : Snapshot (domain a Q) coin) (payload : Payload)
    (owner : SignedRow.PointOwner) (baseMenu : Menu Supplier.Var)
    (words : ∀ k < total, u.reference (bank a Q) ((allSched 0).tp k (u.placed (bank a Q))) =
      u.placed (bank a Q) ((allSched 0).tp k (u.placed (bank a Q))))
    {trial : Trial Empty}
    (fit : (posteriorSourceWith a Q I u payload owner baseMenu).Fits (domain a Q) trial)
    {x : Paid} {d w : MachineState} (launch : Launch x d w) (arr : Arrived x.t x.h w)
    (sameKey : x.sk = trial.sk) (sameHash : x.h = trial.h)
    (active : (posteriorSourceWith a Q I u payload owner baseMenu).menu.active x.p)
    (mem : let f := rowDecisions a Q I u.posteriorOrdinary payload.1
           x.p ∈ keep f.leaf f.branch f.suffix f.top) :
    ∃ v t, ReturnedOffer x v t := by
  obtain ⟨⟨v,cut⟩,_⟩ := posterior_paid_of_keep a Q I u payload owner baseMenu words fit
    launch arr sameKey sameHash mem
  have packet := packet_eq_undo_of_trueReplies u (bank a Q) (u.reference (bank a Q)) words
  have obs := posterior_active_of_cut a Q I u payload owner baseMenu launch cut
    sameKey sameHash packet fit active
  exact returnedOffer_of_active_observation a Q _ fit
    (posteriorSourceWith_fixed a Q I u payload owner baseMenu) launch cut sameKey sameHash obs

#print axioms posterior_returned_of_keep_active
#print axioms returnedOffer_of_active_observation
#print axioms posterior_active_of_cut
end
end Uniform2752.Reader.Prep.Measure.Snapshot
