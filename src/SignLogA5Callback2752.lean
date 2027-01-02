import SignLogA5Offers2752

/-! All exits of the capped owner callback. See SignLogA5Offers2752.md. -/
namespace Alias29.U2752.LogCap.OwnerPass
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.OwnerOffer (Tree query count miss_return Outside)
open Stores.OwnerOffer.Callback (Done status Away Back drawn)
open SignerLog (image)
open SignerLog.Scan
open TargetStages.Issue (Prefix ownerStop)
open TargetStages.Retry.A5 (OfferAt GoodBlocks good Dry drySteps countFrame highFrame)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

variable {l : Tree} {s t : MachineState} {h : Hash} {p : Place}

def offerFrame (s t : MachineState) : Prop :=
  ∀ q, Away q → q ≠ 0x2008 → t.getMem q = s.getMem q

def ownerRegion (q : Word) : Prop :=
  q.toNat < 0x18f8 ∨ (0x1900 ≤ q.toNat ∧ q.toNat < 0x1928) ∨
      (0x10000 ≤ q.toNat ∧ q.toNat < 0x40000) ∨
      (0x48000 ≤ q.toNat ∧ q.toNat < 0x80000) ∨ 0x800000 ≤ q.toNat

def regionFrame (s t : MachineState) : Prop :=
  ∀ q, ownerRegion q → t.getMem q = s.getMem q

theorem offerFrame.region (fr : offerFrame s t) : regionFrame s t := by
  intro q range
  unfold ownerRegion at range
  refine fr q ⟨by unfold Outside; omega,by omega,by omega,?_⟩ ?_ <;>
    rintro rfl <;> exact absurd range (by decide)

theorem offerFrame.low (fr : offerFrame s t) : Attached.Route.OwnerInputs s t :=
  fun q hq => fr.region q (by unfold ownerRegion; omega)

theorem offerFrame.high (fr : offerFrame s t) : highFrame s t :=
  fun q hq => fr.region q (by unfold ownerRegion; omega)

theorem offerFrame.counts (fr : offerFrame s t) : countFrame s t :=
  fun q hq => fr.region q (by unfold ownerRegion; have := hq.bounds; omega)

theorem regionFrame.lower (fr : regionFrame s t) : LowerFrame s t := by
  apply LowerFrame.of_full
  intro q hq
  apply fr
  unfold ownerRegion
  rcases hq with (low|high)|bitmap|extra|counter|fields
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at low
    rcases low with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · omega
  · unfold Bitmap.Region at bitmap
    omega
  · rcases extra with (saved|seed|pack)|⟨i,hi,rfl⟩
    · unfold SavedPath.region at saved
      omega
    · rcases seed with rfl|rfl <;> decide
    · have := pack.bounds
      omega
    · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
  · simp only [Attached.Route.Counter,List.mem_cons,List.not_mem_nil,or_false] at counter
    rcases counter with rfl|rfl|rfl|rfl|rfl <;> decide
  · rcases fields with data|data|rfl
    · omega
    · omega
    · decide

theorem offerFrame.lower (fr : offerFrame s t) : LowerFrame s t := fr.region.lower

theorem dryRefused (h : Hash) (pc : s.pc = l.pc 22)
    (four : s.getReg .x10 = 4) (ra : s.getMem 0x100000 = l.link) :
    ∃ t, Dry h s t 17 ∧ Stores.OwnerOffer.Callback.Back l t 0 ∧ t.getReg .x2 = s.getReg .x2 ∧ t.mem = s.mem := by
  obtain ⟨u,_,pre,pos,zero,_,f⟩ := restored pc
  let v := u.setPC (l.pc 55)
  have step : ordinaryStep u (.base (.BEQ .x9 .x0 80)) = some v := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,if_true,pos,
      zero.mpr four,show u.getReg .x0 = 0 from rfl,beq_self_eq_true]
    unfold v
    cases l <;> rfl
  have atMiss : v.pc = l.pc 55 := rfl
  obtain ⟨t,run,back,flag,sp,_,mem⟩ := miss_return atMiss f.ctrl (f.ra ra)
  have ok : Walk.ownerCheck (suffix l) 3 v.pc := by rw [atMiss]; cases l <;> decide +kernel
  have tail := Walk.ownerSteps (suffix_old l) (suffix_new l) ok run le_rfl
  have last : Steps image u 4 4 t := .step (branch_new pos) step tail
  have runAll := pre.trans last
  have prefixRun := TargetStages.Issue.OwnerExit.stopped h runAll
    (by rw [back]; cases l <;> decide)
  exact ⟨t,drySteps prefixRun runAll,⟨back,flag⟩,sp.trans f.state,mem.trans f.mem⟩

def response (l : Tree) (s t : MachineState) (a : BitVec 256) : Prop :=
  (status s a = 4 ∧ Stores.OwnerOffer.Callback.Back l t 0) ∨
  ((status s a = 0 ∨ status s a = 1) ∧ Done l s t a)

theorem Ready.goodTotalBlocks (ready : Ready l s) (loc : OfferAt p s) (h : Hash) :
    ∃ t j, GoodBlocks h ownerStop (.leaf p) s t j 1 ∧ j ≤ 12265 ∧
      (¬ drawn s (h (query s)) → j ≤ 138) ∧
      slots t + 1 = slots s ∧ offerFrame s t ∧ t.getReg .x2 = 0x18d0 ∧ response l s t (h (query s)) := by
  have spend {u : MachineState} (debit : count u = count s - 1) : slots u + 1 = slots s := by
    have pos : 1 ≤ (count s).toNat :=
      Nat.pos_of_ne_zero (fun e => ready.more (BitVec.eq_of_toNat_eq e))
    unfold slots
    rw [debit,BitVec.toNat_sub_of_le (show (1 : BitVec 32) ≤ count s from pos),
      show (1 : BitVec 32).toNat = 1 from rfl]
    omega
  obtain ⟨v,i,path,bound,cheap,r⟩ := ready.goodBody loc h
  have choices : status s (h (query s)) = 0 ∨ status s (h (query s)) = 1 ∨
      status s (h (query s)) = 4 := by
    unfold status
    split_ifs <;> simp
  rcases or_assoc.mpr choices with ordinary|four
  · obtain ⟨t,j,last,cost,done⟩ := ordinary_return r ready.link ready.pair ordinary
    have pre := stopped_return h last done
    obtain ⟨_,steps⟩ := last
    exact ⟨t,_,path.trans (GoodBlocks.dry pre (drySteps pre steps).2),
      by omega,fun no => by have := cheap no; omega,spend done.debit,done.frame,done.base,.inr ⟨ordinary,done⟩⟩
  have link := (r.frame 0x100000 (by unfold Away Outside; decide)).trans ready.link
  obtain ⟨t,tail,back,stack,mem⟩ := dryRefused h r.pc (r.result.trans four) link
  have sameCount : count t = count v := by
    unfold count MachineState.getWord32 MachineState.getMem
    rw [mem]
  refine ⟨t,_,path.trans (GoodBlocks.dry tail.1 tail.2),
    by omega,fun no => by have := cheap no; omega,spend (sameCount.trans r.debit),
    ?_,stack.trans r.state,.inl ⟨four,back⟩⟩
  intro q away _
  exact (show t.getMem q = v.getMem q by rw [MachineState.getMem,mem]; rfl).trans (r.frame q away)

theorem Ready.goodTotal (ready : Ready l s) (loc : OfferAt p s) (h : Hash) :
    ∃ t j, good h ownerStop (.leaf p) s t j ∧ j ≤ 12265 ∧
      (¬ drawn s (h (query s)) → j ≤ 138) ∧
      offerFrame s t ∧ t.getReg .x2 = 0x18d0 ∧ response l s t (h (query s)) := by
  obtain ⟨t,j,path,bound,cheap,_,rest⟩ := ready.goodTotalBlocks loc h
  exact ⟨t,j,path.good,bound,cheap,rest⟩

#print axioms offerFrame.region
#print axioms regionFrame.lower
#print axioms offerFrame.low
#print axioms offerFrame.high
#print axioms offerFrame.counts
#print axioms offerFrame.lower
#print axioms dryRefused
#print axioms Ready.goodTotalBlocks
#print axioms Ready.goodTotal
end Alias29.U2752.LogCap.OwnerPass
