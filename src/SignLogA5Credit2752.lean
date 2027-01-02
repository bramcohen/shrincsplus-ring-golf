import SignLogA5Offers2752
import SignLogOwnerSelection2752
import SignLogA5Budget2752

namespace Alias29.U2752.LogCap.OwnerPass
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Stores.OwnerOffer (Tree query miss_return Outside)
open Stores.OwnerOffer.Callback (Done status Away Back drawn)
open SignerLog (image)
open SignerLog.Scan
open TargetStages.Issue (ownerStop)
open TargetStages.Retry.A5 (OfferAt good goodTrans Dry drySteps countFrame highFrame)
open Uniform2752.Digest (Place)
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

theorem Ready.listedTotal (ready : Ready l s) (loc : OfferAt p s) (h : Hash) :
    ∃ t j, _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.Listed p h s t j [query s] ∧ j ≤ 12265 ∧
      (¬ drawn s (h (query s)) → j ≤ 138) ∧
      offerFrame s t ∧ t.getReg .x2 = 0x18d0 ∧ response l s t (h (query s)) := by
  obtain ⟨v,i,path,bound,cheap,r⟩ := ready.goodBody loc h
  have choices : status s (h (query s)) = 0 ∨ status s (h (query s)) = 1 ∨
      status s (h (query s)) = 4 := by
    unfold status
    split_ifs <;> simp
  rcases or_assoc.mpr choices with ordinary|four
  · obtain ⟨t,j,last,cost,done⟩ := ordinary_return r ready.link ready.pair ordinary
    have pre := stopped_return h last done
    obtain ⟨_,steps⟩ := last
    exact ⟨t,_,path.trans (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.Listed.empty pre (drySteps pre steps).2),
      by omega,fun no => by have := cheap no; omega,done.frame,done.base,.inr ⟨ordinary,done⟩⟩
  have link := (r.frame 0x100000 (by unfold Away Outside; decide)).trans ready.link
  obtain ⟨t,tail,back,stack,mem⟩ := dryRefused h r.pc (r.result.trans four) link
  refine ⟨t,_,path.trans (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain.Listed.empty tail.1 tail.2),
    by omega,fun no => by have := cheap no; omega,?_,stack.trans r.state,.inl ⟨four,back⟩⟩
  intro q away _
  exact (show t.getMem q = v.getMem q by rw [MachineState.getMem,mem]; rfl).trans (r.frame q away)

theorem Ready.goodTotal (ready : Ready l s) (loc : OfferAt p s) (h : Hash) :
    ∃ t j, good h ownerStop (.leaf p) s t j ∧ j ≤ 12265 ∧
      (¬ drawn s (h (query s)) → j ≤ 138) ∧
      offerFrame s t ∧ t.getReg .x2 = 0x18d0 ∧ response l s t (h (query s)) := by
  obtain ⟨t,j,path,rest⟩ := ready.listedTotal loc h
  exact ⟨t,j,path.goodPath,rest⟩

#print axioms Ready.listedTotal
#print axioms Ready.goodTotal
end

section
open Stores.OwnerOffer (Tree query count OfferCells)
open Stores.OwnerOffer.Callback (status drawn Done Back Veto Resume)
open SignerLog.Scan (RetryCut)
open Uniform2752.Digest (Place)
open scoped Classical
variable {l : Tree} {s t u v : MachineState} {h : Hash} {p : Place} {a : BitVec 256}

structure OfferAgreement (s u : MachineState) : Prop where
  same : query u = query s
  target : u.getMem 0x18f0 = s.getMem 0x18f0
  pad : u.getMem 0x18f8 = s.getMem 0x18f8
  number : count u = count s
  veto : Veto u ↔ Veto s

theorem agreementOfCells {k : Fin 4} {r : ℕ}
    (f : OfferCells s u) (c : PathWire.OwnerCells k r s u)
    (pad : u.getMem 0x18f8 = s.getMem 0x18f8) (number : count u = count s) :
    OfferAgreement s u := ⟨f.query_eq c,f.target,pad,number,f.veto⟩

theorem OfferAgreement.statusEq (agree : OfferAgreement s u) (h : Hash) :
    status u (h (query u)) = status s (h (query s)) := by
  rw [agree.same]
  have eq : drawn u (h (query s)) ↔ drawn s (h (query s)) := by
    unfold drawn
    rw [agree.target]
  simp only [status,eq,agree.pad]

def branches (l : Tree) (s t : MachineState) (a : BitVec 256) : Prop :=
  if status s a = 1 ∧ ¬ Veto s then Stores.OwnerOffer.Callback.Done l s t a ∧ t.getReg .x10 = 1
  else if status s a = 0 ∧ count s - 1 ≠ 0 then Stores.OwnerOffer.Callback.Done l s t a ∧ Resume l s t ∧ status s a = 0
  else Stores.OwnerOffer.Callback.Back l t 0

theorem response.casesAt (r : response l s t a) : branches l s t a := by
  unfold branches
  rcases r with ⟨four,back⟩ | ⟨ord,done⟩
  · rw [if_neg (fun x => absurd (four.symm.trans x.1) (by decide)),
      if_neg (fun x => absurd (four.symm.trans x.1) (by decide))]
    exact back
  cases done.exit with
  | stop four _ =>
    rcases ord with z|z <;> exact absurd (four.symm.trans z) (by decide)
  | last zero empty back =>
    rw [if_neg (fun x => absurd (zero.symm.trans x.1) (by decide)),
      if_neg (fun x => x.2 empty)]
    exact back
  | resume zero more go =>
    rw [if_neg (fun x => absurd (zero.symm.trans x.1) (by decide)),if_pos ⟨zero,more⟩]
    exact ⟨done,go,zero⟩
  | veto yes bad back =>
    rw [if_neg (fun x => x.2 bad),if_neg (fun x => absurd (yes.symm.trans x.1) (by decide))]
    exact back
  | select yes ok back _ =>
    rw [if_pos ⟨yes,ok⟩]
    exact ⟨done,back.2⟩

theorem retryOfBack (back : Stores.OwnerOffer.Callback.Back l t 0) : RetryCut t .owner 49 := by
  cases l with
  | four => exact .zero .owner4 back.1 back.2
  | five => exact .zero .owner5 back.1 back.2
  | six => exact .zero .owner6 back.1 back.2

theorem OfferAgreement.paired (agree : OfferAgreement s u)
    (first : response l s t (h (query s))) (second : response l u v (h (query u))) :
    (RetryCut t .owner 49 ∧ RetryCut v .owner 49) ∨
    (Stores.OwnerOffer.Callback.Done l s t (h (query s)) ∧ Stores.OwnerOffer.Callback.Done l u v (h (query u)) ∧
      ((t.getReg .x10 = 1 ∧ v.getReg .x10 = 1) ∨ (Resume l s t ∧ Resume l u v ∧ status s (h (query s)) = 0))) := by
  have x := first.casesAt
  have y := second.casesAt
  unfold branches at x y
  simp only [agree.statusEq h,agree.veto,agree.number] at y
  by_cases yes : status s (h (query s)) = 1 ∧ ¬ Veto s
  · rw [if_pos yes] at x y
    exact .inr ⟨x.1,y.1,.inl ⟨x.2,y.2⟩⟩
  rw [if_neg yes] at x y
  by_cases again : status s (h (query s)) = 0 ∧ count s - 1 ≠ 0
  · rw [if_pos again] at x y
    exact .inr ⟨x.1,y.1,.inr ⟨x.2.1,y.2.1,x.2.2⟩⟩
  rw [if_neg again] at x y
  exact .inl ⟨retryOfBack x,retryOfBack y⟩
end

section
open Stores.OwnerOffer (Tree query count)
open Stores.OwnerOffer.Callback (status drawn Done decoded refusals)
open Uniform2752.CountScreen (layer)
def credit (s : MachineState) : ℕ := 138 * slots s + 12127 * (14 - pad s)

variable {s t u v : MachineState} {l : Tree} {a : BitVec 256} {h : Hash} {j : ℕ}

theorem creditBound (lim : slots s ≤ 1150000) : credit s ≤ 158869778 := by
  unfold credit
  omega

theorem Ready.positive (ready : Ready l s) : 1 ≤ slots s := by
  by_contra bad
  apply ready.more
  apply BitVec.eq_of_toNat_eq
  change (count s).toNat = 0
  unfold slots at bad
  omega

theorem Ready.reserve (ready : Ready l s) (small : pad s < 14) : 12265 ≤ credit s := by
  have := ready.positive
  unfold credit
  omega

theorem Ready.spent (ready : Ready l s) (done : Stores.OwnerOffer.Callback.Done l s t a) :
    slots t + 1 = slots s := by
  have one := ready.positive
  unfold slots at one ⊢
  rw [done.debit,BitVec.toNat_sub_of_le (show (1 : BitVec 32) ≤ count s from one),
    show (1 : BitVec 32).toNat = 1 from rfl]
  omega

theorem creditResume (ready : Ready l s) (done : Stores.OwnerOffer.Callback.Done l s t a)
    (zero : status s a = 0) (small : pad s < 14)
    (total : j ≤ 12265) (cheap : ¬ drawn s a → j ≤ 138) :
    j + credit t ≤ credit s ∧ slots t + 1 = slots s ∧ pad t < 14 := by
  have step := ready.spent done
  unfold credit
  by_cases hit : drawn s a
  · have bad : ¬ (layer 0).Screened (decoded a) := by
      intro yes
      rw [status,if_pos hit,if_pos yes] at zero
      exact absurd zero (by decide)
    rw [status,if_pos hit,if_neg bad] at zero
    have lim : (s.getMem 0x18f8 + 1).toNat < 14 := by
      by_contra large
      rw [if_neg large] at zero
      exact absurd zero (by decide)
    have changePad : pad t = pad s + 1 ∧ pad t < 14 := by
      unfold pad at small ⊢
      rw [done.pad,refusals,if_pos ⟨hit,bad⟩]
      refine ⟨?_,lim⟩
      rw [BitVec.toNat_add,show (1 : Word).toNat = 1 from rfl,Nat.mod_eq_of_lt (by omega)]
    omega
  · have same : pad t = pad s := by
      unfold pad
      rw [done.pad,refusals,if_neg (fun x => hit x.1)]
    have := cheap hit
    omega

theorem OfferAgreement.after (agree : OfferAgreement s u)
    (first : Stores.OwnerOffer.Callback.Done l s t (h (query s))) (second : Stores.OwnerOffer.Callback.Done l u v (h (query u))) :
    count v = count t ∧ v.getMem 0x18f8 = t.getMem 0x18f8 := by
  have eq : drawn u (h (query s)) ↔ drawn s (h (query s)) := by
    unfold drawn
    rw [agree.target]
  refine ⟨by rw [second.debit,first.debit,agree.number],?_⟩
  rw [second.pad,first.pad,agree.same]
  simp only [refusals,eq,agree.pad]
end

#print axioms OfferAgreement.after
end Alias29.U2752.LogCap.OwnerPass
