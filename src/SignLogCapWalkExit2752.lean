import SignLogCapWalkTicket2752
import SignHT0Return
import SignLogOwnerEnter2752
import SignLogOwnerBack2752
import SignLogCapWalkSteps2752
import SignLogCapWalkMiss2752
import SignLogOwnerBody2752
import SignLogOwnerResolve2752
import SignLogCapWalkFrame2752

namespace Alias29.U2752.LogCap.OwnerWalk
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree count)
open Signer.Scan.Stores.OwnerOffer.Callback (drawn status refusals Done)
def pad (s : MachineState) := (s.getMem 0x18f8).toNat
def draws (s : MachineState) (a : BitVec 256) : Nat := if drawn s a then 1 else 0
def offerCost (s : MachineState) (a : BitVec 256) := 150 + 65536 * draws s a
def credit (s : MachineState) := 206 * (count s).toNat + 65536 * (14 - pad s)

variable {l : Tree} {s t : MachineState} {a : BitVec 256}

theorem debit_positive (more : count s ≠ 0) : 0 < (count s).toNat := by
  by_contra bad
  apply more
  apply BitVec.eq_of_toNat_eq
  change _ = 0
  omega

theorem debit_terminal (more : count s ≠ 0) (small : pad s < 14) :
    offerCost s a + 56 ≤ credit s := by
  have := debit_positive more
  unfold offerCost draws credit
  split <;> omega

theorem pad_resume (out : Done l s t a) (no : status s a = 0) (small : pad s < 14) :
    pad t = pad s + draws s a ∧ pad t < 14 := by
  unfold pad at *
  rw [out.pad]
  by_cases yes : drawn s a
  · rw [status,if_pos yes] at no
    split at no
    · contradiction
    next fail =>
      rw [refusals,if_pos ⟨yes,fail⟩,draws,if_pos yes]
      split at no
      next lo =>
        refine ⟨?_,lo⟩
        rw [BitVec.toNat_add_of_lt (by rw [show (1 : Word).toNat = 1 from rfl]; omega)]
        rfl
      · contradiction
  · rw [refusals,if_neg (fun z => yes z.1),draws,if_neg yes]
    exact ⟨rfl,small⟩

theorem debit_resume (out : Done l s t a) (no : status s a = 0)
    (more : count s ≠ 0) (small : pad s < 14) :
    (count t).toNat + 1 = (count s).toNat ∧
    offerCost s a + 56 + credit t = credit s := by
  have eq : (count t).toNat + 1 = (count s).toNat := by
    have := debit_positive more
    rw [out.debit,BitVec.toNat_sub_of_le (show (1 : BitVec 32) ≤ count s from this),
      show (1 : BitVec 32).toNat = 1 from rfl]
    omega
  obtain ⟨nextPad,lo⟩ := pad_resume out no small
  refine ⟨eq,?_⟩
  unfold offerCost credit
  omega
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.OwnerOffer
open SignerLog (image)
open SignerLog.Scan
open OwnerPass
variable {l : Tree} {s t u : MachineState}

theorem submit_fixed (h : Hash) (pc : s.pc = l.base)
    (ctrl : s.getReg .x3 = 0x100000) (sp : s.getReg .x2 = 0x18d0)
    (more : count s ≠ 0) (pair : Pair (regs s)) :
    ∃ u, FixedSegment image h (fun v => u = v) s 1 39 ∧
      Answered l s u (h (query s)) := by
  obtain ⟨u,pre,pos,_,_,_,_,_⟩ := check pc ctrl
  obtain ⟨t,all,called⟩ := submit pc ctrl more pair
  have run := remove_unit (j := 20) pre all rfl
  obtain ⟨pkt,op⟩ := called.packet_run sp
  have first : Walk.ownerCheck (before l) 2 s.pc := by rw [pc]; cases l <;> decide +kernel
  have rest : Walk.ownerCheck (before l) 20 u.pc := by
    rw [pos,if_neg more]; cases l <;> decide +kernel
  have pack : Walk.ownerCheck (before l) 17 t.pc := by rw [called.pc]; cases l <;> decide +kernel
  have a := Walk.ownerSteps (before_old l) (before_new l) first pre le_rfl
  have b := Walk.ownerSteps (before_old l) (before_new l) rest run le_rfl
  have d := Walk.ownerSteps (before_old l) (before_new l) pack pkt le_rfl
  have atHash : (packet t).pc = 0x2130 := rfl
  have words : CodeAt image 0x20ec packetCode := (before_new l).2.1
  have hf : fetch image (packet t) = some (.base .ECALL) :=
    (CodeAt.fetch_at words 17 0x73 rfl _ atHash).trans rfl
  refine ⟨_,?_,called.answered _⟩
  have ask : FixedSegment image h (fun v => answer t (h (query s)) = v) (packet t)
      ((hashInput (packet t)).blocks + 0) 0 := by
    refine .hash hf op.mode op.valid (.next ?_)
    rw [op.input]
    rfl
  rw [op.input] at ask
  exact .steps ((a.trans b).trans d) ask
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.OwnerOffer
open SignerLog (image)
open SignerLog.Scan
open OwnerPass
open Signer.Scan.Stores.OwnerOffer.Callback (Done Returned Away)
variable {l : Tree} {s t u : MachineState} {a : BitVec 256}

def Outcome (l : Tree) (s t : MachineState) (a : BitVec 256) : Prop :=
  (Callback.Done l s t a ∧ Callback.status s a ≠ 4) ∨
  (Callback.status s a = 4 ∧ t.pc = l.link ∧ t.getReg .x10 = 0 ∧
    t.getReg .x2 = 0x18d0 ∧ ∀ x, Away x → x ≠ 0x2008 → t.getMem x = s.getMem x)

theorem epilogue (r : Returned l s u a) (link : s.getMem 0x100000 = l.link)
    (pair : Pair (regs s)) :
    ∃ t k, Steps image u k k t ∧ k ≤ 25 ∧ Outcome l s t a := by
  have choices : Callback.status s a = 0 ∨ Callback.status s a = 1 ∨
      Callback.status s a = 4 := by
    unfold Callback.status
    split_ifs <;> simp
  rcases or_assoc.mpr choices with ok|four
  · obtain ⟨v,k,moved,le,out⟩ := ordinary_return r link pair ok
    exact ⟨v,k,moved,le,.inl ⟨out,by rcases ok with x|x <;> rw [x] <;> decide⟩⟩
  · have ra := (r.frame 0x100000 (by unfold Away Signer.Scan.Stores.OwnerOffer.Outside; decide)).trans link
    obtain ⟨v,path,out⟩ := refused r.pc (r.result.trans four) ra
    refine ⟨v,17,path,by decide,.inr ⟨four,out.back,out.zero,out.stack.trans r.state,?_⟩⟩
    intro x hx _
    rw [MachineState.getMem,out.mem]
    exact r.frame x hx

theorem offer (h : Hash) (pc : s.pc = l.base) (ctrl : s.getReg .x3 = 0x100000)
    (sp : s.getReg .x2 = 0x18d0) (link : s.getMem 0x100000 = l.link)
    (more : count s ≠ 0) (pair : Pair (regs s)) (tab : Signer.OfferZero.Table s) :
    ∃ t, FixedSegment image h (fun v => t = v) s 1 (offerCost s (h (query s))) ∧
      Outcome l s t (h (query s)) := by
  obtain ⟨u,first,ans⟩ := submit_fixed h pc ctrl sp more pair
  obtain ⟨v,d,c,body,r,le,fast,_⟩ := Callback.Capped.after_hash ans sp tab
  obtain ⟨w,k,last,bound,out⟩ := epilogue r link pair
  have stop : FixedSegment image h (fun x => w = x) u 0 (c+k) :=
    .steps (o := 0) (body.trans last) (.next rfl)
  have route := first.bind (final := fun x => w = x) (b' := 0) (o' := c+k)
    (by rintro _ rfl; exact stop)
  refine ⟨w,route.weaken le_rfl ?_,out⟩
  unfold offerCost draws
  split
  · omega
  next no => have := fast no; omega
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree count)
open Signer.Scan.Attached.Route (height)
open SignerLog (image)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open OwnerStart (Retry Returned)
variable {l : Tree} {z tree s t : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : Nat} {p : Place} {a : Budget} {live : Live}

theorem Miss.returned (out : Miss l s t) (retry : Retry z tree h mark fs i j p s)
    (link : l.link = (height p).link) (stack : s.getReg .x2 = 0x18d0) :
    Returned z tree h mark fs i j p t := by
  refine .inr ⟨retry.move ?_,out.back.trans link,out.stack.trans stack,.inl out.zero⟩
  intro x _
  rw [MachineState.getMem,out.mem]
  rfl

theorem terminal {done : MachineState → Prop} {n : Nat}
    {k : Nat} (run : ShrincsGolfCandidate.M167_2832.Machine.Rv.Steps image s k n t)
    (pos : 0 < n) (le : n ≤ a.ordinary) (exit : done t) : Edge h done live a s := by
  apply Edge.step .plain n ⟨0,0,0,0⟩
  · exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,le⟩
  · simpa only [Budget.fuel,Budget.blocks,Ticket.fee,Nat.zero_add,Nat.mul_zero] using pos
  · exact .steps (o := 0) run (.next (.inl exit))

theorem miss_edge (retry : Retry z tree h mark fs i j p s)
    (link : l.link = (height p).link) (stack : s.getReg .x2 = 0x18d0)
    (ctrl : s.getReg .x3 = 0x100000) (ra : s.getMem 0x100000 = l.link)
    (pc : s.pc = l.pc 55) (room : 3 ≤ a.ordinary) :
    Edge h (Returned z tree h mark fs i j p) live a s := by
  obtain ⟨t,run,out⟩ := miss pc ctrl ra
  exact terminal run (by decide) room (out.returned retry link stack)

theorem empty_edge (retry : Retry z tree h mark fs i j p s)
    (link : l.link = (height p).link) (stack : s.getReg .x2 = 0x18d0)
    (ctrl : s.getReg .x3 = 0x100000) (ra : s.getMem 0x100000 = l.link)
    (pc : s.pc = l.base) (empty : count s = 0) (room : 5 ≤ a.ordinary) :
    Edge h (Returned z tree h mark fs i j p) live a s := by
  obtain ⟨t,run,out⟩ := empty_debit pc ctrl ra empty
  exact terminal run (by decide) room (out.returned retry link stack)
end

end Alias29.U2752.LogCap.OwnerWalk
