import SignLogOfferCost2752
import SignRouteOfferLoop
namespace Alias29.U2752.SignerLog.Scan.Offers
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Attached (Layer resultPC)
open Attached.Route.LowerCall (parent link)
open Stores.UpperOffer (Tree Pair regs count code packetCode packet query answer Called Answered)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

open Uniform2752.Digest (Place)
open Attached.Route.LowerCall (Safe Preserved Environment Stop End Again slots kept)
open Stores.UpperOffer.Callback (Back Completed Decision)
variable {l : Layer} {s t u : MachineState} {h : Hash} {p : Place}


variable {v : MachineState} {k : Nat}

theorem return_cost (pc : s.pc = (parent l).pc 22)
    (path : Prefix image h (stop l) s t k) (tr : TracePrefix h (stop l) s t k [])
    (le : k ≤ 25) : ∃ c, Steps image s k c t ∧ c ≤ 61 := by
  obtain ⟨c,run⟩ := recover path tr
  refine ⟨c,run,?_⟩
  by_cases small : k < 13
  · have := max_cycles run
    omega
  obtain ⟨v,old,_⟩ := restored pc
  have ok : Walk.short (before l) 13 s.pc := by rw [pc]; cases l <;> decide +kernel
  have pre := (Walk.shorter l (before_old l) (before_new l) ok old le_rfl).1
  obtain ⟨d,tail,eq⟩ := subtract (k := k-13) pre run (by omega)
  have := max_cycles tail
  omega

theorem setup (pc : s.pc = (parent l).base) (ctrl : s.getReg .x3 = 0xb2000)
    (more : count s ≠ 0) (pair : Pair (regs s)) :
    ∃ t, Steps image s 22 22 t ∧ PathWindow.Quiet image (stop l) s t 22 ∧ Called (parent l) s t := by
  obtain ⟨u,pre,quiet,pos,_,_,_⟩ := test_budget pc ctrl
  obtain ⟨t,all,called⟩ := Stores.UpperOffer.submit pc ctrl more pair
  obtain ⟨c,run,cost⟩ := subtract (k := 20) pre all rfl
  have ok : Walk.short (before l) 20 u.pc := by rw [pos,if_neg more]; cases l <;> decide +kernel
  have first : Walk.short (before l) 2 s.pc := by rw [pc]; cases l <;> decide +kernel
  have a := (Walk.shorter l (before_old l) (before_new l) first pre le_rfl).1
  obtain ⟨b,q⟩ := Walk.shorter l (before_old l) (before_new l) ok run le_rfl
  exact ⟨t,(a.trans b).of_eq rfl cost.symm,combine quiet q,called⟩

theorem priced_enter (h : Hash) (pc : s.pc = (parent l).base) (ctrl : s.getReg .x3 = 0xb2000)
    (sp : s.getReg .x2 = 0x18d0) (more : count s ≠ 0) (pair : Pair (regs s)) :
    ∃ u, Prefix image h (stop l) s u 40 ∧ TracePrefix h (stop l) s u 40 [query (parent l) s] ∧
      FixedSegment image h (fun w => w = u) s 1 39 ∧
      Answered (parent l) s u (h (query (parent l) s)) := by
  obtain ⟨t,a,b,called⟩ := setup pc ctrl more pair
  obtain ⟨p,q⟩ := b.sound h
  obtain ⟨run,op⟩ := called.packet_run sp
  have ok : Walk.short (before l) 17 t.pc := by rw [called.pc]; cases l <;> decide +kernel
  obtain ⟨e,f⟩ := Walk.shorter l (before_old l) (before_new l) ok run le_rfl
  obtain ⟨r,d⟩ := f.sound h
  have code : CodeAt image (parent l).callback (packetCode (parent l)) :=
    (before_new l).2.2.1
  have atHash : (packet (parent l) t).pc = (parent l).callback + 68 := by cases l <;> rfl
  have go : ¬ stop l (packet (parent l) t) := by unfold stop; rw [atHash]; cases l <;> decide
  have fetchCall : fetch image (packet (parent l) t) = some (.base .ECALL) :=
    (CodeAt.fetch_at code 17 0x73 (by cases l <;> rfl) _ atHash).trans rfl
  have ask := Prefix.hash (h := h) go fetchCall op.mode op.valid
  have calls := TracePrefix.hash (h := h) go fetchCall op.mode op.valid
  rw [op.input] at ask calls
  refine ⟨_,(p.trans r).trans ask,(q.trans d).trans calls,?_,called.answered _⟩
  have hash : FixedSegment image h (fun w => w = writeHash (packet (parent l) t)
      (h (hashInput (packet (parent l) t)))) (packet (parent l) t)
      ((hashInput (packet (parent l) t)).blocks + 0) 0 :=
    .hash fetchCall op.mode op.valid (.next rfl)
  rw [op.input] at hash
  exact .steps (a.trans e) hash
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Attached (Layer resultPC)
open Attached.Route.LowerCall (parent link)
open Stores.UpperOffer (Tree Pair regs count code packetCode packet query answer Called Answered)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

open Uniform2752.Digest (Place)
open Attached.Route.LowerCall (Safe Preserved Environment Stop End Again slots kept)
open Stores.UpperOffer.Callback (Back Completed Decision)
variable {l : Layer} {s t u : MachineState} {h : Hash} {p : Place}


open Stores.UpperOffer.Callback (drawn)

def bonus (l : Layer) (h : Hash) (s : MachineState) : Nat :=
  if drawn (parent l) s (h (query (parent l) s)) then 65536 else 0

theorem free {k : Nat} (path : Prefix image h (stop l) s t k)
    (tr : TracePrefix h (stop l) s t k []) (le : k ≤ 5) :
    FixedSegment image h (fun w => w = t) s 0 (198 + bonus l h s) := by
  obtain ⟨c,run⟩ := recover path tr
  have := max_cycles run
  exact (FixedSegment.steps run (FixedSegment.next (post := fun w => w = t) rfl)).weaken
    le_rfl (by omega)

theorem priced (h : Hash) (env : Environment l s) (start : Stop p l s) :
    ∃ t k, Prefix image h (stop l) s t k ∧ TracePrefix h (stop l) s t k (offerCalls l s) ∧
      FixedSegment image h (fun w => w = t) s (offerCalls l s).length (198 + bonus l h s) ∧
      k ≤ 12244 ∧ (End p l s t ∨ (Again h l s t ∧ slots t + 1 = slots s)) := by
  rcases start.pc with short|pc
  · obtain ⟨t,r,c,back,zero,sp,mem⟩ := miss h short start.ctrl env.link
    have different : s.pc ≠ (parent l).base := by rw [short]; cases l <;> decide
    rw [offerCalls,if_neg (fun v => different v.1)]
    exact ⟨t,3,r,c,free r c (by decide),by decide,.inl (.miss env (back.trans (link l).symm) zero sp mem)⟩
  by_cases empty : count s = 0
  · obtain ⟨t,r,c,back,zero,sp,mem⟩ := exhausted h pc start.ctrl env.link empty
    rw [offerCalls,if_neg (fun v => v.2 empty)]
    exact ⟨t,5,r,c,free r c le_rfl,by decide,.inl (.miss env (back.trans (link l).symm) zero sp mem)⟩
  obtain ⟨u,p0,q0,entry,out⟩ := priced_enter h pc start.ctrl env.state empty (start.pair pc empty)
  obtain ⟨v,j,c,body,d,cap,missCost,_⟩ := OfferPath.afterAnswer l out env.state
    (allCounts.tables env.tab (parent l))
  obtain ⟨p1,q1⟩ := body.run.sound h
  obtain ⟨t,k,p2,q2,last,result⟩ := conclusion pc empty start env d
  obtain ⟨b,ret,small⟩ := return_cost d.back.pc p2 q2 last
  have steps := body.bound
  rw [offerCalls,if_pos ⟨pc,empty⟩]
  refine ⟨t,_,p0.trans (p1.trans p2),q0.trans (q1.trans q2),?_,by omega,result⟩
  have rest : FixedSegment image h (fun w => w = t) u 0 (c+b+0) :=
    .steps (body.steps.trans ret) (.next rfl)
  have whole := entry.bind (final := fun w => w = t) (b' := 0) (o' := c+b+0)
    (fun w e => by change w = u at e; subst w; exact rest)
  refine whole.weaken le_rfl ?_
  unfold bonus
  split
  · omega
  next bad =>
    have := missCost bad
    omega
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Attached (Layer resultPC)
open Attached.Route.LowerCall (parent link)
open Stores.UpperOffer (Tree Pair regs count code packetCode packet query answer Called Answered)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

open Uniform2752.Digest (Place)
open Attached.Route.LowerCall (Safe Preserved Environment Stop End Again slots kept)
open Stores.UpperOffer.Callback (Back Completed Decision)
variable {l : Layer} {s t u : MachineState} {h : Hash} {p : Place}


open Stores.UpperOffer.Callback (drawn)

open Attached.Route.LowerCall (Transfer)
open Stores.UpperOffer.Callback (status refusals)
open Uniform2752.CountScreen (layer)

def pad (s : MachineState) := (s.getMem 0x18f8).toNat

def reserve (s : MachineState) := (14 - pad s) * 65536

theorem last_bonus (small : pad s < 14) : bonus l h s ≤ reserve s := by
  unfold bonus reserve
  split <;> omega

theorem again_zero (a : Again h l s t) :
    status (parent l) s (h (query (parent l) s)) = 0 := by
  have src := a.next.src
  cases a.done.exit with
  | resume no _ _ => exact no
  | stop _ back => exact absurd (src.symm.trans back.2) (by decide)
  | last _ _ back => exact absurd (src.symm.trans back.2) (by decide)
  | veto _ _ back => exact absurd (src.symm.trans back.2) (by decide)
  | select _ _ back _ => exact absurd (src.symm.trans back.2) (by decide)

theorem again_bonus (a : Again h l s t) (small : pad s < 14) :
    pad t < 14 ∧ bonus l h s + reserve t = reserve s := by
  have zero := again_zero a
  have eq := a.done.pad
  unfold status at zero
  unfold refusals at eq
  unfold bonus reserve pad
  unfold pad at small
  split
  next yes =>
    rw [if_pos yes] at zero
    split at zero
    · contradiction
    next bad =>
      rw [if_pos ⟨yes,bad⟩] at eq
      rw [eq]
      split at zero
      next lt =>
        have inc : (s.getMem 0x18f8 + 1).toNat = (s.getMem 0x18f8).toNat + 1 := by
          rw [BitVec.toNat_add,show (1:Word).toNat = 1 from rfl,Nat.mod_eq_of_lt (by omega)]
        rw [inc] at lt ⊢
        omega
      · contradiction
  next no =>
    rw [if_neg (fun x => no x.1)] at eq
    rw [eq]
    exact ⟨small,Nat.zero_add _⟩

theorem again_slots (a : Again h l s t) : 0 < slots t := by
  apply Nat.pos_of_ne_zero
  intro eq
  exact a.more (BitVec.eq_of_toNat_eq eq)

theorem length_le : (offerCalls l s).length ≤ 1 := by
  unfold offerCalls
  split <;> simp
end
end Alias29.U2752.SignerLog.Scan.Offers
