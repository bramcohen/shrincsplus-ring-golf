import SignLogOfferCost2752


/-! See docs/reduction/SignLogOfferCost2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.Offers
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Attached (Layer resultPC)
open Attached.Route.LowerCall (parent link)
open Stores.UpperOffer (Tree Pair regs count code packetCode packet query answer Called Answered
  count_packet)
open Alias29.U2752.Issued (QueryAt)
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

/-- At the HASH instruction the offer has already consumed one slot. -/
theorem priced_enter_ecall (pc : s.pc = (parent l).base) (ctrl : s.getReg .x3 = 0xb2000)
    (sp : s.getReg .x2 = 0x18d0) (pos : 0 < slots s) (pair : Pair (regs s)) :
    ∃ u, Steps image s 39 39 u ∧ QueryAt image (query (parent l) s) u ∧
      slots u + 1 = slots s := by
  have more : count s ≠ 0 := by
    intro zero
    unfold slots at pos
    rw [zero] at pos
    exact absurd pos (by decide)
  obtain ⟨t,pre,_,called⟩ := setup pc ctrl more pair
  obtain ⟨pack,asked⟩ := called.packet_run sp
  refine ⟨_,pre.trans pack,asked,?_⟩
  unfold slots at pos ⊢
  rw [count_packet,called.debit,BitVec.toNat_sub_of_le (show (1 : BitVec 32) ≤ count s from pos),
    show (1 : BitVec 32).toNat = 1 from rfl]
  omega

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

end Alias29.U2752.SignerLog.Scan.Offers
