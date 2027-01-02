import SignLogOfferPrice2752
import Uniform2752NonceRecur
import SignLogRowRegions2752

/-! Exact raw request lists for the physical lower offer entry.
See docs/reduction/SharedPaidOfferTrace2752.md. -/

namespace Alias29.U2752.SignerLog.Scan.Offers
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (message)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Wire (unpackWord query_word)
open Alias29.U2752.KeygenPath (selfRunUntil)
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.Signer.Scan.Attached.Route.LowerCall (parent)
open Alias29.U2752.Signer.Scan.Stores.UpperOffer (Tree Pair regs count words query Answered)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix observe)
open Uniform2752.Asked (calls calls_pure)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce (stoppedQueries)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

/-- A stopped prefix that used all of its fuel also splits the raw call list. -/
theorem raw_calls_of_stopped_prefix {h : Hash} {cut : MachineState → Prop}
    {s t : MachineState} {n : ℕ} {qs : List Query}
    (path : Prefix image h cut s t n) (trace : TracePrefix h cut s t n qs)
    (fuel : ℕ) :
    calls h (execute image (fuel + n) s) = qs ++ calls h (execute image fuel t) := by
  have timing := path 0
  rw [Nat.zero_add] at timing
  let e := evalWithAnswerFn h (selfRunUntil image cut n s)
  change (e.1, e.2.steps) = (t, n + 0) at timing
  have atEnd : e.1 = t := congrArg Prod.fst timing
  have steps : e.2.steps = n := by simpa only [Nat.add_zero] using congrArg Prod.snd timing
  have list := trace 0
  rw [Nat.zero_add, selfRunUntil, calls_pure, List.append_nil] at list
  have raw := stoppedQueries image h cut s n (fuel + n) (Nat.le_add_left _ _)
  change calls h (execute image (fuel + n) s) =
    calls h (selfRunUntil image cut n s) ++ calls h (execute image (fuel + n - e.2.steps) e.1) at raw
  simpa only [list, atEnd, steps, Nat.add_sub_cancel] using raw

/-- The low bit of the installed offer header is zero at every parent. -/
theorem offer_query_off_message (entry s : MachineState) (b : Tree) :
    query b s ∉ Set.range (message entry) := by
  rintro ⟨sa, eq⟩
  have tag := Uniform2752.GiveUp.LogRows.message_tag entry sa
  rw [eq] at tag
  have word : unpackWord (query b s).2 0 = 3 := BitVec.eq_of_toNat_eq tag
  unfold query at word
  rw [query_word 1 (by decide) _ (show 0 < 8 * 1 by decide)] at word
  change ((s.getMem b.offset <<< (12 : ℕ)) ||| b.tag) = 3 at word
  have low := congrArg (fun w : BitVec 64 => w.getLsbD 0) word
  have tagBit : b.tag.getLsbD 0 = false := by cases b <;> decide
  have shifted : (s.getMem b.offset <<< (12 : ℕ)).getLsbD 0 = false := by
    simp [BitVec.getLsbD_shiftLeft]
  simp only [BitVec.getLsbD_or, shifted, tagBit, Bool.or_false] at low
  exact Bool.false_ne_true low

/-- The live paid offer entry adds one physical request, with its exact packet. -/
theorem priced_enter_raw_calls (h : Hash) {l : Layer} {s : MachineState}
    (pc : s.pc = (parent l).base) (ctrl : s.getReg .x3 = 0xb2000)
    (sp : s.getReg .x2 = 0x18d0) (more : count s ≠ 0) (pair : Pair (regs s)) :
    ∃ u, Answered (parent l) s u (h (query (parent l) s)) ∧
      FixedSegment image h (fun w => w = u) s 1 39 ∧
      ∀ fuel, calls h (execute image (fuel + 40) s) =
        query (parent l) s :: calls h (execute image fuel u) := by
  obtain ⟨u, path, trace, fixed, answered⟩ := priced_enter h pc ctrl sp more pair
  exact ⟨u, answered, fixed, raw_calls_of_stopped_prefix path trace⟩

#print axioms raw_calls_of_stopped_prefix
#print axioms offer_query_off_message
#print axioms priced_enter_raw_calls

end Alias29.U2752.SignerLog.Scan.Offers
