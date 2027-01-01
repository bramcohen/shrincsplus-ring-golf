import SignLogFirstScanSeed2752
import SignLogHT3Path2752
import SignLogPaid2752
import SignVisitData

/-! The failure-log signer from the second count return to the first
scan. Both cost statements and the live invariant refer to one state.
The LOG word lies between the bitmap regions, so track it separately. -/
namespace Alias29.U2752.SignerLog.Startup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open Alias29.U2752.Signer.Scan
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark)
open Scan (Live' legacy_initial logInv_nil)
open Log (LOG)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {s t tree u v entry : MachineState} {mark : Mark} {h : Hash}

theorem initial_count (input : ShrincsGolf.Input sub.sizes .sign) :
    (initialState sub .sign input).getMem LOG = 0 := by
  rw [legacy_initial]
  have base : dataBase (legacy2752.image .sign) = 0xff6000 := Signer.base_eq
  have len : (legacy2752.image .sign).data.length = 40960 := Signer.data_length
  exact initialState_sign_getMem_zero legacy2752 input LOG rfl rfl (by decide)
    (by rw [base]; decide) (by rw [base,len]; decide)

private theorem pre_seed (d : Counted entry mark s) (init : BeforeSeed entry entry)
    (r : Signer.Narrow.Done s t) :
    t.getReg .x2 = 0x18d0 ∧ BeforeSeed entry t ∧
      ∀ u, Seed.Ready entry h t u → FirstResume entry h mark u := by
  have mem (a : Word) (ha : StartupWord a) : t.getMem a = s.getMem a := by
    apply r.frame
    rcases ha with low|bitmap|high
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at low
      rcases low with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    · unfold Bitmap.Region at bitmap
      omega
    · omega
  have pre := (init.keep d.frame).keep mem
  refine ⟨(r.regs _ (by decide)).trans d.state,pre,?_⟩
  intro u ready
  obtain ⟨ix,paid⟩ := ready.counters pre.index pre.paid
  refine ⟨ready.pc,ready.state,ix,paid,ready.saved pre.limits,ready.bitmap pre.bitmap,
    ready.table pre.table,ready.tokens ?_⟩
  intro x
  rw [r.frame _ (by split <;> decide)]
  exact d.tokens x

structure FirstScan (s v : MachineState) (h : Hash) : Prop where
  ix : v.getReg .x25 = 0
  paid : v.getMem 0x18d8 = 0
  active : LogCap.Active (v.getReg .x25).toNat (v.getMem 0x18d8).toNat
  bound : v.getReg .x26 = LogCap.limit 0
  fixed : FixedSegment image h (Eq v) s 1 3651
  execute : ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + 3652) s) =
    (evalWithAnswerFn h (Riscv.execute image fuel v)).charge 3781 1

/-- Seven setup instructions and 398 passes of nine. The seed adds
19 instructions, one HASH and ten more. The reload adds 33. -/
theorem first (d : Counted entry mark s) (init : BeforeSeed entry entry)
    (blank : s.getMem LOG = 0) (h : Hash) :
    ∃ t v, Signer.Narrow.Done s t ∧
      (∀ x : Word, 0x10000 ≤ x.toNat → v.getMem x = t.getMem x) ∧
      FirstScan s v h ∧ Live' entry h mark (savedHistory entry h) (2^25) 26 ([],fun _ => 0) v := by
  obtain ⟨t,loop,row⟩ := narrow d.pc
  obtain ⟨state,pre,go⟩ := pre_seed (h := h) d init row
  have call := seed_call row.pc pre.same
  have ready := Seed.ready state pre.same h
  have resume := go _ ready
  have tail := (finish state (h (SaltWire.seed entry))).trans (reload resume)
  let u := Seed.done t (h (SaltWire.seed entry))
  let v := scanStart u
  have keep (x : Word) (hx : x.toNat < 4096 ∨ 4160 ≤ x.toNat) :
      v.getMem x = u.getMem x := resumed_mem u 0 x hx
  have high (x : Word) (hx : 0x10000 ≤ x.toNat) : v.getMem x = t.getMem x :=
    (keep x (by omega)).trans (ready.high x (by omega))
  have zero : v.getMem LOG = 0 :=
    (high LOG (by decide)).trans ((row.frame LOG (by decide)).trans blank)
  have live := reload_live resume
  have ix : v.getReg .x25 = 0 := live.ready.ix
  have paid : v.getMem 0x18d8 = 0 := (keep _ (by decide)).trans resume.paid
  have active : LogCap.Active (v.getReg .x25).toNat (v.getMem 0x18d8).toNat := by
    rw [ix,paid]
    decide
  refine ⟨t,v,row,high,⟨ix,paid,active,live.ready.limit,?_,?_⟩,live,logInv_nil zero⟩
  · refine .steps (o := 62) loop ((call.fixed h).bind (b' := 0) (o' := 43) ?_)
    rintro _ rfl
    exact .steps tail (.next rfl)
  · intro fuel
    have run := call.execute h (fuel + 43)
    change evalWithAnswerFn h _ =
      (evalWithAnswerFn h (Riscv.execute image (fuel + 43)
        (Seed.reply t (h (SaltWire.seed entry))))).charge _ _ at run
    rw [show fuel + 3652 = fuel + 43 + 1 + 19 + 3589 by omega,loop.execute,evalWithAnswerFn_map,
      run,tail.execute,evalWithAnswerFn_map,charge_charge,charge_charge]

/-- The relocated tree, both count tables and the payload are now
available at the same live scan as the empty history. -/
theorem with_data {input : ShrincsGolf.Input sub.sizes .sign}
    (choice : Chosen (initialState sub .sign input) mark tree)
    (counted : Counted (initialState sub .sign input) mark s)
    (counts : Signer.Counts.Done u s)
    (saved : ∀ i, 2 ≤ i → i < 824 →
      Signer.SaveTop.Saved (tree.setPC 0x1018) s (Signer.SaveTop.source tree) i)
    (keep : s.getMem LOG = (initialState sub .sign input).getMem LOG) (h : Hash) :
    let z := initialState sub .sign input
    ∃ v, FirstScan s v h ∧ Live' z h mark (VisitData.inv z h mark) (2^25) 26 ([],fun _ => 0) v := by
  have zero := keep.trans (initial_count input)
  rw [legacy_initial] at choice counted ⊢
  obtain ⟨t,v,row,mem,path,live⟩ := first counted (BeforeSeed.initial input) zero h
  exact ⟨v,path,live.1.add_memory (VisitData.of_rows choice counted counts saved row mem),live.2⟩

#print axioms initial_count
#print axioms first
#print axioms with_data
end Alias29.U2752.SignerLog.Startup
