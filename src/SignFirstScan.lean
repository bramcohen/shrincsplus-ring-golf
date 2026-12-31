import SignHistoryPath
import SignLookupTable
import SignEntry2752
import SignHistoryRetry
import SignSeed2752
import SignNarrow2752

/-! Entry to the very first scan, before any retry. The resume routine
also runs here, with two zero counters and the start of the tape. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece count)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Packet Place)
open Uniform2754.Calls.Digest (Stage)
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 850000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {entry s t u : MachineState} {h : Hash} {mark : Mark}

/-- The counters, history, constants, message and two low secret words
read after building the tree and counting tables. The two new token
words are outputs of that work and do not have to be preserved. -/
def StartupWord (a : Word) : Prop :=
  a ∈ [0,8,48,56,64,72,0x18d0,0x18d8] ∨ Bitmap.Region a ∨ 0xff6000 ≤ a.toNat

structure BeforeSeed (entry s : MachineState) : Prop where
  same : ∀ p ∈ [0,8,48,56,64,72], s.getMem p = entry.getMem p
  index : s.getMem 0x18d0 = 0
  paid : s.getMem 0x18d8 = 0
  limits : Coordinates.Limits s
  bitmap : Bitmap.inv [] (Bitmap.mem s)
  table : Alias29.Images.Hot.Table s

theorem BeforeSeed.initial (input : ShrincsGolf.Input legacy2752.sizes .sign) :
    let z := initialState legacy2752 .sign input
    BeforeSeed z z := by
  have base : dataBase (legacy2752.image .sign) = 0xff6000 := base_eq
  have len : (legacy2752.image .sign).data.length = 40960 := data_length
  refine ⟨fun _ _ => rfl, ?_, ?_, Coordinates.initial input, Bitmap.initial input, initial_table input⟩
  all_goals
    exact initialState_sign_getMem_zero legacy2752 input _ rfl rfl (by decide)
      (by rw [base]; decide) (by rw [base, len]; decide)

theorem BeforeSeed.keep (d : BeforeSeed entry s)
    (mem : ∀ p, StartupWord p → t.getMem p = s.getMem p) : BeforeSeed entry t := by
  refine ⟨?_, (mem _ (.inl (by decide))).trans d.index, (mem _ (.inl (by decide))).trans d.paid,
    d.limits.preserve (fun a ha => mem a (.inr (.inr (by omega)))),
    Bitmap.preserve d.bitmap (fun a ha => mem a (.inr (.inl ha))), ?_⟩
  · intro p hp
    exact (mem p (.inl (List.mem_append_left [0x18d0,0x18d8] hp))).trans (d.same p hp)
  · intro i hi
    refine Eq.trans ?_ (d.table i hi)
    unfold MachineState.getWord32
    rw [mem _ (.inr (.inr ?_))]
    rw [alignToDword_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16736256+4*i < 2^64)]
    omega

/-- Only facts about the input to resume. In particular, none of the
header, constants in registers or live tape facts are hypotheses. -/
structure FirstResume (entry : MachineState) (h : Hash) (mark : Mark) (s : MachineState) : Prop where
  pc : s.pc = 0x11cc
  state : s.getReg .x2 = 0x18d0
  index : s.getMem 0x18d0 = 0
  paid : s.getMem 0x18d8 = 0
  saved : Saved entry h s
  bitmap : Bitmap.inv [] (Bitmap.mem s)
  table : Alias29.Images.Hot.Table s
  tokens : ∀ x : Packet, (s.getMem (if x.1.2.2.2.val < 256 then 5000 else 4992)).toNat = (mark x).val

theorem FirstResume.run (d : FirstResume entry h mark s) :
    Steps image s 28 28 (tested (resumed s) 0) ∧
    Live entry h mark (savedHistory entry h) (2^25) 26 ([],fun _ => 0) (tested (resumed s) 0) := by
  have init : ResumeData entry h mark (savedHistory entry h) (2^25) 26 ([],fun _ => 0) s := by
    refine ⟨rfl, ?_, d.saved.message, d.saved.lo, d.saved.hi, d.table, d.tokens,
      fun _ eq => ⟨s,d.saved,d.bitmap,eq⟩⟩
    intro j hj
    omega
  exact ⟨resume_steps d.pc d.state (by decide) d.index,
    init.live d.state (fun _ => rfl) (by rw [d.paid]; decide) d.index (by decide) (by decide)⟩

theorem FirstResume.piece (d : FirstResume entry h mark s) :
    Piece image h (Live entry h mark (savedHistory entry h) (2^25) 26 ([],fun _ => 0)) s 0 :=
  ⟨_,.steps d.run.1 (.next d.run.2)⟩

/-- Obligations at the return from the second counting-table call. -/
structure Counted (entry : MachineState) (mark : Mark) (s : MachineState) : Prop where
  pc : s.pc = 0x1114
  state : s.getReg .x2 = 0x18d0
  frame : ∀ p, StartupWord p → s.getMem p = entry.getMem p
  tokens : ∀ x : Packet, (s.getMem (if x.1.2.2.2.val < 256 then 5000 else 4992)).toNat = (mark x).val

private theorem narrow_frame (d : Narrow.Done s t) (a : Word) (w : StartupWord a) :
    t.getMem a = s.getMem a := by
  apply d.frame
  rcases w with w | hist | hi
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at w
    rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · unfold Bitmap.Region at hist
    omega
  · omega

private theorem Counted.seed (d : Counted entry mark s) (initial : BeforeSeed entry entry)
    (done : Narrow.Done s t) :
    t.getReg .x2 = 0x18d0 ∧ BeforeSeed entry t ∧
      ∀ u, Seed.Ready entry h t u → FirstResume entry h mark u := by
  have pre := (initial.keep d.frame).keep (narrow_frame done)
  refine ⟨(done.regs _ (by decide)).trans d.state,pre,?_⟩
  intro u ready
  obtain ⟨ix,paid⟩ := ready.counters pre.index pre.paid
  refine ⟨ready.pc,ready.state,ix,paid,ready.saved pre.limits,ready.bitmap pre.bitmap,
    ready.table pre.table,ready.tokens ?_⟩
  intro x
  rw [done.frame _ (by split <;> decide)]
  exact d.tokens x

/-- The seed block and resume preserve the two ordinary tables and
the computed narrow row. Retain the intermediate state for that row. -/
theorem Counted.first_of_rows {post : MachineState → Prop}
    (d : Counted entry mark s) (initial : BeforeSeed entry entry) (h : Hash)
    (finishRows : ∀ t v, Narrow.Done s t →
      (∀ a : Word, 0x10000 ≤ a.toNat → v.getMem a = t.getMem a) →
      Live entry h mark (savedHistory entry h) (2^25) 26 ([],fun _ => 0) v → post v) :
    FixedSegment image h post s 1 3646 := by
  obtain ⟨t,r,done⟩ := Narrow.run d.pc
  obtain ⟨state,pre,finish⟩ := d.seed (h := h) initial done
  refine .steps (o := 57) r ((Seed.fixed done.pc state pre.same h).bind (b' := 0) (o' := 28) ?_)
  intro u ready
  have resume := finish _ ready
  refine .steps resume.run.1 (.next (finishRows t _ done ?_ resume.run.2))
  intro a ha
  rw [resumed_mem _ _ _ (by omega),ready.high a (by omega)]

/-- Fixed-segment form with a continuation that may also use
the original memory at and above the HT0 workspace. -/
theorem Counted.first_of_high {post : MachineState → Prop}
    (d : Counted entry mark s) (initial : BeforeSeed entry entry) (h : Hash)
    (finishHigh : ∀ v, (∀ a : Word, 0x28000 ≤ a.toNat → v.getMem a = s.getMem a) →
      Live entry h mark (savedHistory entry h) (2^25) 26 ([],fun _ => 0) v → post v) :
    FixedSegment image h post s 1 3646 := by
  apply d.first_of_rows initial h
  intro t v done frame live
  exact finishHigh v (fun a ha => (frame a (by omega)).trans (done.frame a (by omega))) live

/-- At most one compression from the second counting-table return
through all 398 row updates, the seed query, its two stores and the
first header reload. The counting tables themselves are not read by
the scan and their mathematical contents are not needed here. -/
theorem Counted.first (d : Counted entry mark s) (initial : BeforeSeed entry entry) (h : Hash) :
    FixedSegment image h (Live entry h mark (savedHistory entry h) (2^25) 26 ([],fun _ => 0))
      s 1 3646 := by
  exact d.first_of_high initial h (fun _ _ live => live)

#print axioms Counted.first_of_rows
#print axioms Counted.first_of_high

/-- Retain the computed row and the subsequent frame at the first
scan, with the full interpreter charge. -/
theorem Counted.execute_rows (d : Counted entry mark s) (initial : BeforeSeed entry entry) (h : Hash) :
    ∃ t v, Narrow.Done s t ∧ (∀ a : Word, 0x10000 ≤ a.toNat → v.getMem a = t.getMem a) ∧
    Live entry h mark (savedHistory entry h) (2^25) 26 ([],fun _ => 0) v ∧
    ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + 3647) s) =
      (evalWithAnswerFn h (Riscv.execute image fuel v)).charge 3776 1 := by
  obtain ⟨t,r,done⟩ := Narrow.run d.pc
  obtain ⟨state,pre,finish⟩ := d.seed (h := h) initial done
  have ready := Seed.ready state pre.same h
  have resume := finish _ ready
  refine ⟨t,_,done,?_,resume.run.2,fun fuel => ?_⟩
  · intro a ha
    rw [resumed_mem _ _ _ (by omega),ready.high a (by omega)]
  rw [show fuel + 3647 = fuel + 28 + 30 + 3589 by omega,r.execute,evalWithAnswerFn_map,
    Seed.execute done.pc state pre.same h, resume.run.1.execute,evalWithAnswerFn_map,
    charge_charge,charge_charge]

/-- The narrowed row, seed and header writes stay below the HT0
count table. Retain this frame along with the interpreter cost. -/
theorem Counted.execute_high (d : Counted entry mark s) (initial : BeforeSeed entry entry) (h : Hash) :
    ∃ v, (∀ a : Word, 0x28000 ≤ a.toNat → v.getMem a = s.getMem a) ∧
    Live entry h mark (savedHistory entry h) (2^25) 26 ([],fun _ => 0) v ∧
    ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + 3647) s) =
      (evalWithAnswerFn h (Riscv.execute image fuel v)).charge 3776 1 := by
  obtain ⟨t,v,done,frame,live,cost⟩ := d.execute_rows initial h
  exact ⟨v,fun a ha => (frame a (by omega)).trans (done.frame a (by omega)),live,cost⟩

/-- Exact interpreter cost of the same interval, with arbitrary fuel
left at scan entry. The one HASH contributes 130 of the 3,776 cycles. -/
theorem Counted.execute (d : Counted entry mark s) (initial : BeforeSeed entry entry) (h : Hash) :
    ∃ v, Live entry h mark (savedHistory entry h) (2^25) 26 ([],fun _ => 0) v ∧
    ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + 3647) s) =
      (evalWithAnswerFn h (Riscv.execute image fuel v)).charge 3776 1 := by
  obtain ⟨v,_,live,cost⟩ := d.execute_high initial h
  exact ⟨v,live,cost⟩

#print axioms Counted.execute_rows
#print axioms Counted.execute_high
#print axioms Counted.first
#print axioms Counted.execute

/-- The only setup compressions needed beyond the tree are the one
seed block. On a successful tree return the caller still has to copy
the retained nodes, extract the two tokens and build the count tables.
The first scan and all its skipped answers are included here. -/
theorem Counted.cost {Out : Type} {T : Tariff}
    {visit : SaltWire.Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out)}
    {top : MachineState → Prop} {blocks : Nat}
    (sk : SecretKey) (m : Message) (h : Hash) (fee : T.skip = 1)
    (tree : ∀ u, Entry.Invocation sk m (initialState legacy2752 .sign (sk,m)) u →
      Piece image h (fun t => t.pc = 0x1010 ∧ (t.getReg .x10 ≠ 0 → top t)) u blocks)
    (save : ∀ t : MachineState, t.pc = 0x1010 → t.getReg .x10 ≠ 0 → top t →
      Piece image h (Counted (initialState legacy2752 .sign (sk,m)) mark) (t.setPC 0x1018) 0)
    (fits : blocks + 1 ≤ T.setup)
    (paid : let z := initialState legacy2752 .sign (sk,m)
            PaidOnly z h mark (savedHistory z h) (bridge2 T mark visit m z (SaltWire.hide z h))) :
    let z := initialState legacy2752 .sign (sk,m)
    (evalWithAnswerFn h (legacy2752.run .sign (sk,m))).compressions ≤
      count z h (2^25) 26 (bridge2 T mark visit m z (SaltWire.hide z h)) := by
  apply PaidOnly.cost sk m h fee (records_saved _ _) _ paid
  have front := Entry.startup sk m tree save (budget := blocks) (by omega)
  obtain ⟨_,run⟩ := front.bind (c := 1)
    (fun _ d => ⟨_, d.first (BeforeSeed.initial (sk,m)) h⟩)
  exact ⟨_,run.weaken fits le_rfl⟩

#print axioms Counted.cost
end Alias29.U2752.Signer.Scan
