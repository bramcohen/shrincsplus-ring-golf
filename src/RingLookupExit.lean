import RingLookup

/-! Compose the reference spill and lookup blocks around a supplied
table-building simulation. Stop at the return to PC 5060 and account
separately for the caller branch, as in Pre.Remaining. -/

namespace Alias29.Images.Ring.Exit.Lookup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv AttemptFrame
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {A : Type} {im : Image} {pc : Word} {s v a w u t : MachineState}
  {f : Labels A} {p cap fuel : Nat} {xs : List A} {off : BitVec 21}

theorem Result.index (h : Result pc f p xs w u) (input : Input f p xs w) :
    xs[((u.getReg .x10).toNat - p) / 16]? = answer f xs := by
  have bound := input.room
  unfold MEMORY_BYTES at bound
  have le : xs.findIdx (agree f) ≤ xs.length := List.findIdx_le_length
  rw [h.ptr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), answer,
    List.find?_eq_getElem?_findIdx]
  congr 1
  omega

theorem cost_le (f : Labels A) (xs : List A) : cost f xs ≤ 7 * xs.length + 1 := by
  have le : xs.findIdx (agree f) ≤ xs.length := List.findIdx_le_length
  by_cases stop : xs.length ≤ xs.findIdx (agree f)
  · rw [cost, answer, List.find?_eq_getElem?_findIdx, List.getElem?_eq_none stop, if_neg (by simp)]
    omega
  · unfold cost
    split <;> omega

/-- Entry facts from the caller, before allocating the spill frame. -/
structure Entry (s v : MachineState) : Prop where
  stack : s.getReg .x2 = sp
  ptr : v.getReg .x2 = sp
  pre : Outside preWrites s v
  ra : v.getReg .x1 = 5060
  live : ∀ q ∈ regs, v.getReg q = s.getReg q

/-- The branch displacement is fixed by the reference caller. The
hypertree call displacement is checked against a supplied code word. -/
def Dispatch (im : Image) (off : BitVec 21) :=
  ∃ word, CodeAt im 5060 [0x06080c63, word] ∧
    decodeInstruction word = some (.base (.JAL .x1 off))

/-- The intermediate computation must preserve the live memory and
spills, present the table and set the two input registers. -/
structure Ready (im : Image) (a : MachineState) (f : Labels A) (p : Nat)
    (w : MachineState) (xs : List A) : Prop where
  frame : Around a w
  stack : w.getReg .x2 = base sp
  input : Input f p xs w
  code : CodeAt im w.pc (scanWords ++ restoreWords)

/-- The pointer at reload selects the row returned by the ideal
lookup. The caller's steps after PC 5060 are a separate witness. -/
structure Returned (im : Image) (off : BitVec 21) (s w : MachineState) (f : Labels A)
    (xs : List A) (p : Nat) (t : MachineState) : Prop where
  lookup : ∃ u, Steps im w (1 + cost f xs) (1 + cost f xs) u ∧
    xs[((u.getReg .x10).toNat - p) / 16]? = answer f xs ∧ Steps im u 16 16 t
  pc : t.pc = 5060
  flag : t.getReg .x16 = status (answer f xs)
  same : Same s t
  branch : ∃ z, Steps im t (charge (answer f xs)) (charge (answer f xs)) z ∧
    z.mem = w.mem ∧ Same s z ∧ Target off z (answer f xs)

theorem Pushed.finish (pushed : Pushed im v a) (entry : Entry s v)
    (caller : Dispatch im off) (ready : Ready im a f p w xs) :
    ∃ t, Returned im off s w f xs p t := by
  have saved : Kept s a ∧ Saved sp a a := by
    refine through217 entry.pre entry.ptr ?_ (fun _ _ => rfl)
    intro z hz
    apply pushed.frame
    have h := hz (stack (v.getReg .x2)) (by simp)
    rw [entry.ptr] at h
    exact h
  have frame := ready.frame.extend saved
  have start : CodeAt im w.pc scanWords := by
    have code := CodeAt.sub ready.code 0 9 (by decide)
    rw [show w.pc + BitVec.ofNat 64 (4 * 0) = w.pc from BitVec.add_zero _] at code
    exact code
  obtain ⟨u, run, done⟩ := scan start ready.input
  have rest : CodeAt im u.pc restoreWords := by
    rw [done.pos]
    exact CodeAt.sub ready.code 9 16 (by decide)
  have keep : Kept s u ∧ Saved sp a u :=
    ⟨fun z hz => (congrFun done.mem z).trans (frame.1 z hz),
      fun i => (congrFun done.mem _).trans (frame.2 i)⟩
  have reload := pushed.reload (done.stack.trans ready.stack) rest
  obtain ⟨word, code, jal⟩ := caller
  have branch : At im 5060 (.BEQ .x16 .x0 120) := fun t pos => (code.fetch t pos).trans rfl
  have call : At im 5064 (.JAL .x1 off) := fun t pos => (code.tail.fetch t pos).trans jal
  obtain ⟨t, z, loads, pos, flag, same, path, mem, held, dst⟩ :=
    reload.exit keep entry.stack entry.ra entry.live (answer f xs) off done.flag
      branch (fun _ _ => call)
  exact ⟨t, ⟨u, run, done.index ready.input, loads⟩, pos, flag, same,
    z, path, mem.trans done.mem, held, dst⟩

theorem Returned.steps (h : Returned im off s w f xs p t) :
    Steps im w (17 + cost f xs) (17 + cost f xs) t := by
  obtain ⟨_, scan, _, loads⟩ := h.lookup
  exact (scan.trans loads).of_eq (by omega) (by omega)

/-- The table computation may make HASH calls. Save and restore charge
only ordinary cycles. The maximum added through PC 5060 is 33 plus
seven per row. Retain the actual row-dependent charge on each path. -/
theorem simulate {tables : OracleComp HashSpec (List A)}
    {post : MachineState → List A → ExecCost → Prop}
    (code : CodeAt im v.pc saveWords) (entry : Entry s v) (caller : Dispatch im off)
    (body : ∀ a, Pushed im v a → SimRun im a tables fuel (fun w xs d =>
      post w xs d ∧ xs.length ≤ cap ∧ Ready im a f p w xs)) :
    SimRun im v (answer f <$> tables) (15 + fuel + (18 + 7*cap)) (fun t out c =>
      ∃ w xs d, post w xs d ∧ xs.length ≤ cap ∧ d.steps ≤ fuel ∧ out = answer f xs ∧
        Returned im off s w f xs p t ∧ c = d.add ⟨32 + cost f xs, 32 + cost f xs, 0, 0⟩) := by
  obtain ⟨a, pushed⟩ := push code entry.ptr
  refine SimRun.then_steps_var (SimRun.map (answer f)
    (SimRun.steps_then pushed.steps (body a pushed))) ?_
  rintro w out d ⟨xs, ⟨e, ⟨post', len, ready⟩, le, rfl⟩, rfl⟩ _
  obtain ⟨t, returned⟩ := pushed.finish entry caller ready
  refine ⟨_, _, t, ?_, returned.steps, w, xs, e, post', len, le, rfl, returned, ?_⟩
  · have := cost_le f xs
    omega
  · simp only [ExecCost.add, Nat.zero_add, Nat.add_zero]
    congr 1 <;> omega

#print axioms Pushed.finish
#print axioms simulate
end Alias29.Images.Ring.Exit.Lookup
