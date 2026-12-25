import Uniform2752TablesAtAttempt

/-! Statement and proofs; built by the lead before landing.

`Ring.HotKeepsTables` (Uniform2752TablesAtAttempt), proved for `Hot.full` without editing any landed file, and the composite to the entry state of the attempt.

The assembly of `Hot.full` (HotRun 62): `setup` steps to a ready state, then `selectedRun` (HotSelect 79) from `scanner` (Scanner 113), which maps `observe` over
`again` (ScanRun 70), the loop of single hot steps. The postcondition `Settled` records `track` but no memory, though each step has `done (response s a) t`, so
`t.mem = (response s a).mem`, and `responseFrame` (HotFrame 10) says that the response differs from `s` only below `4192`.

* `frame_next`: for every answer `a`, `Hot.Frame s (next s a)` (the registers `track` and every word at `4192` or above are those of `s`), by `success` and `responseFrame` (as in `same`, Scanner 49),
  and trivially when `s` is not ready (`next s a = s`).
* `loop_frame`: `PathInv (Frame s) (loop n s)`, by induction on `n`, `PathInv.bind` and `Frame` composing.
* `again_frame`, `scanner'`, `selectedRun'`: the landed statements with the clause `Frame s t` added, each from the landed one by `SimRun.inv` or `conseq`
  (no landed proof is re-run or edited).
* `full_keeps`: **`Ring.HotKeepsTables`** for the scan of `Hot.full`: fuel `29 + 119 n`, postcondition `Hot.Priced n s ∧ TablesKept s`; the table range `65536 ≤ a < 262144`
  lies above `4192`, and the boot result `boot.res.toState s` keeps all words from `4192` (`preload_mem`).
* `dp_at_entry`: the composite. From `Loaded s t x z` (the tables are in place at `t`), a hot block that keeps the table range from `t` to `u` (`full_keeps` gives it for the
  scan from `t`), and `Pre.Prepared u pos lf v y c` (`hs_pre0`), `dp v 0`, hence `dp v l` for `l < 4` by `Ring.dp_of_tables` and `dp_carried`. The only remaining hypothesis is the
  stack room `262144 + 208 ≤ sp` at `u` (used by `Ring.pre_keeps_tables`); it follows from `Conditions.lower` (`0xfcfb00 + 528 ≤ sp`) with `sp` unchanged along the hot block (`track` has `x2`).
  A guard `P u := dp u 0 ∧ R u` then gives `Conditions.first` at the attempt, and `Ring.keep_with_dp` its `keep`. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
namespace Alias29.Images.Hot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795
noncomputable section

theorem frame_trans {s t u : MachineState} (h1 : Frame s t) (h2 : Frame t u) : Frame s u :=
  ⟨h2.1.trans h1.1, fun x hx => (h2.2 x hx).trans (h1.2 x hx)⟩

theorem frame_next (s : MachineState) (a : BitVec 256) : Frame s (next s a) := by
  by_cases hr : Ready s
  · have d := success hr a
    have hm : (next s a).mem = (response s a).mem := d.2.1
    refine ⟨d.1.trans (responseFrame s a).1, ?_⟩
    intro x hx
    change (next s a).mem x = _
    rw [hm]
    exact (responseFrame s a).2 x hx
  · have e : next s a = s := by
      unfold next
      rw [dif_neg hr]
    rw [e]
    exact ⟨rfl, fun _ _ => rfl⟩

theorem loop_frame : ∀ (n : Nat) (s : MachineState), PathInv (Frame s) (loop n s)
  | 0, s => by
    rw [loop]
    exact (⟨rfl, fun _ _ => rfl⟩ : Frame s s)
  | n+1, s => by
    rw [loop]
    refine PathInv.bind (P := fun _ => True) ((Out.all _).mono fun _ _ => trivial) ?_
    intro a _
    change PathInv (Frame s) (if (next s a).pc = Sign.PC_hot_entry then loop n (next s a) else pure (next s a))
    by_cases hp : (next s a).pc = Sign.PC_hot_entry
    · rw [if_pos hp]
      exact (loop_frame n (next s a)).mono fun u hu => frame_trans (frame_next s a) hu
    · rw [if_neg hp]
      exact frame_next s a

theorem again_frame (n : Nat) (s : MachineState) (hr : Ready s) (pos : 0 < n)
    (endAt : (s.getReg .x18).toNat + n = (s.getReg .x19).toNat) :
    SimRun Sign.image s (loop n s) (119*n) (fun t u c => (t = u ∧ Settled n s t c) ∧ Frame s u) :=
  (again n s hr pos endAt).inv (loop_frame n s)

theorem scanner' (n : Nat) (s : MachineState) (hr : Ready s) (hh : Header s) (pos : 0 < n)
    (he : (s.getReg .x18).toNat+n = (s.getReg .x19).toNat) :
    SimRun Sign.image s (scan (message s) (picks s) n (s.getReg .x18)) (119*n)
      (fun t o c => (Settled n s t c ∧ o = observe t) ∧ Frame s t) := by
  rw [←same n s hr hh he]
  refine (SimRun.map observe (again_frame n s hr pos he)).conseq le_rfl ?_
  rintro _ _ _ ⟨_, ⟨⟨rfl, h⟩, hf⟩, rfl⟩ _
  exact ⟨⟨h, rfl⟩, hf⟩

theorem selectedRun' (n : Nat) (s : MachineState) (f : Filter)
    (hr : Ready s) (hh : Header s) (hc : Consts s) (ht : Table s) (hm : Matches s f)
    (pos : 0 < n) (he : (s.getReg .x18).toNat+n = (s.getReg .x19).toNat) :
    ShrincsGolfCandidate.S2795.Machine.Base.SimRun Sign.image s
      (scan (message s) (fun a => f.pick (answer a)) n (s.getReg .x18)) (119*n)
      (fun t o c => (Settled n s t c ∧ o = observe t) ∧ Frame s t) := by
  have h := scanner' n s hr hh pos he
  rw [show picks s = (fun a => f.pick (answer a)) from funext (select hr hc ht hm)] at h
  exact h

/-- **`Hot.full` keeps the count tables.** -/
theorem full_keeps (n : Nat) (s : MachineState) (f : Filter) (hp : s.pc = initPC)
    (ht : Table s) (hc : At s 16775792 ro) (hm : Matches s f) (pos : 0 < n)
    (he : (s.getReg .x18).toNat+n = (s.getReg .x19).toNat) :
    Ring.HotKeepsTables n s (scan (stream s) (fun a => f.pick (answer a)) n (s.getReg .x18)) (Priced n s) := by
  obtain ⟨pre, ready⟩ := setup s hp
  have run := selectedRun' n _ f ready (setup_header s) (preload_constants hc)
    (preload_table ht) (preload_filter hm) pos he
  rw [preload_stream] at run
  unfold Ring.HotKeepsTables
  refine (SimRun.steps_then pre run).conseq le_rfl ?_
  rintro t o c ⟨d, ⟨⟨hd, ho⟩, hfr⟩, _, heq⟩ _
  refine ⟨⟨d, hd, ho, heq⟩, ?_⟩
  intro a ha hb
  exact (hfr.2 a (by omega)).trans (preload_mem s a (by omega))

/-- **`dp` at the entry state of the attempt**: the tables of `Loaded`, a hot block that keeps the table range, and `hs_pre0`'s frame, with the stack room as the one remaining hypothesis. -/
theorem dp_at_entry {s t u v : MachineState} {x z : Startup.Node} {pos lf : Nat} {y c}
    (L : Startup.Loaded s t x z) (hot : Ring.TablesKept t u)
    (p : FieldTree.Pre.Prepared u pos lf v y c) (hsp : 262144 + 208 ≤ (u.getReg .x2).toNat) (l : Nat) (hl : l < 4) :
    Ring.dp v l :=
  Ring.dp_carried l hl (Ring.dp_carried l hl (Ring.dp_of_tables L.dp l hl) hot) (Ring.pre_keeps_tables p hsp)

#print axioms frame_next
#print axioms loop_frame
#print axioms full_keeps
#print axioms dp_at_entry

end
end Alias29.Images.Hot
