import Alias29RingGuard
import Alias29StartReady
import Alias29PreWork
import Alias29HotRun

/-! Statement and proofs; built by the lead before landing.

The count tables and the first condition of the ring (`Conditions.first : ∀ u, P u → dp u 0`, Alias29RingGuard 26), for the 2,754 image,
where the pieces are: `Startup.tables` (Alias29StartTables 11), `Ring.dp` (Alias29RingMetadata 48), `Dp.dpA`, `Dp.htW`, `Dp.htV` (Alias29DpMath 52-56),
`Startup.Loaded` (Alias29StartReady 31-34), `Ring.held` and `Ring.guarded` (Alias29RingGuard 19-24).

* `dp_of_tables`: `tables t → dp t l` for **every** `l < 4`, not only 0 and 1. The arguments coincide: `Dp.dpA`, `Dp.htW` and `Dp.htV` depend only on the parity
  of `l` (the table at `65536` with width 43 and bound 396 for odd `l`, the one at `163840 = 0x28000` with width 54 and bound 435 for even `l`), so the
  parities 2 and 3 are the parities 0 and 1.
* `dp_after_loaded`: `dp` at any later state `u` of a run that leaves `65536 ≤ a < 262144` unchanged (`dp.keep`, Alias29RingMetadata 49), from a state `t`
  with `Loaded s t x y`; and the same for a frame `MemEqOutside rs` whose ranges avoid `[65536, 262144)` (`tablesKept_of_outside`).
* `held_dp`, `keep_with_dp`: `Ring.held` (the guard of `Conditions.keep`) already contains `65536 ≤ a < 393216`, so `dp` is carried across it, and a guard `P u := dp u 0 ∧ R u`
  has `keep` whenever `R` has it. So `Conditions.first` at the attempt follows once `dp u 0` is one conjunct of the guard and the guard holds at the entry state.
* What the hot block and `hs_pre0` have to preserve (statement of the requirement; the answer to whether their frames exclude the table range):
  - `hs_pre0`, `Pre.Prepared.mem` (PreWork 21): `MemEqOutside (Pre.ranges s) s t`, with `Pre.ranges s` the seven fixed ranges below `0x6728` and `ADDR_UB .. ADDR_UB + 152`
    (`ADDR_UB = 0x4900`), and `stk s 208`. **Yes**, they exclude `65536 ≤ a < 262144`, given that the stack pointer is at least `262144 + 208`
    (`Conditions.lower` gives `0xfcfb00 + 528 ≤ sp`): `pre_keeps_tables`, proved.
  - the hot block, `Hot.full` (HotRun 62): its postcondition `Hot.Priced n s` (`Settled`, ScanRun 65) records `track`, the cost, the count and the exit, and **no memory clause**,
    although each single hot step has `done s t` with `t.mem = s.mem` (Hot 15). So the frames of `Hot.full` as landed do **not** state that the table range is kept; the
    strengthened statement `HotKeepsTables` (fuel `29 + 119 n`, postcondition `Hot.Priced n s ∧ TablesKept s`) is what the hot block must supply. It is stated, not proved. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Dp (MemEqOutside)
open FieldTree

/-- The count-table range is kept. -/
def TablesKept (s t : MachineState) : Prop :=
  ∀ a : Word, 65536 ≤ a.toNat → a.toNat < 262144 → t.getMem a = s.getMem a

/-- **`dp` at every level from the two tables**, by parity. -/
theorem dp_of_tables {t : MachineState} (h : Startup.tables t) (l : Nat) (hl : l < 4) : dp t l := by
  unfold dp
  interval_cases l
  · exact h.2
  · exact h.1
  · exact h.2
  · exact h.1

theorem dp_all {t : MachineState} (h : Startup.tables t) :
    dp t 0 ∧ dp t 1 ∧ dp t 2 ∧ dp t 3 :=
  ⟨dp_of_tables h 0 (by omega), dp_of_tables h 1 (by omega), dp_of_tables h 2 (by omega), dp_of_tables h 3 (by omega)⟩

/-- `dp` carried across a run that keeps the table range. -/
theorem dp_carried {t u : MachineState} (l : Nat) (hl : l < 4) (d : dp t l) (g : TablesKept t u) : dp u l :=
  dp.keep hl d g

theorem dp_after_loaded {s t u : MachineState} {x y : Startup.Node} (h : Startup.Loaded s t x y) (g : TablesKept t u) (l : Nat) (hl : l < 4) :
    dp u l :=
  dp_carried l hl (dp_of_tables h.dp l hl) g

theorem tablesKept_of_outside {t u : MachineState} (rs : List (Nat × Nat)) (g : MemEqOutside rs t u)
    (hr : ∀ rng ∈ rs, rng.2 ≤ 65536 ∨ 262144 ≤ rng.1) : TablesKept t u := by
  intro a ha hb
  refine g a (fun rng hm => ?_)
  rcases hr rng hm with h1 | h1 <;> omega

/-- The guard of `Conditions.keep` contains the table range. -/
theorem held_tables {u v : MachineState} (h : held u v) : TablesKept u v := by
  intro a ha hb
  exact h.2 a (Or.inr (Or.inl ⟨ha, by omega⟩))

theorem held_dp {u v : MachineState} (h : held u v) (l : Nat) (hl : l < 4) (d : dp u l) : dp v l :=
  dp.keep hl d (held_tables h)

/-- A guard with `dp u 0` as one conjunct keeps it. -/
theorem keep_with_dp {R : Loop.Guard} (hR : ∀ u v, R u → held u v → R v) :
    ∀ u v, (dp u 0 ∧ R u) → held u v → (dp v 0 ∧ R v) :=
  fun u v hu h => ⟨held_dp h 0 (by omega) hu.1, hR u v hu.2 h⟩

/-- The first condition from a guard that has `dp u 0` as a conjunct. -/
theorem first_of_conj {R : Loop.Guard} : ∀ u, (dp u 0 ∧ R u) → dp u 0 := fun _ h => h.1

/-- `hs_pre0` keeps the table range: its frame `Pre.ranges s` lies outside `65536 ≤ a < 262144` when the stack is above it. -/
theorem pre_keeps_tables {s t : MachineState} {pos lf : Nat} {y : List Nat × Node} {c : ExecCost}
    (p : Pre.Prepared s pos lf t y c) (hsp : 262144 + 208 ≤ (s.getReg .x2).toNat) : TablesKept s t := by
  intro a ha hb
  refine p.mem a ?_
  intro rng hr
  simp only [Pre.ranges, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> simp only [Pre.ADDR_UB, stk] <;> omega

/-- **Required of the hot block** (statement only): `Hot.full` with the table range kept. `ideal` is the scan program of `Hot.full`,
`priced` is `Hot.Priced n s`; `Hot.full` proves the first conjunct, and the second is what it does not state. -/
def HotKeepsTables {α : Type} (n : Nat) (s : MachineState) (ideal : OracleComp HashSpec α)
    (priced : MachineState → α → ExecCost → Prop) : Prop :=
  SimRun Sign.image s ideal (29 + 119 * n) (fun t o c => priced t o c ∧ TablesKept s t)

#print axioms dp_of_tables
#print axioms dp_all
#print axioms dp_after_loaded
#print axioms held_dp
#print axioms keep_with_dp
#print axioms pre_keeps_tables

end Alias29.Images.Ring
