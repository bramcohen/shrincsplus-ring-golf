import Uniform2752TablesAtAttempt

/-! Statement and proofs; built by the lead before landing.

The conditions of the ring (`Ring.Conditions seed P`, Alias29RingGuard 26) for the 2,754 image, and the first concrete guard of the signing loop.

The five fields, quoted:
* `input : ∀ u, P u → Pre.Inputs seed u`, with `Pre.Inputs seed u := SkSeedInMem u seed ∧ StackMS u 320 ∧ (u.getReg .x2).toNat ≤ RO_MS` (PreInput 70);
* `upper : ∀ u, P u → (u.getReg .x2).toNat ≤ 16736256`;
* `lower : ∀ u, P u → 0xfcfb00 + 528 ≤ (u.getReg .x2).toNat`;
* `first : ∀ u, P u → dp u 0` (proved at the entry state in Uniform2752TablesAtAttempt and Uniform2752HotKeepsTables);
* `keep : ∀ u v, P u → held u v → P v`, with `held u v := v.x2 = u.x2 ∧ ∀ a, guarded a → v.getMem a = u.getMem a` and
  `guarded a := a < 4096 ∨ 65536 ≤ a < 393216 ∨ 0xde0000 ≤ a < 0xfcfb00` (RingGuard 19-24).

What on main gives each at the entry state: nothing but the entry state of the signer itself gives `input`, `upper` and `lower`, since they are facts about the stack
pointer and the two seed words, which `Startup.setup` does not change: `Loaded s t x y` has `t.x2 = s.x2` (`Loaded.sp`) and `same s t` (`Loaded.frame`: every word
outside `[4992, 5040)` and `[65536, 262144)` is unchanged, which includes the words `0x10` and `0x18` of the seed). `first` is `dp` from the tables of `Loaded`.
None of `input`, `upper`, `lower` concerns the message words, the counters or the code region; those belong to later states, not to `Conditions`.

* `P2754 seed`: the guard, the conjunction `dp u 0 ∧ Pre.Inputs seed u ∧ sp ≤ 16736256 ∧ 0xfcfb00 + 528 ≤ sp`.
* `conditions_2754`: `Conditions seed (P2754 seed)`, **unconditional**: the first four fields are projections, and `keep` holds because every conjunct is a fact about `x2`
  (`held` keeps it), about the words `0x10` and `0x18` (below `4096`, so guarded), or about `dp`, whose table range lies in the guarded `[65536, 393216)` (`held_dp`).
* `SignEntry seed s`: the **named missing facts**, about the state `s` where the signer starts (pc 4140 in `Startup.setup`): the seed words, the stack facts of
  `Pre.Inputs`, and the two bounds on `sp`. Nothing on main states them for the caller's call into the signer.
* `P2754_of_loaded`: `SignEntry seed s → Loaded s t x y → P2754 seed t`: the guard holds after the start-up run. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open FieldTree

/-- The guard of the signing loop. -/
def P2754 (seed : BitVec 128) : Loop.Guard := fun u =>
  dp u 0 ∧ Pre.Inputs seed u ∧ (u.getReg .x2).toNat ≤ 16736256 ∧ 0xfcfb00 + 528 ≤ (u.getReg .x2).toNat

/-- The facts about the state where the signer starts. -/
def SignEntry (seed : BitVec 128) (s : MachineState) : Prop :=
  Pre.Inputs seed s ∧ (s.getReg .x2).toNat ≤ 16736256 ∧ 0xfcfb00 + 528 ≤ (s.getReg .x2).toNat

theorem inputs_parts {seed : BitVec 128} {u : MachineState} (h : Pre.Inputs seed u) :
    SkSeedInMem u seed ∧ FieldTree.Sr.StackMS u 320 ∧ (u.getReg .x2).toNat ≤ Pre.RO_MS := h

theorem inputs_of_parts {seed : BitVec 128} {u : MachineState} (a : SkSeedInMem u seed)
    (b : FieldTree.Sr.StackMS u 320) (c : (u.getReg .x2).toNat ≤ Pre.RO_MS) : Pre.Inputs seed u := by
  unfold Pre.Inputs
  exact ⟨a, b, c⟩

theorem seed_held {seed : BitVec 128} {u v : MachineState} (h : held u v) (d : SkSeedInMem u seed) :
    SkSeedInMem v seed :=
  ⟨(h.2 0x10#64 (Or.inl (by decide))).trans d.1, (h.2 0x18#64 (Or.inl (by decide))).trans d.2⟩

theorem keep_2754 (seed : BitVec 128) : ∀ u v, P2754 seed u → held u v → P2754 seed v := by
  intro u v hu hv
  obtain ⟨hd, hi, up, lo⟩ := hu
  obtain ⟨sd, st, sr⟩ := inputs_parts hi
  have e : v.getReg .x2 = u.getReg .x2 := hv.1
  refine ⟨held_dp hv 0 (by omega) hd, inputs_of_parts (seed_held hv sd) ?_ ?_, ?_, ?_⟩
  · unfold FieldTree.Sr.StackMS at st ⊢
    rw [e]
    exact st
  · rw [e]
    exact sr
  · rw [e]
    exact up
  · rw [e]
    exact lo

/-- **The conditions of the ring hold for the guard `P2754`.** -/
theorem conditions_2754 (seed : BitVec 128) : Conditions seed (P2754 seed) where
  input := fun _ h => h.2.1
  upper := fun _ h => h.2.2.1
  lower := fun _ h => h.2.2.2
  first := fun _ h => h.1
  keep := keep_2754 seed

/-- **The guard holds after the start-up run**, from the facts at the signer's entry state. -/
theorem P2754_of_loaded {seed : BitVec 128} {s t : MachineState} {x y : Startup.Node}
    (e : SignEntry seed s) (L : Startup.Loaded s t x y) : P2754 seed t := by
  obtain ⟨hi, up, lo⟩ := e
  obtain ⟨sd, st, sr⟩ := inputs_parts hi
  have r : t.getReg .x2 = s.getReg .x2 := L.sp
  refine ⟨dp_of_tables L.dp 0 (by omega), inputs_of_parts ?_ ?_ ?_, ?_, ?_⟩
  · exact ⟨(L.frame 0x10#64 (Or.inl (by decide)) (Or.inl (by decide))).trans sd.1,
      (L.frame 0x18#64 (Or.inl (by decide)) (Or.inl (by decide))).trans sd.2⟩
  · unfold FieldTree.Sr.StackMS at st ⊢
    rw [r]
    exact st
  · rw [r]
    exact sr
  · rw [r]
    exact up
  · rw [r]
    exact lo

#print axioms keep_2754
#print axioms conditions_2754
#print axioms P2754_of_loaded

end Alias29.Images.Ring
