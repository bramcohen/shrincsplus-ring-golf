# Supplying the unconditional keygen prefix at 2752 bytes

Proposed Lean terms against `e81e339092`, pending elaboration. The target of
[KeygenCallFloor2752](KeygenCallFloor2752.md) is the following supplier in
`Alias29.U2752.KeygenFloor`.

```lean
theorem keygen_prefix (h : Hash) (sk : SecretKey) :
    ∃ w i, i ≤ CYCLE_LIMIT ∧ PrefixCalls .keygen h (start sk) w i 380724
```

Use [hkg_of_prefix](../../src/Uniform2752KeygenFloor.lean) directly. The
witness may depend on the answers. Once chosen it works for every remaining
fuel. The prefix reaches the first parent record, spending
`447 + 412 * 923 + 1 = 380724` calls. The suffix needs no cost invariant.

## Counted segments

Keep the cycle argument to reuse the arithmetic in the branch proofs.
It is just an index here. Only the exact simulation cuts use actual cycles.
In particular no theorem projects a call count from the compression field.

```lean
import Uniform2752KeygenFloor
import HT3LaunchImageCalls
import EvaluatedExecuteSplit

namespace Alias29.U2752.KeygenFloor
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode Runs)
set_option autoImplicit false

def CSeg (m : Mode) (s : MachineState) (i _j b : Nat)
    (P : MachineState → Prop) : Prop :=
  ∀ h : Hash, ∃ t, P t ∧ PrefixCalls m h s t i b

variable {m : Mode} {s : MachineState}

theorem CSeg.mono {i j b : Nat} {P Q : MachineState → Prop}
    (x : CSeg m s i j b P) (f : ∀ t, P t → Q t) : CSeg m s i j b Q := by
  intro h
  obtain ⟨t, p, a⟩ := x h
  exact ⟨t, f t p, a⟩

theorem CSeg.cast {i j b i' j' b' : Nat} {P : MachineState → Prop}
    (x : CSeg m s i j b P) (hi : i = i') (hj : j = j') (hb : b = b') :
    CSeg m s i' j' b' P := by
  subst hi hj hb
  exact x

theorem CSeg.zero {P : MachineState → Prop} (p : P s) : CSeg m s 0 0 0 P :=
  fun _ => ⟨s, p, fun _ => rfl⟩

theorem CSeg.steps {k c : Nat} {t : MachineState} {P : MachineState → Prop}
    (st : Steps m.image s k c t) (ht : P t) : CSeg m s k c 0 P :=
  fun _ => ⟨t, ht, PrefixCalls.ordinary st⟩

theorem CSeg.trans {i j b i' j' b' : Nat} {P Q : MachineState → Prop}
    (x : CSeg m s i j b P) (y : ∀ t, P t → CSeg m t i' j' b' Q) :
    CSeg m s (i + i') (j + j') (b + b') Q := by
  intro h
  obtain ⟨t, p, a⟩ := x h
  obtain ⟨u, q, d⟩ := y t p h
  exact ⟨u, q, a.trans d⟩

theorem CSeg.steps_then {k c i j b : Nat} {t : MachineState} {P : MachineState → Prop}
    (st : Steps m.image s k c t) (x : CSeg m t i j b P) :
    CSeg m s (k + i) (c + j) b P := by
  intro h
  obtain ⟨u, p, a⟩ := x h
  refine ⟨u, p, ?_⟩
  simpa only [Nat.zero_add] using
    (PrefixCalls.ordinary (m := m) (h := h) st).trans a

theorem CSeg.then_steps {i j b k c : Nat} {P Q : MachineState → Prop}
    (x : CSeg m s i j b P) (st : ∀ t, P t → ∃ u, Steps m.image t k c u ∧ Q u) :
    CSeg m s (i + k) (j + c) b Q := by
  intro h
  obtain ⟨t, p, a⟩ := x h
  obtain ⟨u, d, q⟩ := st t p
  exact ⟨u, q, a.trans (PrefixCalls.ordinary d)⟩

theorem CSeg.call_then {i j b : Nat} {P : MachineState → Prop}
    (hf : fetch m.image s = some (.base .ECALL)) (h0 : s.getReg .x5 = 0#64)
    (hv : hashArgumentsValid s = true) (one : (hashInput s).blocks = 1)
    (tail : ∀ v, CSeg m (writeHash s v) i j b P) :
    CSeg m s (1 + i) (ORACLE_QUERY_RISCV_CYCLES * (hashInput s).blocks + j)
      ((hashInput s).blocks + b) P := by
  intro h
  obtain ⟨t, p, a⟩ := tail (h (hashInput s)) h
  refine ⟨t, p, ?_⟩
  rw [one]
  exact (PrefixCalls.call (m := m) (h := h) hf h0 hv).trans a
```

## Exact simulation cut

In [SimRun0](../../src/Alias29Sim.lean) the last argument of the relation
is the call accumulator. Retain it through the zero-fuel continuation.
Use the same cut twice, first for the number of calls via `hashCalls_eq`,
then for the state via [evaluated_execute_split](../../src/EvaluatedExecuteSplit.lean).
[CallTrace.of_run](../../src/HT3LaunchImageCalls.lean) splits the ordered
query list for arbitrary fuel. Taking lengths preserves repetitions.

```lean
private theorem length_calls {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    (Uniform2752.Asked.calls h p).length = Alias29.Contest.calls h p := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change (q :: Uniform2752.Asked.calls h (k (h q))).length =
      1 + Alias29.Contest.calls h (k (h q))
    rw [List.length_cons, ih (h q), Nat.add_comm]

theorem CSeg.of_sim {α : Type} {ideal : OracleComp HashSpec α} {k j b : Nat}
    {P : MachineState → α → Prop}
    (run : SimRun m.image s ideal k (fun t a c =>
      P t a ∧ c.steps = k ∧ c.cycles = j ∧ c.blocks = b ∧ c.calls = b)) :
    CSeg m s k j b (fun t => ∃ a, P t a) := by
  have cut : ExecSim (fun e a _ n => n = b ∧ ∃ t, e = ⟨.unfinished, t, j, b⟩ ∧ P t a)
      (Riscv.execute m.image k s) ideal := by
    have eq : ideal >>= pure = ideal := bind_pure ideal
    rw [← eq]
    apply run k le_rfl pure
    rintro t a c ⟨⟨post, hs, hc, hb, hn⟩, -⟩ -
    rw [hs, Nat.sub_self, Riscv.execute]
    exact .pure ⟨hn, t, by simp [Execution.charge, hc, hb], post⟩
  intro h
  obtain ⟨n, t, ev, ht⟩ := cut.eval h
  have cc : Alias29.Contest.calls h (Riscv.execute m.image k s) = b :=
    (Uniform2752.FloorBridge.calls_eq_hashCalls h _).trans ((cut.hashCalls_eq h).trans n)
  have rr : Runs m h s t k j b := by
    intro fuel
    rw [Nat.add_comm, evaluated_execute_split, ev]
    rfl
  refine ⟨t, ⟨evalWithAnswerFn h ideal, ht⟩, ?_⟩
  intro fuel
  have len := congrArg List.length ((HT3.Launch.Group.CallTrace.of_run rr).path fuel)
  simp only [List.length_append, length_calls, cc] at len
  exact len.trans (Nat.add_comm b _)

end Alias29.U2752.KeygenFloor
```

## Reuse the two inductions

In a new module import the counted segments above and
[Uniform2752BranchLaunch](../../src/Uniform2752BranchLaunch.lean) for the
existing dependencies. Insert the two transformed bodies below in order.
This is a source recipe for the Lean lane. It checks the edits in memory
without changing either original module. It copies the private helpers and
the state predicates to keep field notation local to the new namespace.
Run from the repository root with `python3 -I -B`.

```python
from pathlib import Path
import re

def counted(part):
    source = Path(f"src/Uniform2752Branch{part}.lean").read_text()
    body = source[source.index("set_option autoImplicit false"):]
    body = body.replace("Alias29.U2752.Branch", "Alias29.U2752.Counted")
    body = body.replace("KeygenPath (Seg)", "KeygenFloor (CSeg)")
    body = re.sub(r"\bSeg m\.image\b", "CSeg m", body)
    body = re.sub(r"\bSeg\.(steps_then|steps|zero|call_then|of_sim)\b",
                  r"CSeg.\1 (m := m)", body)
    assert not re.search(r"\bSeg\b", body)
    site = "op ports'.mode valid tail"
    cost = "subst e; exact ⟨⟨c, p⟩, rfl, rfl, rfl⟩"
    assert (body.count(site), body.count(cost)) == (
        (2, 0) if part == "Chains" else (0, 1))
    body = body.replace(site, "op ports'.mode valid blocks tail")
    return body.replace(cost, cost[:-1] + ", rfl⟩")

for part in ("Chains", "Tree"):
    print(counted(part))
```

* [Chains](../../src/Uniform2752BranchChains.lean) has two HASH sites,
  in `plain_one` and `fold_one`. Both already prove `blocks` using
  `mkQuery_blocks`. Pass it to `CSeg.call_then` and retain both casts.
  Each actual HASH contributes one. The plain and absorbing chain
  inductions, then the loop over 22 chains, give 923 calls per leaf.
* In [Tree](../../src/Uniform2752BranchTree.lean), the extra equality
  in `partSeg` is definitional because
  [groupCost](../../src/TreeLeafPrf2752.lean) ends in `calls g, calls g`.
  The group induction and `tree_prices` give 380723. The result used
  below is `Counted.treeSeg` with postcondition `Counted.Returned0`.
  The only field consumed at this boundary is `pc`.

## Close the supplier

Append after the two bodies. The loader contributes zero. The final
[exact_run_index](../../src/HT3FirstEntry2752.lean) gives cost
`⟨i,j,1,1⟩`, so the second use of the exact cut needs no state predicate.

```lean
namespace Alias29.U2752.KeygenFloor
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)

theorem keygen_prefix (h : Hash) (sk : SecretKey) :
    ∃ w i, i ≤ CYCLE_LIMIT ∧ PrefixCalls .keygen h (start sk) w i 380724 := by
  obtain ⟨t0, t, entry, inv, out, _, _, zero⟩ :=
    TopCall.keygen_leaves Signer.image Verifier.image sk
  obtain ⟨v, ret, pv⟩ := Counted.treeSeg .keygen out.pc zero (out.seed inv.key) h
  have pc : v.pc = LeafAll.caller .keygen + 0x10 := by
    rw [ret.pc, out.ra]
    rfl
  obtain ⟨i, j, hi, _, run⟩ :=
    HT3.FirstEntry.exact_run_index TopCall.keygen pc TopHash.keygen HT3.Frames.keygen_firstTip
  have last := CSeg.of_sim (m := .keygen) (s := v) (k := i) (j := j) (b := 1)
    (P := fun _ _ => True) (run.conseq le_rfl fun _ _ _ ⟨_, e⟩ _ => by
      subst e
      exact ⟨trivial, rfl, rfl, rfl, rfl⟩)
  obtain ⟨w, _, pw⟩ := last h
  have first : PrefixCalls .keygen h (start sk) t 12 0 := PrefixCalls.ordinary entry
  refine ⟨w, 12 + 29215287 + i, ?_, (first.trans pv).trans pw⟩
  exact (Nat.add_le_add_left hi (12 + 29215287)).trans (by decide)

theorem hkg : ∀ h sk, 380724 ≤ Alias29.Contest.calls h
    (Alias29.Contest.machinePrograms images2752 .keygen sk) :=
  hkg_of_prefix keygen_prefix

end Alias29.U2752.KeygenFloor
```

The bound is `12 + 29215287 + 61149 = 29276448` steps. The
[arithmetic check](scripts/KeygenCallFloor2752.py) covers this sum and
the charge decomposition. It does not check elaboration or kernel costs.
