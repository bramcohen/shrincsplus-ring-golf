import SignLogHT3JoinHeap2752
import SignLogHT3BatchTipPhase2752

/-!
The memory facts of the join phase that the lazy events at frame `f` leave alone
(docs/reduction/SignLogHT3WalkReturnPlan2752.md, "Join phase design").

* `JMem q s f c` : OUT words everywhere, USED = OUT and STOP at frames `≤ f`, and for finished
  frames `> f` the `Done` facts with `c j` complete records and END between COMPLETE and the
  2·cap record area.
* `JMem.move` : a step that changes memory only at frame `f`'s START/END and STEP/CUR
  doublewords, the packet and list `f` keeps `JMem`, for any counts equal above `f`.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

variable {q s t : MachineState} {M : Nat → Nat} {f : Nat} {c c' : Nat → Nat}

structure JMem (q s : MachineState) (f : Nat) (c : Nat → Nat) : Prop where
  outW : ∀ j, 2 ≤ j → j < 824 → TopBatch.read s ((frame j).toNat + 48) = outStart q j
  fresh : ∀ j, 2 ≤ j → j ≤ f → TopBatch.read s ((frame j).toNat + 52) = outStart q j ∧
    TopBatch.read s ((frame j).toNat + 56) = outStart q j + 4 * cap j
  done : ∀ j, f < j → j < 824 → Done q s j (c j)
  ends : ∀ j, f < j → j < 824 → listStart q j + 32 * c j ≤ listEnd s j ∧
    listEnd s j ≤ listStart q j + 64 * cap j
  bound : ∀ j, f < j → j < 824 → c j ≤ cap j

/-- The memory a lazy event at `f` may change. -/
def LazyKeep (q s t : MachineState) (f : Nat) : Prop :=
  ∀ a : Word, a ≠ frame f → a ≠ frame f + BitVec.ofNat 64 24 → ¬ portArea a →
    ¬ listArea q f a → t.getMem a = s.getMem a

theorem LazyKeep.read (keep : LazyKeep q s t f) (hf : f < 824) {x : Nat} (hx : x < 2^60)
    (nf : x - x % 8 ≠ 0x92000 + 64 * f) (n24 : x - x % 8 ≠ 0x92000 + 64 * f + 24)
    (np : 0x2060 ≤ x - x % 8)
    (nl : x - x % 8 < listStart q f ∨ listStart q f + 32 * cap f ≤ x - x % 8) :
    TopBatch.read t x = TopBatch.read s x := by
  have an := align_nat (n := x) (by omega)
  apply read_of_word
  apply keep
  · intro e; apply nf; have := congrArg BitVec.toNat e; rw [an, frame_nat (by omega)] at this
    exact this
  · intro e; apply n24; have := congrArg BitVec.toNat e
    rw [an, frame_add_nat (by omega) 24 (by decide)] at this; exact this
  · unfold portArea; rw [an]; omega
  · unfold listArea; rw [an]; omega

theorem LazyKeep.trans {u : MachineState} (a : LazyKeep q s t f) (b : LazyKeep q t u f) :
    LazyKeep q s u f :=
  fun x h1 h2 h3 h4 => (b x h1 h2 h3 h4).trans (a x h1 h2 h3 h4)

theorem LazyKeep.of_mem (e : t.mem = s.mem) : LazyKeep q s t f :=
  fun x _ _ _ _ => by simp only [MachineState.getMem, e]

theorem JMem.move (h : JMem q s f c) (keep : LazyKeep q s t f) (shape : Shape q M)
    (apart : ∀ j k, 2 ≤ j → j < k → k < 824 → listStart q j + 72 * cap j ≤ listStart q k)
    (top : ∀ j, 2 ≤ j → j < 824 → listStart q j + 72 * cap j ≤ 2^24)
    (lo : 2 ≤ f) (hf : f < 824) (same : ∀ j, f < j → c' j = c j) : JMem q t f c' := by
  have lf := shape.listLo f lo hf
  have fr (j : Nat) (hj : j < 824) (d : Nat) (hd : 8 ≤ d) (hd2 : d < 64) (hd3 : d < 24 ∨ 32 ≤ d) :
      TopBatch.read t ((frame j).toNat + d) = TopBatch.read s ((frame j).toNat + d) := by
    rw [frame_nat (by omega)]
    apply keep.read hf (by omega) (by omega) (by omega) (by omega) (.inl (by omega))
  have frEnd (j : Nat) (hj : j < 824) (hjf : j ≠ f) : listEnd t j = listEnd s j := by
    unfold listEnd
    have e := keep (frame j) (by
      intro e; have := congrArg BitVec.toNat e; rw [frame_nat (by omega), frame_nat (by omega)] at this
      omega) (by
      intro e; have := congrArg BitVec.toNat e
      rw [frame_nat (by omega), frame_add_nat (by omega) 24 (by decide)] at this; omega)
      (by unfold portArea; rw [frame_nat (by omega)]; omega)
      (by unfold listArea; rw [frame_nat (by omega)]; omega)
    rw [e]
  refine ⟨fun j a b => ?_, fun j a b => ?_, fun j a b => ?_, fun j a b => ?_, fun j a b => ?_⟩
  · rw [fr j b 48 (by decide) (by decide) (by decide)]; exact h.outW j a b
  · have hj : j < 824 := by omega
    rw [fr j hj 52 (by decide) (by decide) (by decide), fr j hj 56 (by decide) (by decide) (by decide)]
    exact h.fresh j a b
  · rw [same j a]
    apply (h.done j a b).transport
    intro x hx
    have lj := shape.listLo j (by omega) b
    have aj := shape.listAlign j (by omega) b
    have tj := top j (by omega) b
    have ap := apart f j lo a b
    rcases hx with rfl | rfl | ⟨i, hi, rfl⟩
    · exact fr j b 44 (by decide) (by decide) (by decide)
    · exact fr j b 52 (by decide) (by decide) (by decide)
    · unfold outStart
      apply keep.read hf (by omega) (by omega) (by omega) (by omega) (.inr (by omega))
  · rw [same j a, frEnd j b (by omega)]; exact h.ends j a b
  · rw [same j a]; exact h.bound j a b

#print axioms LazyKeep.read
#print axioms JMem.move

end Alias29.U2752.SignerLog.HT3Walk
