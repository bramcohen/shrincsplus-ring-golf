import SignLogHT3JoinStart2752

/-!
The second pass from the start of the tip phase to frame 5 at full
(docs/reduction/SignLogHT3WalkReturnPlan2752.md, "Join phase design" and "Handoff").

* `Five` : the cut, `JAt` at `loc 159` of frame 5, ended full or closed.
* `Snap.toFive` : `Snap 823` and the first-pass join facts give a `FixedSegment` to `Five` within
  `tipBlocks 823 c + downBlocks 411` blocks and `tipPrice 823 c + downPrice r 411 c st cur`.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

variable {im : Image} {b rb : Word} {r q s : MachineState} {M : Nat → Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

def Five (b : Word) (r : MachineState) (M : Nat → Nat) (t : MachineState) : Prop :=
  ∃ c' st' cur' q', JAt b r M (TopSeek.loc b 159) 5 c' st' cur' q' t ∧
    (c' 5 = cap 5 ∨ (cur' 5 = 0 ∧ c' 10 + c' 11 ≤ st' 5))

theorem JoinsOk.grow {c' : Nat → Nat} (h : JoinsOk r c st cur) (le : ∀ j, j < 824 → c j ≤ c' j) :
    JoinsOk r c' st cur := by
  intro j lo hj
  obtain ⟨a, b', l⟩ := h j lo hj
  refine ⟨a, fun hy => ?_, l⟩
  obtain ⟨lt, i, i1, i2, i3, e⟩ := b' hy
  have o3 : otherChild j (st j) < 824 := by unfold otherChild; omega
  exact ⟨lt, i, i1, i2, i3.trans (le _ o3), e⟩

theorem downPrice_low {f : Nat} {c' : Nat → Nat} (same : ∀ j, j ≤ f → c' j = c j) (h5 : 5 ≤ f) :
    downPrice r f c' st cur = downPrice r f c st cur := by
  unfold downPrice jPot
  rw [same 5 (by omega)]
  · congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have := (Finset.mem_Ico.mp hj).2
    rw [same j (by omega)]

theorem Snap.toFive (seek : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (batch : CodeAt im (TopSeek.loc b 159) TopBatch.code)
    (comb : HT3.Matched.Blocks im rb) (hloc : TopSeek.loc b 159 = TopCombine.loc rb 300)
    (hash : Hash) (h : Snap b r M 823 c st cur q s) (jo : JoinsOk r c st cur)
    (free : ¬ Written r 0xb2000) (rootReg : r.getReg .x6 = frame 1) (ports : TopHash.Ports r) :
    FixedSegment im hash (Five b r M) s (tipBlocks 823 c + downBlocks 411 c)
      (tipPrice 823 c + downPrice r 411 c st cur) := by
  refine Snap.tips seek tips twins batch hash (Five b r M) (downBlocks 411 c)
    (downPrice r 411 c st cur) c ?_ 823 c q s h (fun _ _ => rfl) (fun j a b' => by omega)
  intro c' q' u hu hc hfull
  have grow : ∀ j, j < 824 → c j ≤ c' j := fun j hj => by
    by_cases lo : j < 412
    · rw [hc j lo]
    · rw [hfull j (by omega) hj]
      by_cases two : 2 ≤ j
      · exact h.heap.bound j two hj
      · omega
  have ja := hu.toJAt hfull free rootReg ports (jo.grow grow)
  obtain ⟨t, c'', st'', cur'', q'', B, O, seg, hB, hO, jt, fin⟩ :=
    JAt.down seek tips twins comb hloc hash 406 411 c' st cur q' u rfl ja
  rw [downPrice_low (fun j hj => hc j (by omega)) (by omega)] at hO
  rw [downBlocks_congr (fun j hj => hc j (by omega)) (by omega)] at hB
  exact (seg.bind (b' := 0) (o' := 0) (fun v e => .next (e ▸ ⟨c'', st'', cur'', q'', jt, fin⟩))).weaken
    (by omega) (by omega)

#print axioms Snap.toFive

end Alias29.U2752.SignerLog.HT3Walk
