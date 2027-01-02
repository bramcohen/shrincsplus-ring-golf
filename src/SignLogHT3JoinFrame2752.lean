import SignLogHT3JoinAfter2752
import SignLogHT3FixedBatch2752
import HT3LoopAmortized2752

/-!
One join frame of the second pass (docs/reduction/SignLogHT3WalkReturnPlan2752.md, "Join phase
design"). The lazy completion, then the combine at `loc 159 = TopCombine.loc rb 300` through
worker 9's `HT3.FixedBatch.batch`, priced by `Batch.amortized`, then the seek of `f-1`.

* `combinePrice f` : the static ordinary-cycle charge of the combine at `f`.
* `JAt.combine` : from `loc 159` at `f ≥ 3` to the seek of `f-1`, at most `cap f` blocks.
* `JAt.frame` : from the seek of `f ≥ 3` to the seek of `f-1`.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

variable {im : Image} {b rb : Word} {r q s : MachineState} {M : Nat → Nat} {f : Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

def combinePrice (f : Nat) : Nat :=
  21 + 8 * ((cap (2*f) + 1) * cap (2*f)) + (7 * cap f + 16) * cap f +
    (14 * cap f + 47) * cap f + 17 * cap f

theorem JAt.combine (code : HT3.Matched.Blocks im rb)
    (hloc : TopSeek.loc b 159 = TopCombine.loc rb 300)
    (h : JAt b r M (TopSeek.loc b 159) f c st cur q s) (f3 : 3 ≤ f) (hash : Hash) :
    ∃ t B O, FixedSegment im hash (Eq t) s B O ∧ B ≤ cap f ∧ O ≤ combinePrice f ∧
      JAt b r M b (f-1) c st cur t t := by
  have hf := h.hi
  obtain ⟨g, gf, ga, gr, gd, gc, _, gm, gn, inp⟩ := h.input
  have pc : s.pc = TopCombine.loc rb 300 := by rw [h.pc, hloc]
  obtain ⟨t, ys, cc, o, bt, _, cyc, seg⟩ := HT3.FixedBatch.batch code pc inp hash
  have am := bt.amortized code inp
  have cy2 := bt.cycles
  have hb := bt.blocks
  have hy := bt.size
  have bnd := h.heap.bound f (by omega) le_rfl (by omega)
  have sib := cap_sibling hf
  have seekEq : TopBatch.seek (TopCombine.loc rb 300) = b := by rw [← hloc, seek_loc]
  refine ⟨t, cc.blocks, o, seg, by omega, ?_, h.after f3 gf ga gr gd gc bt seekEq⟩
  have s1 : HT3.Loop.setup g ≤ 11 := by unfold HT3.Loop.setup; split_ifs <;> omega
  have s2 : HT3.Loop.comparisons g ≤ (cap (2*f) + 1) * cap (2*f) := by
    unfold HT3.Loop.comparisons
    exact Nat.mul_le_mul (by omega) (by omega)
  have s3 : (7 * g.r + 16) * ys.length ≤ (7 * cap f + 16) * cap f :=
    Nat.mul_le_mul (by omega) (by omega)
  have s4 : (7 * (g.r + g.cap) + 47) * cc.blocks ≤ (14 * cap f + 47) * cap f :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold combinePrice
  omega

theorem JAt.frame (code : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (comb : HT3.Matched.Blocks im rb) (hloc : TopSeek.loc b 159 = TopCombine.loc rb 300)
    (h : JAt b r M b f c st cur q s) (f3 : 3 ≤ f) (hash : Hash) :
    ∃ t c' st' cur' q' B O, FixedSegment im hash (Eq t) s B O ∧ B + c f ≤ 2 * cap f ∧
      O ≤ jPot r f c st cur + 25 + combinePrice f ∧
      JAt b r M b (f-1) c' st' cur' q' t ∧
      ∀ j, j ≠ f → c' j = c j ∧ st' j = st j ∧ cur' j = cur j := by
  obtain ⟨u, c', st', cur', B₁, O₁, seg₁, hb₁, ho₁, hu, same, _⟩ :=
    JAt.lazy code tips twins hash _ c st cur s rfl h
  obtain ⟨t, B₂, O₂, seg₂, hb₂, ho₂, ht⟩ := hu.combine comb hloc f3 hash
  have bnd := hu.heap.bound f (by have := hu.lo; omega) le_rfl (by have := hu.hi; omega)
  refine ⟨t, c', st', cur', t, B₁ + B₂, O₁ + O₂, seg₁.bind (fun v e => e ▸ seg₂), by omega,
    by omega, ht, same⟩

/-- The walk's charge for the join frames `6..f` and the lazy completion of frame 5. -/
def downPrice (r : MachineState) (f : Nat) (c st : Nat → Nat) (cur : Nat → Word) : Nat :=
  (∑ j ∈ Finset.Ico 6 (f+1), (jPot r j c st cur + 25 + combinePrice j)) + (jPot r 5 c st cur + 25)

def downBlocks (f : Nat) (c : Nat → Nat) : Nat :=
  (∑ j ∈ Finset.Ico 6 (f+1), (2 * cap j - c j)) + (cap 5 - c 5)

theorem downBlocks_congr {f : Nat} {c c' : Nat → Nat} (same : ∀ j, j ≤ f → c' j = c j) (h5 : 5 ≤ f) :
    downBlocks f c' = downBlocks f c := by
  unfold downBlocks
  rw [same 5 (by omega)]
  · congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have := (Finset.mem_Ico.mp hj).2
    rw [same j (by omega)]

theorem downPrice_congr {f : Nat} {c st c' st' : Nat → Nat} {cur cur' : Nat → Word}
    (same : ∀ j, j ≠ f → c' j = c j ∧ st' j = st j ∧ cur' j = cur j) (h5 : 5 < f) :
    downPrice r (f-1) c' st' cur' = downPrice r (f-1) c st cur := by
  unfold downPrice jPot
  have e5 := same 5 (by omega)
  rw [e5.1, e5.2.1, e5.2.2]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_Ico] at hj
  have ej := same j (by omega)
  rw [ej.1, ej.2.1, ej.2.2]

/-- From the seek of join `f ≥ 5` to `loc 159` of frame 5. -/
theorem JAt.down (code : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (comb : HT3.Matched.Blocks im rb) (hloc : TopSeek.loc b 159 = TopCombine.loc rb 300)
    (hash : Hash) :
    ∀ d f (c st : Nat → Nat) (cur : Nat → Word) (q s : MachineState), f = 5 + d →
      JAt b r M b f c st cur q s →
      ∃ t c' st' cur' q' B O, FixedSegment im hash (Eq t) s B O ∧ B ≤ downBlocks f c ∧
        O ≤ downPrice r f c st cur ∧ JAt b r M (TopSeek.loc b 159) 5 c' st' cur' q' t ∧
        (c' 5 = cap 5 ∨ (cur' 5 = 0 ∧ c' 10 + c' 11 ≤ st' 5)) := by
  intro d
  induction d with
  | zero =>
    intro f c st cur q s hf h
    obtain rfl : f = 5 := by omega
    obtain ⟨t, c', st', cur', B, O, seg, hb, ho, ht, same, fin⟩ :=
      JAt.lazy code tips twins hash _ c st cur s rfl h
    rw [← (same 10 (by omega)).1, ← (same 11 (by omega)).1] at fin
    have bnd := ht.heap.bound 5 (by omega) le_rfl (by omega)
    refine ⟨t, c', st', cur', q, B, O, seg, ?_, ?_, ht, fin⟩
    · unfold downBlocks; simp; omega
    · unfold downPrice; simp; omega
  | succ d ih =>
    intro f c st cur q s hf h
    obtain ⟨u, c', st', cur', q', B₁, O₁, seg₁, hb₁, ho₁, hu, same⟩ :=
      h.frame code tips twins comb hloc (by omega) hash
    obtain ⟨t, c'', st'', cur'', q'', B₂, O₂, seg₂, hb₂, ho₂, ht, fin⟩ :=
      ih (f-1) c' st' cur' q' u (by omega) hu
    have pc := downPrice_congr (r := r) same (by omega)
    have sp : downPrice r f c st cur = downPrice r (f-1) c st cur +
        (jPot r f c st cur + 25 + combinePrice f) := by
      unfold downPrice
      rw [show f + 1 = (f - 1 + 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
      rw [show f - 1 + 1 = f by omega]
      ring
    have bc := downBlocks_congr (f := f-1) (c := c) (c' := c') (fun j hj => (same j (by omega)).1) (by omega)
    have sb : downBlocks f c = downBlocks (f-1) c + (2 * cap f - c f) := by
      unfold downBlocks
      rw [show f + 1 = (f - 1 + 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
      rw [show f - 1 + 1 = f by omega]
      ring
    refine ⟨t, c'', st'', cur'', q'', B₁ + B₂, O₁ + O₂, seg₁.bind (fun v e => e ▸ seg₂), ?_, ?_,
      ht, fin⟩
    · rw [sb, ← bc]; omega
    · rw [sp, ← pc]; omega

#print axioms JAt.combine
#print axioms JAt.frame
#print axioms JAt.down

end Alias29.U2752.SignerLog.HT3Walk
