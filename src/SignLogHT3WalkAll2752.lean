import SignLogHT3JoinRun2752

/-!
The whole HT3 walk from a first-pass point to the frame-5 cut or the selected root return
(docs/reduction/SignLogHT3WalkReturnPlan2752.md, "Frame-5 handoff and the closing budget").

* `walkStatic`, `joinBlocks` : the second pass's static charges.
* `price_le`, `blocks_le` : the second pass is paid by the first-pass `mu` and `beta`.
* `WalkEnd` : `Five`, or the root's selected return at `ra`.
* `walk_all` : from `Inv` at any first-pass point, a `FixedSegment` to `WalkEnd` within
  `beta c + joinBlocks` blocks and `walkSlack + mu` ordinary cycles.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

variable {im : Image} {b rb ra : Word} {r s : MachineState} {M : Nat → Nat}
variable {c st : Nat → Nat} {cur cur' : Nat → Word} {p : Point}

def walkStatic : Nat :=
  (∑ _j ∈ Finset.Ico 412 824, 90) + (∑ j ∈ Finset.Ico 6 412, (25 + combinePrice j)) + 25

def joinBlocks : Nat := ∑ j ∈ Finset.Ico 6 412, cap j

/-- Room for the exit run: at most `16 + 4·7183` cycles past the first-pass point, then `11`. -/
def walkSlack : Nat := walkStatic + 28763

theorem split_nodes (g : Nat → Nat) :
    ∑ j ∈ Finset.Ico 2 824, g j =
      (∑ j ∈ Finset.Ico 2 5, g j) + g 5 + (∑ j ∈ Finset.Ico 6 412, g j) +
        ∑ j ∈ Finset.Ico 412 824, g j := by
  rw [← Finset.sum_Ico_consecutive g (show 2 ≤ 5 by omega) (show 5 ≤ 824 by omega),
    ← Finset.sum_Ico_consecutive g (show 5 ≤ 6 by omega) (show 6 ≤ 824 by omega),
    ← Finset.sum_Ico_consecutive g (show 6 ≤ 412 by omega) (show 412 ≤ 824 by omega),
    Nat.Ico_succ_singleton, Finset.sum_singleton]
  ring

theorem split_joins (g : Nat → Nat) :
    ∑ j ∈ Finset.Ico 1 412, g j = (∑ j ∈ Finset.Ico 1 5, g j) + g 5 + ∑ j ∈ Finset.Ico 6 412, g j := by
  rw [← Finset.sum_Ico_consecutive g (show 1 ≤ 5 by omega) (show 5 ≤ 412 by omega),
    ← Finset.sum_Ico_consecutive g (show 5 ≤ 6 by omega) (show 6 ≤ 412 by omega),
    Nat.Ico_succ_singleton, Finset.sum_singleton]
  ring

theorem price_le (ag : ∀ j, 2 ≤ j → cur' j = cur j) :
    tipPrice 823 c + downPrice r 411 c st cur' ≤ mu r p c st cur + walkStatic := by
  have e : downPrice r 411 c st cur' = downPrice r 411 c st cur := by
    unfold downPrice jPot
    have h5 : cur' 5 = cur 5 := ag 5 (by omega)
    have hs : ∑ j ∈ Finset.Ico 6 (411+1),
        (recLeft (cap j) (c j) + joinCost r j (st j) (cur' j) + 25 + combinePrice j) =
        ∑ j ∈ Finset.Ico 6 (411+1),
        (recLeft (cap j) (c j) + joinCost r j (st j) (cur j) + 25 + combinePrice j) :=
      Finset.sum_congr rfl fun j hj => by
        have := (Finset.mem_Ico.mp hj).1
        rw [ag j (by omega)]
    rw [hs, h5]
  rw [e]
  unfold tipPrice downPrice jPot mu walkStatic tipSet nodes joins
  rw [show (823 + 1 : Nat) = 824 from rfl, show (411 + 1 : Nat) = 412 from rfl]
  rw [split_nodes (fun j => recLeft (cap j) (c j)), split_joins (fun j => joinCost r j (st j) (cur j))]
  simp only [Finset.sum_add_distrib]
  omega

theorem blocks_le : tipBlocks 823 c + downBlocks 411 c ≤ joinBlocks + beta c := by
  unfold tipBlocks downBlocks joinBlocks beta tipSet nodes
  rw [show (823 + 1 : Nat) = 824 from rfl, show (411 + 1 : Nat) = 412 from rfl]
  rw [split_nodes (fun j => cap j - c j)]
  have pt : ∑ j ∈ Finset.Ico 6 412, (2 * cap j - c j) ≤
      ∑ j ∈ Finset.Ico 6 412, (cap j + (cap j - c j)) :=
    Finset.sum_le_sum fun j _ => by omega
  rw [Finset.sum_add_distrib] at pt
  omega

def WalkEnd (b : Word) (r : MachineState) (M : Nat → Nat) (ra : Word) (t : MachineState) : Prop :=
  Five b r M t ∨ ∃ v, TopCall.Returned v t ra 1 (TopCall.pair v)

theorem start_end (seek : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (batch : CodeAt im (TopSeek.loc b 159) TopBatch.code)
    (comb : HT3.Matched.Blocks im rb) (hloc : TopSeek.loc b 159 = TopCombine.loc rb 300)
    (hash : Hash) (rootReg : r.getReg .x6 = frame 1) (ports : TopHash.Ports r) (outs : Outs r)
    (above : ∀ j, 2 ≤ j → j < 824 → 0xc0000 ≤ listStart r j) (free : ¬ Written r 0xb2000)
    {v : MachineState} {cur₀ : Nat → Word} (sv : Start b r M c st cur₀ v)
    (ag₀ : ∀ j, 2 ≤ j → cur₀ j = cur j) :
    FixedSegment im hash (WalkEnd b r M ra) v (joinBlocks + beta c)
      (mu r p c st cur + walkStatic) := by
  obtain ⟨cur₁, snap, jo, ag⟩ := Snap.of_start sv rootReg ports outs above free
  have seg := Snap.toFive seek tips twins batch comb hloc hash snap jo free rootReg ports
  have hb := blocks_le (c := c)
  have ho := price_le (r := r) (st := st) (p := p) (c := c)
    (fun j hj => (ag j hj).trans (ag₀ j hj))
  exact (seg.bind (b' := 0) (o' := 0) (fun u hu => .next (.inl hu))).weaken
    ((Nat.add_zero _).le.trans hb) ((Nat.add_zero _).le.trans ho)

theorem walk_all (seek : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (batch : CodeAt im (TopSeek.loc b 159) TopBatch.code)
    (comb : HT3.Matched.Blocks im rb) (hloc : TopSeek.loc b 159 = TopCombine.loc rb 300)
    (ret : TopCall.Code im rb) (hoff : TopSeek.loc b 65 + 648 = rb + 0x5c0)
    (hres : rb + 0x4b4 = TopSeek.loc b 159 + 4) (hash : Hash)
    (x28 : r.getReg .x28 = frame 823) (ctrl : r.getReg .x3 = 0xb2000)
    (link : r.getMem 0xb2000 = ra) (free : ¬ Written r 0xb2000)
    (rootReg : r.getReg .x6 = frame 1) (ports : TopHash.Ports r) (outs : Outs r)
    (above : ∀ j, 2 ≤ j → j < 824 → 0xc0000 ≤ listStart r j)
    (inv : Inv b r M p s c st cur) :
    FixedSegment im hash (WalkEnd b r M ra) s (beta c + joinBlocks) (walkSlack + mu r p c st cur) := by
  refine Inv.run_cont seek tips twins hash (WalkEnd b r M ra) walkSlack joinBlocks ?_ _ p s c st cur
    le_rfl inv
  intro t e bb hx
  obtain ⟨p, s', c, st, cur, n, inv, hbb, hmu, cases⟩ := hx
  rw [hbb]
  have ws : walkSlack = walkStatic + 28763 := rfl
  rcases cases with ⟨k, hp, _, _, keep, tpc, _, hn⟩ | ⟨k, i, hp, root, keep, tpc, at43, hi, _, hn⟩
  · rw [hp] at inv hmu
    obtain ⟨v, run, sv⟩ := start_of_full batch x28 inv keep tpc
    have tail := start_end seek tips twins batch comb hloc hash rootReg ports outs above free
      (ra := ra) (p := .seek k) sv (fun _ _ => rfl)
    exact (FixedSegment.steps run tail).weaken (by omega) (by omega)
  · rw [hp] at inv hmu
    have rcv := inv.received k rfl
    have oth : c (otherChild 1 (st 1)) = owed (st 1) := by
      have := rcv.other; rw [root] at this; exact this
    have o2 : 2 ≤ otherChild 1 (st 1) := by unfold otherChild; omega
    have o3 : otherChild 1 (st 1) < 824 := by unfold otherChild; omega
    have bd := inv.heap.bound _ o2 o3
    have cs := cap_small (otherChild 1 (st 1))
    obtain ⟨v, run, ro⟩ := Exit.root_offer seek tips hoff ctrl link free inv root keep tpc at43 hi
    by_cases flag : t.getReg .x26 = 0
    · obtain ⟨w, run2, rt⟩ := RootOffer.selected ret ro flag
      exact (FixedSegment.steps run (FixedSegment.steps run2 (.next (.inr ⟨v, rt⟩)))).weaken
        (by omega) (by omega)
    · obtain ⟨w, run2, sv⟩ := start_of_restart batch ret hres x28 inv.shape ro flag
      have tail := start_end seek tips twins batch comb hloc hash rootReg ports outs above free
        (ra := ra) (p := .resume k) sv (fun _ _ => rfl)
      exact (FixedSegment.steps run (FixedSegment.steps run2 tail)).weaken (by omega)
        (by omega)

#print axioms price_le
#print axioms blocks_le
#print axioms start_end
#print axioms walk_all

end Alias29.U2752.SignerLog.HT3Walk
