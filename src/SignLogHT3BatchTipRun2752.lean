import SignLogHT3BatchTipStep2752

/-!
The whole tip phase of the second pass (docs/reduction/SignLogHT3WalkReturnPlan2752.md,
"Descent design"): from the seek of tip `f` in mode one, every tip `412..f` is filled to `cap`
and finished, ending at the seek of frame 411. Each remaining record is charged its first-pass
`recCost` (so the residual first-pass `recLeft` pays for it) and each tip a static 90 for the
seek and `finish_tip` (`25 + 13·5`).

* `tipBlocks f c = Σ_{412 ≤ j ≤ f} (cap j - c j)`, `tipPrice f c = Σ_{412 ≤ j ≤ f} (recLeft (cap j) (c j) + 90)`.
* `Snap.tips` : the run, ending in any continuation from `Snap` at 411 with join counts unchanged.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

variable {im : Image} {b : Word} {r : MachineState} {M : Nat → Nat}
variable {st : Nat → Nat} {cur : Nat → Word}

def tipSet (f : Nat) : Finset Nat := Finset.Ico 412 (f+1)
def tipBlocks (f : Nat) (c : Nat → Nat) : Nat := ∑ j ∈ tipSet f, (cap j - c j)
def tipPrice (f : Nat) (c : Nat → Nat) : Nat := ∑ j ∈ tipSet f, (recLeft (cap j) (c j) + 90)

theorem tipSet_succ {f : Nat} (lo : 412 ≤ f + 1) (g : Nat → Nat) :
    ∑ j ∈ tipSet (f+1), g j = (∑ j ∈ tipSet f, g j) + g (f+1) := by
  unfold tipSet; exact Finset.sum_Ico_succ_top lo g

theorem cap_tip {j : Nat} (hj : 412 ≤ j) : cap j = 5 := by
  unfold cap; split_ifs <;> omega

theorem tipSet_411 (g : Nat → Nat) : ∑ j ∈ tipSet 411, g j = 0 := by
  unfold tipSet; simp

theorem Snap.tips (seek : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (batch : CodeAt im (TopSeek.loc b 159) TopBatch.code) (hash : Hash)
    (post : MachineState → Prop) (B K : Nat) (c₀ : Nat → Nat)
    (cont : ∀ c q u, Snap b r M 411 c st cur q u → (∀ j, j < 412 → c j = c₀ j) →
      (∀ j, 411 < j → j < 824 → c j = cap j) → FixedSegment im hash post u B K) :
    ∀ f c q s, Snap b r M f c st cur q s → (∀ j, j < 412 → c j = c₀ j) →
      (∀ j, f < j → j < 824 → c j = cap j) →
      FixedSegment im hash post s (tipBlocks f c + B) (tipPrice f c + K) := by
  intro f
  induction f with
  | zero => intro c q s h; exact absurd h.lo (by omega)
  | succ f ihf =>
    intro c q s h hc hfull
    by_cases base : f + 1 = 411
    · have h' := h; rw [base] at h'
      unfold tipBlocks tipPrice; rw [base, tipSet_411, tipSet_411]
      simpa using cont c q s h' hc (fun j a b' => hfull j (by omega) b')
    have lo : 412 ≤ f + 1 := by have := h.lo; omega
    have mem : f + 1 ∈ tipSet (f+1) := by unfold tipSet; exact Finset.mem_Ico.mpr ⟨lo, by omega⟩
    suffices key : ∀ d c q s, cap (f+1) - c (f+1) = d → Snap b r M (f+1) c st cur q s →
        (∀ j, j < 412 → c j = c₀ j) → (∀ j, f + 1 < j → j < 824 → c j = cap j) →
        FixedSegment im hash post s (tipBlocks (f+1) c + B) (tipPrice (f+1) c + K) from
      key _ c q s rfl h hc hfull
    intro d
    induction d with
    | zero =>
      intro c q s hd h hc hfull
      have full : c (f+1) = cap (f+1) := by
        have := h.heap.bound (f+1) (by omega) h.hi; omega
      obtain ⟨u, n, run, hn, h'⟩ := h.finish seek batch lo full
      rw [Nat.add_sub_cancel] at h'
      have tail := ihf c u u h' hc (fun j a b' => by
        by_cases e : j = f + 1
        · rw [e]; exact full
        · exact hfull j (by omega) b')
      have e1 := tipSet_succ lo (fun j => cap j - c j)
      have e2 := tipSet_succ lo (fun j => recLeft (cap j) (c j) + 90)
      have c5 : cap (f+1) = 5 := cap_tip lo
      unfold tipBlocks tipPrice at tail ⊢
      rw [e1, e2]
      exact (FixedSegment.steps run tail).weaken (by omega) (by omega)
    | succ d ihd =>
      intro c q s hd h hc hfull
      have room : c (f+1) < cap (f+1) := by omega
      obtain ⟨v, o, seg, ho, h'⟩ := h.insert seek tips twins lo room hash
      have tail := ihd _ q v (by rw [Function.update_self]; omega) h'
        (fun j hj => by rw [Function.update_of_ne (by omega)]; exact hc j hj)
        (fun j a b' => by rw [Function.update_of_ne (by omega)]; exact hfull j a b')
      have e1 := sum_update' (tipSet (f+1)) (fun i x => cap i - x) c mem (c (f+1) + 1)
      have e2 := sum_update' (tipSet (f+1)) (fun i x => recLeft (cap i) x + 90) c mem (c (f+1) + 1)
      have r1 : recLeft (cap (f+1)) (c (f+1)) = recLeft (cap (f+1)) (c (f+1) + 1) + recCost (c (f+1)) := by
        unfold recLeft; rw [recSum_succ]; have := recSum_mono (Nat.succ_le_of_lt room)
        rw [recSum_succ] at this; omega
      unfold tipBlocks tipPrice at tail ⊢
      unfold recCost at r1
      exact (seg.bind (fun t e => e ▸ tail)).weaken (by omega) (by omega)

#print axioms Snap.tips

end Alias29.U2752.SignerLog.HT3Walk
