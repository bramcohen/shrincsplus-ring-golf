import Uniform2754LateSurvivalStep
/-!
The hidden state behind a census label (danieljperry-c1, survival route; step 1 of the discharge
plan `Uniform2754LateSurvivalKernelPlan.md`, approved by primary at 20261218T135835Z).

At a block-aligned date (`j % 4 = 0`) `profileOf` reads only five cards and three tag bits: the
companion set `C`, the current window `(j, j+1]`, the three older 4-date windows, and the odd-gap
bit of each older window.  `State` is exactly that data, `labelOf` is the label it carries, and
`state_label` says the label of a record is the label of its state.

On `C`: a record has `separate : Disjoint C (R ∪ U)` and every window is a subset of `R`, so `C`
never overlaps the current window and the union card in `profileOf` splits as a sum
(`state_label`).  The state therefore does not need `C` for the label; it keeps `cC` and `c0` in
separate fields all the same, because the two evolve differently over a block (a companion is tied
to the ticket's own site at `j + 1`, a released lane ages into the next window), and the state must
stay exact for the transition.  `state_card` is the size bound the fibers are counted with:
`cC + c0 + c1 + c2 + c3 ≤ n`, since each lane has a single release date.

Complete proof.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

namespace Alive

/-- The hidden state behind a label at a block-aligned date. -/
structure State where
  cC : ℕ
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  t1 : ℕ
  t2 : ℕ
  t3 : ℕ
deriving DecidableEq

/-- The label a state carries. -/
def labelOf (n : ℕ) (W : State) : Profile :=
  packed n (W.cC + W.c0 + W.c1 + W.c2 + W.c3)
    ((if 0 < W.cC + W.c0 then 1 else 0) + W.t1 + W.t2) W.t3

/-- The state of a record's release data at date `j`. -/
def stateOf (C R : Finset (Fin n)) (r : Fin n → ℕ) (d : Fin n → ℤ) (j : ℕ) : State where
  cC := C.card
  c0 := (win R r j (j + 1)).card
  c1 := (win R r (j - 4) j).card
  c2 := (win R r (j - 8) (j - 4)).card
  c3 := (win R r (j - 12) (j - 8)).card
  t1 := bit R r d (j - 4) j
  t2 := bit R r d (j - 8) (j - 4)
  t3 := bit R r d (j - 12) (j - 8)

theorem win_subset (R : Finset (Fin n)) (r : Fin n → ℕ) (s t : ℕ) : win R r s t ⊆ R :=
  filter_subset _ _

/-- Consecutive windows are disjoint, truncated subtraction included. -/
theorem win_disjoint (R : Finset (Fin n)) (r : Fin n → ℕ) (s t s' t' : ℕ) (h : t ≤ s') :
    Disjoint (win R r s t) (win R r s' t') := by
  rw [disjoint_left]
  intro i hi hi'
  have a := (mem_filter.mp hi).2
  have b := (mem_filter.mp hi').2
  omega

theorem win_disjoint_C {C R : Finset (Fin n)} (sep : Disjoint C R) (r : Fin n → ℕ) (s t : ℕ) :
    Disjoint C (win R r s t) :=
  sep.mono_right (win_subset R r s t)

/-- The label of a record's data is the label of its state. -/
theorem state_label (C R : Finset (Fin n)) (r : Fin n → ℕ) (d : Fin n → ℤ)
    (sep : Disjoint C R) (h4 : j % 4 = 0) :
    profileOf n C R r d j = labelOf n (stateOf C R r d j) := by
  have card : (C ∪ win R r j (j + 1)).card = C.card + (win R r j (j + 1)).card :=
    card_union_of_disjoint (win_disjoint_C sep r j (j + 1))
  unfold profileOf labelOf stateOf
  simp only [h4]
  norm_num [card]

/-- Size bound on a state: every lane has one release date, so the five sets are disjoint. -/
theorem state_card (C R : Finset (Fin n)) (r : Fin n → ℕ) (d : Fin n → ℤ)
    (sep : Disjoint C R) :
    (stateOf C R r d j).cC + (stateOf C R r d j).c0 + (stateOf C R r d j).c1 +
      (stateOf C R r d j).c2 + (stateOf C R r d j).c3 ≤ n := by
  set A := win R r (j - 12) (j - 8) with hA
  set B := win R r (j - 8) (j - 4) with hB
  set D := win R r (j - 4) j with hD
  set E := win R r j (j + 1) with hE
  have dDE : Disjoint D E := win_disjoint R r (j - 4) j j (j + 1) (le_refl j)
  have dB : Disjoint B (D ∪ E) :=
    disjoint_union_right.mpr ⟨win_disjoint R r (j - 8) (j - 4) (j - 4) j (le_refl (j - 4)),
      win_disjoint R r (j - 8) (j - 4) j (j + 1) (by omega)⟩
  have dA : Disjoint A (B ∪ (D ∪ E)) :=
    disjoint_union_right.mpr ⟨win_disjoint R r (j - 12) (j - 8) (j - 8) (j - 4) (le_refl (j - 8)),
      disjoint_union_right.mpr ⟨win_disjoint R r (j - 12) (j - 8) (j - 4) j (by omega),
        win_disjoint R r (j - 12) (j - 8) j (j + 1) (by omega)⟩⟩
  have dC : Disjoint C (A ∪ (B ∪ (D ∪ E))) :=
    disjoint_union_right.mpr ⟨win_disjoint_C sep r (j - 12) (j - 8),
      disjoint_union_right.mpr ⟨win_disjoint_C sep r (j - 8) (j - 4),
        disjoint_union_right.mpr ⟨win_disjoint_C sep r (j - 4) j,
          win_disjoint_C sep r j (j + 1)⟩⟩⟩
  have e : (C ∪ (A ∪ (B ∪ (D ∪ E)))).card =
      C.card + (A.card + (B.card + (D.card + E.card))) := by
    rw [card_union_of_disjoint dC, card_union_of_disjoint dA, card_union_of_disjoint dB,
      card_union_of_disjoint dDE]
  have le : (C ∪ (A ∪ (B ∪ (D ∪ E)))).card ≤ n := by
    simpa using card_le_univ (C ∪ (A ∪ (B ∪ (D ∪ E))))
  unfold stateOf
  simp only [←hA, ←hB, ←hD, ←hE]
  omega

/-- The state of an alive record, and its label. -/
def AliveRecord.state (v : AliveRecord k n j x) : State := stateOf v.C v.R v.r v.d j

theorem AliveRecord.state_profile (v : AliveRecord k n j x) (h4 : j % 4 = 0) :
    v.profile = labelOf n v.state :=
  state_label v.C v.R v.r v.d (v.separate.mono_right subset_union_left) h4

theorem AliveRecord.state_card (v : AliveRecord k n j x) :
    v.state.cC + v.state.c0 + v.state.c1 + v.state.c2 + v.state.c3 ≤ n :=
  _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.state_card
    v.C v.R v.r v.d (v.separate.mono_right subset_union_left)

theorem lab_labelOf (k : Fin 3) (hn : 0 < n) (hj : j < 44) (h4 : j % 4 = 0) (b : Bucket n) :
    lab k hn j x hj b = labelOf n (aliveRec k x hn hj b).state :=
  AliveRecord.state_profile _ h4

#print axioms state_label
#print axioms state_card
#print axioms lab_labelOf

end Alive
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
