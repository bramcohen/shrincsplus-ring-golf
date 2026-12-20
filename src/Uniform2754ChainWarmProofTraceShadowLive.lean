import Uniform2754ChainWarmProofTraceShadowStream

namespace WarmCore.Intake.Shadow
open Finset LinearRow Token

/-- Quantification shared by the two guards. -/
def checkDomain (q : ℕ) (test : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  (List.range (q+1)).all fun k =>
    (List.range (q-k+1)).all fun i =>
      (List.range (q-k-i+1)).all fun g =>
        (List.range (min i 1+1)).all fun F =>
          (List.range (min g 1+1)).all fun G => test k i g F G

theorem checkDomain_iff (q : ℕ) (test : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) :
    checkDomain q test = true ↔ ∀ k i g F G, Valid q k i g F G → test k i g F G = true := by
  simp only [checkDomain, List.all_eq_true, List.mem_range]
  constructor
  · intro H k i g F G hv
    unfold Valid at hv
    exact H k (by omega) i (by omega) g (by omega) F (by omega) G (by omega)
  · intro H k hk i hi g hg F hF G hG
    exact H k i g F G (by unfold Valid; omega)

/-- Live-count readout. The first flag is subject to eligibility. -/
def liveRow (q k : ℕ) : LinearRow Cell :=
  batch (fun i => batch (fun g => batch (fun c => batch (fun F =>
    batch (fun G => batch (fun C =>
      atom ⟨k,i,g,c,F,G,C⟩ (if i < F then 0 else 1) (by split <;> simp))
      (min c 1+1)) (min g 1+1)) 2) (q-k-i-g+1)) (q-k-i+1)) (q-k+1)

def liveTotal (W : Occupancy) (q k : ℕ) : ℕ :=
  ∑ i ∈ range (q-k+1), ∑ g ∈ range (q-k-i+1), ∑ c ∈ range (q-k-i-g+1),
    ∑ F ∈ range 2, ∑ G ∈ range (min g 1+1), ∑ C ∈ range (min c 1+1),
      if i < F then 0 else W k i g c F G C

theorem eval_liveRow (S : Stream) (k : ℕ) (hk : k ≤ S.q) :
    (liveRow S.q k).eval (S.stateAt 6) = (liveTotal (S.W 6) S.q k : ℚ) := by
  simp only [liveRow, eval_batch, eval_atom, liveTotal, Nat.cast_sum]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro g hg
  apply sum_congr rfl
  intro c hc
  apply sum_congr rfl
  intro F hF
  apply sum_congr rfl
  intro G hG
  apply sum_congr rfl
  intro C hC
  simp only [mem_range] at hi hg hc hF hG hC
  have hv : InLoad S.q k i g c F G C := by unfold InLoad Valid; omega
  simp only [Stream.stateAt, le_refl, if_true, Cell.get, restrictW, if_pos hv]
  split <;> simp

namespace Stream
variable {S : Stream} {D : ℕ → Cube}

theorem Checked.live (H : S.Checked D) {N : ℕ} (hq : S.q ≤ N) {L : ℚ}
    (hL : 1 < L) (hlate : L ≤ S.late) (k : ℕ) (hk : k ≤ S.q) :
    (liveTotal (S.W 6) S.q k : ℚ) ≤ inflation L ^ 13 *
      (liveRow S.q k).eval (fun z => evalK N S.p S.q z.size
        (formalRun (machineRow N S.ratio H.one_le D) N S.seed 6 z)) := by
  rw [← eval_liveRow S k hk]
  exact (H.rounded hq).gross_six hq S.p S.seed hL hlate
    (div_nonneg (sub_nonneg.mpr (by exact_mod_cast S.hu.le)) (Nat.cast_nonneg _))
    S.seed_nonneg (liveRow S.q k)

#print axioms Checked.live
end Stream
end WarmCore.Intake.Shadow
