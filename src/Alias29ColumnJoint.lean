import Alias29ColumnPotential
namespace Short2755.Primary.RootGame.Alias29.External.Stopped
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000

structure Witness (x : ℚ) (q : ℕ) (amount : ℝ≥0∞) where
  S : Type
  finite : Fintype S
  law : @Law S finite
  hist : @History S finite law x q
  reward : S → ℚ
  covers : amount ≤ ENNReal.ofReal (law.ev reward:ℝ)
  terminal : ∀ i, reward i ≤ (hist.frame q).alarm i + (1-(hist.frame q).surv i)
theorem Witness.le {x : ℚ} {q : ℕ} {a : ℝ≥0∞} (h : Witness x q a)
    (lo : floorQ ≤ x) (hi : x ≤ 1) : a ≤ ENNReal.ofReal (cost x q:ℝ) := by
  letI := h.finite
  exact h.covers.trans (ENNReal.ofReal_le_ofReal ((Rat.cast_le (K:=ℝ)).mpr
    (h.hist.pay lo hi h.reward h.terminal)))

variable {D Msg : Type} [DecidableEq Msg] (g : Game D) (adv : Adv Salt Msg D) (q L : ℕ) (w : Row)
abbrev Aux (D Msg : Type) := List D → List D → St Salt Msg D → ℝ≥0∞
variable (aux : Aux D Msg)
def joint (b e : List D) (t : St Salt Msg D) :=
  if detBad g.covered t.core then (1:ℝ≥0∞) else aux b e t
def main (b e : List D) (t : St Salt Msg D) :=
  if seenMain g.covered (b++e) t then (1:ℝ≥0∞) else aux b e t
def Fixed (b e : List D) := Witness (price g (b++e)) q
    (expectedValue (run (config g) adv q L (initSt b e)) (main g aux b e))

theorem perTapeJoint (b e : List D) (hb : b.length = L) (he : e.length = w.cap)
    (small : ∀ t, aux b e t ≤ 1) (pay : Fixed g adv q L aux b e) :
    expectedValue (run (config g) adv q L (initSt b e)) (joint g aux b e) ≤
    expectedValue (run (config g) adv q L (initSt b e)) (fun t => ENNReal.ofReal
      ((cost (price g (b++e)) q + leave g.covered q w.cap b e t.core.early.length:ℚ):ℝ)) := by
  have p (t : St Salt Msg D) (ht : t ∈ support (run (config g) adv q L (initSt b e))) :
      joint g aux b e t ≤ main g aux b e t +
        ENNReal.ofReal (leave g.covered q w.cap b e t.core.early.length:ℝ) := by
    have z := Counter92.point (config g) g.covered g.mono q L w.cap adv b e hb he t ht
    unfold joint main
    by_cases a : detBad g.covered t.core
    · rw [if_pos a]
      rw [ind_of a] at z
      refine z.trans (add_le_add ?_ le_rfl)
      split
      next i => exact (ind_of i).le
      next i => exact (ind_of_not i).trans_le bot_le
    rw [if_neg a]
    apply le_trans _ le_self_add
    split
    · exact small t
    · exact le_rfl
  obtain ⟨lo,hi,_⟩ := rates g (b++e)
  refine (expectedValue_mono_of_support p).trans ?_
  rw [expectedValue_add]
  refine (add_le_add (Witness.le pay lo hi) le_rfl).trans ?_
  simp only [Rat.cast_add,ENNReal.ofReal_add (Rat.cast_nonneg.mpr (bounds lo hi q).1)
    (Rat.cast_nonneg.mpr (leaveNN g.covered q w.cap b e _)),expectedValue_add,ev_const,le_refl]
#print axioms perTapeJoint
end
end Short2755.Primary.RootGame.Alias29.External.Stopped
