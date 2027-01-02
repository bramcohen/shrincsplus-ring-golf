import Uniform2752ReaderPreparation
import Uniform2752ReaderReplay

/-! Link the common tag law to both fields of the 2752 reader.
Positive usable keys must be covered, but zero-mass usable keys need
no active service. Unusable keys pay one. -/
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 10000
open CellChoice.Build KeyTail Final2754 Final2754P.Interval
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open Strong2754.Physical (decoderP)
open _root_.Uniform2752.Reader.Prep

variable {K Z : Type} [Fintype Z] [DecidableEq K]
    {keys : ProbComp K} (F : K → Failures) (T : Tags K Z)

/-- ε in the preparation, before the tag and tape draws. -/
def lostMass : ℚ := ∑ z ∈ univ.filter (fun z => ¬usable (F (T.key z))), T.p z

theorem lost_nn : 0 ≤ lostMass F T := sum_nonneg fun z _ => T.p_nn z

theorem lost_cast :
    castQ (lostMass F T) = ∑ z ∈ univ.filter (fun z => ¬usable (F (T.key z))),
      ENNReal.ofReal (T.p z : ℝ) := by
  unfold lostMass castQ
  rw [Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg (fun z _ => Rat.cast_nonneg.mpr (T.p_nn z))]

theorem lostMass_event (rep : T.Represents keys) :
    Pr[fun k => ¬usable (F k) | keys] = castQ (lostMass F T) := by
  rw [probEvent_eq_ev_ind, T.toLeaves.ev_eq rep, lost_cast F T, sum_filter]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : ¬usable (F (T.key z))
  · rw [ind_of hz, if_pos hz, mul_one]
  · rw [ind_of_not hz, if_neg hz, mul_zero]

theorem lostMass_eq_of_rep {Z' : Type} [Fintype Z'] (T' : Tags K Z')
    (rep : T.Represents keys) (rep' : T'.Represents keys) :
    lostMass F T = lostMass F T' := by
  have eq := (lostMass_event F T rep).symm.trans (lostMass_event F T' rep')
  unfold castQ at eq
  exact le_antisymm
    (Rat.cast_le.mp ((ENNReal.ofReal_le_ofReal_iff
      (Rat.cast_nonneg.mpr (lost_nn F T'))).mp eq.le))
    (Rat.cast_le.mp ((ENNReal.ofReal_le_ofReal_iff
      (Rat.cast_nonneg.mpr (lost_nn F T))).mp eq.ge))

theorem lost_small (rep : T.Represents keys) (law : Laws keys F) :
    lostMass F T ≤ 1/2^160 := by
  have h := usableMass keys F law
  rw [lostMass_event F T rep] at h
  exact Rat.cast_le.mp ((ENNReal.ofReal_le_ofReal_iff
    (show (0:ℝ) ≤ ((1/2^160 : ℚ) : ℝ) by positivity)).mp h)

theorem tag_total (rep : T.Represents keys)
    (hu : ∀ k, T.live k → usable (F k))
    (full : ∀ k, usable (F k) → 0 < T.mass k → T.live k) :
    ∑ b, T.w b = 1 - lostMass F T := by
  let a := T.amount (fun k => usable (F k)) (fun _ => 1)
  have unit : expectedValue keys a = 1 := by
    have one := ev_const keys (1 : ℝ≥0∞)
    rw [← one, T.toLeaves.ev_eq rep a, T.toLeaves.ev_eq rep (fun _ => 1)]
    refine sum_congr rfl fun z _ => ?_
    by_cases hp : T.p z = 0
    · simp [hp]
    have hl : 0 < T.mass (T.key z) := by
      refine lt_of_lt_of_le (lt_of_le_of_ne (T.p_nn z) (Ne.symm hp)) ?_
      exact single_le_sum (f := T.p) (fun i _ => T.p_nn i)
        (mem_filter.mpr ⟨mem_univ z, rfl⟩)
    have pay : a (T.key z) = 1 := by
      unfold a Tags.amount
      split
      · next hk =>
        have sum := (T.xi (T.key z)).3
        rw [Fintype.sum_option, T.xi_none_of_live (full _ hk hl), zero_add] at sum
        simp only [mul_one]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ =>
          Rat.cast_nonneg.mpr ((T.xi (T.key z)).pos (some b))), ← Rat.cast_sum, sum]
        simp
      · rfl
    rw [pay]
  unfold a at unit
  rw [T.expect rep _ _ hu, ← lost_cast F T] at unit
  simp only [mul_one] at unit
  rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => Rat.cast_nonneg.mpr (T.w_nn b)),
    ← Rat.cast_sum] at unit
  unfold castQ at unit
  have nn : 0 ≤ ∑ b, T.w b := sum_nonneg fun b _ => T.w_nn b
  rw [← ENNReal.ofReal_add (Rat.cast_nonneg.mpr (lost_nn F T)) (Rat.cast_nonneg.mpr nn),
    ← Rat.cast_add] at unit
  have e := congrArg ENNReal.toReal unit
  rw [ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (add_nonneg (lost_nn F T) nn)),
    ENNReal.toReal_one] at e
  have eq : lostMass F T + ∑ b, T.w b = 1 := by exact_mod_cast e
  exact eq_sub_of_add_eq (by rw [add_comm, eq])

/- Each slot fixes the service before the quote. Only its own key has
positive probability of using the tag. The absent tag has no service. -/
variable (Q : ℕ) (z : Option T.B → Slot (Q-2))

def tagValue (hu : ∀ k, T.live k → usable (F k)) (b : T.B) :=
  (z (some b)).chargeAt (F (T.tagKey b)) (hu _ (T.tag_live b))

theorem amount_eq (hu : ∀ k, T.live k → usable (F k)) (idle : (z none).service = none) :
    amount F Q T.xi (fun _ => z) =
      T.amount (fun k => usable (F k)) (tagValue F T Q z hu) := by
  funext k
  by_cases h : usable (F k)
  · rw [amount, dif_pos h, Tags.amount, if_pos h, avg, Fintype.sum_option]
    have hz : (z none).chargeAt (F k) h = 0 := by
      unfold Slot.chargeAt
      rw [idle]
    rw [hz, zero_mul, zero_add]
    refine sum_congr rfl fun b _ => ?_
    by_cases eq : T.tagKey b = k
    · subst k
      exact mul_comm _ _
    · have hw : (T.xi k).wt (some b) = 0 := by
        by_cases hl : T.live k
        · simp [Tags.xi, dif_pos hl, if_neg eq]
        · simp [Tags.xi, dif_neg hl, Tags.none_law]
      simp only [hw, Rat.cast_zero, ENNReal.ofReal_zero, zero_mul, mul_zero]
  · rw [amount, dif_neg h, Tags.amount, if_neg h]

theorem prepared_comparison (hu : ∀ k, T.live k → usable (F k))
    (idle : (z none).service = none) :
    Comparison point2752 F (fun k => paired (T.xi k) (Q-2))
      (fun _ i => (z i.1).input) (fun _ i => (z i.1).player i.2)
      (fun _ _ => 0) Q (T.amount (fun k => usable (F k)) (tagValue F T Q z hu))
        (fun _ => 0) := by
  rw [← amount_eq F T Q z hu idle]
  exact comparison_of_tags F Q T.xi (fun _ => z)

def restAt (hu : ∀ k, T.live k → usable (F k)) (b : T.B) :=
  let f := F (T.tagKey b)
  let s := z (some b)
  match s.service with
  | none => 0
  | some t => t.rest (s.selected f (hu _ (T.tag_live b)))
      (decodeLaw (decoderP point2752 s.input f))

def common (hu : ∀ k, T.live k → usable (F k)) :=
  castQ (lostMass F T) + ∑ b, castQ (T.w b) * restAt F T Q z hu b

theorem source_average (rep : T.Represents keys) (hu : ∀ k, T.live k → usable (F k))
    (full : ∀ k, usable (F k) → 0 < T.mass k → T.live k) (hq : 4 ≤ Q-2)
    (paid : ∀ b, ∃ s, (z (some b)).service = some s ∧ s.Four) :
    expectedValue keys (T.amount (fun k => usable (F k)) (tagValue F T Q z hu)) =
      common F T Q z hu + castQ (credit (lostMass F T)) := by
  rw [T.expect rep _ _ hu, ← lost_cast F T]
  have splitFee (b : T.B) :
      tagValue F T Q z hu b = restAt F T Q z hu b + castQ (4*floorQ) := by
    obtain ⟨s, e, h⟩ := paid b
    simp only [tagValue, Slot.chargeAt, restAt, e]
    rw [s.value_split hq h, add_comm]
  have total : (∑ b, ENNReal.ofReal (T.w b : ℝ)) * castQ (4 * floorQ) =
      castQ (credit (lostMass F T)) := by
    unfold castQ credit
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => Rat.cast_nonneg.mpr (T.w_nn b)),
      ← Rat.cast_sum, tag_total F T rep hu full, mul_comm, ← ENNReal.ofReal_mul
        (Rat.cast_nonneg.mpr (show (0:ℚ) ≤ 4*floorQ by decide +kernel)), ← Rat.cast_mul]
  simp only [splitFee, mul_add, sum_add_distrib, ← sum_mul, total]
  rw [← add_assoc] <;> rfl

theorem prepared_top (rep : T.Represents keys) (hu : ∀ k, T.live k → usable (F k))
    (full : ∀ k, usable (F k) → 0 < T.mass k → T.live k) (law : Laws keys F)
    (low : 380724 ≤ Q) (hi : Q-2 ≤ 2^127)
    (paid : ∀ b, ∃ s, (z (some b)).service = some s ∧ s.Four)
    {actual installed : ℝ≥0∞}
    (transfer : actual ≤ castQ floorQ + castQ biasFactor * installed)
    (path : installed ≤ common F T Q z hu + castQ (debit (Q-6) (lostMass F T))) :
    actual ≤ castQ biasFactor *
      expectedValue keys (T.amount (fun k => usable (F k)) (tagValue F T Q z hu)) :=
  top_of_path (by omega : Q-6 ≤ 2^127) (lost_nn F T) (lost_small F T rep law)
    transfer path (source_average F T Q z rep hu full (by omega) paid).symm.le

end
#print axioms lostMass_event
#print axioms lostMass_eq_of_rep

end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
