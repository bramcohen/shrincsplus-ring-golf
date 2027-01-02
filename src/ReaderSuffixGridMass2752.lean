import ReaderConcretePopulation2752
import ReaderSourceObservation2752

/-! SuffixGridMass2752. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 250000
set_option exponentiation.threshold 10000

namespace Uniform2752.Reader.ConcretePopulation
open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Windows (castQ biasFactor)
open Short2755.Primary.RootGame.Alias29.External.Stopped (config)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins Starts DigTab Salt tab)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable)
open _root_.Alias29.U2754.Images (RawTable Bank)
open _root_.Alias29.U2752 (SignerLog legacy2752)
open _root_.Uniform2752.Reader.Prep (Draw Tags)
open _root_.Uniform2752.Reuse.Mask (productFail L2752 W2752)
open _root_.Uniform2752.Reuse.Mask.LogRows (Ut₀ Us₀ Ub₀ Uo₀)
open _root_.Uniform2752.Reader.PaidCylinder (paidBase)
open _root_.Uniform2752.Reader.ForwardLeaves (forwardLeaves tagInputs2752)
open _root_.Uniform2752.Reader.KernelMatch (rowBase oldEligible)
open _root_.Uniform2752.Reader.ConcreteKernel
  (DecodedKernel liftedMemberTab2752 liftedMove2752 tagRow_of_perm obsHead_of_perm
   idle_of_perm rowCount_card_of_perm)
open _root_.Uniform2752.Reader.MenuMaskStable
  (replaceTableSlot columnLaw_of_fiber_shift liftedRoom_of_columnLaw)
open _root_.Uniform2752.Reader.SourceObservation (gridTag)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (PairGrid PhysicalTag)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Tp)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open scoped ENNReal Classical BigOperators
noncomputable section

namespace ConcretePopulationSpec
variable {a : Adversary SignerLog.sub.sizes} {Q : ℕ}
  {input : ShrincsGolf.Input legacy2752.sizes .sign}
  {sel : (forwardLeaves (domain a Q) (bank a Q)
      (paidBase (bank a Q) input)).2.2.LiveLeaf
    (fun k => usable (productFail (L2752 (domain a Q))
      (W2752 (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input))) k)) → Draw}
  {panels : (tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
      (paidBase (bank a Q) input) sel).T.B →
    PhysicalTag SignerLog.sub.sizes Empty}
  (S : ConcretePopulationSpec a Q input sel panels)

attribute [local irreducible] Bank.book

open _root_.Uniform2752.Reader.SourceObservation (gridObs observation_count)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
  (ReaderAtom atomLaw gameAt optionsAt tag_total lostMass)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ev_const)

private theorem total_obs {I Y : Type} [Fintype Y] (X : Finset I)
    (obs : I → Y) (p : ProbComp Y) (d w : ℚ) (hd : 0 < d) (hw : 0 ≤ w)
    (h : ∀ y, castQ (((X.filter fun i => obs i = y).card : ℚ) / d) =
      castQ w * Pr[= y | p]) : (X.card : ℚ) = w * d := by
  have one := ev_const p (1 : ℝ≥0∞)
  rw [expectedValue_def, tsum_fintype] at one
  simp only [mul_one] at one
  have eq : castQ ((X.card : ℚ) / d) = castQ w := by
    rw [Finset.card_eq_sum_card_fiberwise (fun j _ => mem_univ (obs j)),
      Nat.cast_sum, Finset.sum_div]
    calc
      _ = ∑ y, castQ (((X.filter fun i => obs i = y).card : ℚ) / d) := by
        unfold castQ
        rw [Rat.cast_sum]
        apply ENNReal.ofReal_sum_of_nonneg
        intro y _
        exact Rat.cast_nonneg.mpr (div_nonneg (Nat.cast_nonneg _) hd.le)
      _ = ∑ y, castQ w * Pr[= y | p] := sum_congr rfl fun y _ => h y
      _ = _ := by rw [← mul_sum, one, mul_one]
  apply (div_eq_iff hd.ne').mp
  have realEq := congrArg ENNReal.toReal eq
  unfold castQ at realEq
  rw [ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (div_nonneg (Nat.cast_nonneg _) hd.le)),
      ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr hw)] at realEq
  exact Rat.cast_injective realEq

private theorem tags_complete {Ω B : Type} [Fintype Ω] [Fintype B]
    (tag : PairGrid Ω → Option B) (us : Ω → Prop) (w : B → ℚ) (loss : ℚ)
    (sumw : ∑ b, w b = 1 - loss)
    (count : (Fintype.card {x // ¬ us x} : ℚ) = loss * Fintype.card Ω)
    (off : ∀ i : PairGrid Ω, ¬ us i.1 → tag i = none)
    (mass : ∀ b, ((univ.filter fun i => tag i = some b).card : ℚ) =
      w b * ((Fintype.card Ω : ℚ) * (2^128 * 2^128)))
    (i : PairGrid Ω) : tag i = none ↔ ¬ us i.1 := by
  let A := univ.filter fun j => tag j ≠ none
  let U := univ.filter fun j : PairGrid Ω => us j.1
  have sub : A ⊆ U := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, Classical.byContradiction fun h => (mem_filter.mp hj).2 (off j h)⟩
  have ca : (A.card : ℚ) = (1 - loss) * ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) := by
    have empty : A.filter (fun j => tag j = none) = ∅ := by
      ext j
      simp [A]
    rw [Finset.card_eq_sum_card_fiberwise (fun j _ => mem_univ (tag j)),
      Nat.cast_sum, Fintype.sum_option, empty, card_empty, Nat.cast_zero, zero_add,
      ← sumw, sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [← mass b]
    have eq : A.filter (fun j => tag j = some b) = univ.filter (fun j => tag j = some b) := by
      ext j
      simp only [A, mem_filter, mem_univ, true_and]
      exact ⟨And.right, fun h => ⟨by rw [h]; simp, h⟩⟩
    rw [eq]
  have cu : (U.card : ℚ) = (1 - loss) * ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) := by
    have prod : U = (univ.filter us) ×ˢ (univ : Finset (Fin (2^128) × Fin (2^128))) := by
      ext j
      simp [U]
    rw [Fintype.card_subtype] at count
    have split := congrArg (fun n : ℕ => (n : ℚ))
      (card_filter_add_card_filter_not (s := univ) us)
    simp only [Nat.cast_add, card_univ, count] at split
    rw [prod, card_product, card_univ, Fintype.card_prod, Fintype.card_fin]
    push_cast
    rw [show ((univ.filter us).card : ℚ) = (1 - loss) * Fintype.card Ω by linarith]
    ring
  have eq := eq_of_subset_of_card_le sub (le_of_eq (Nat.cast_injective (cu.trans ca.symm)))
  refine ⟨fun h hu => ?_, off i⟩
  have hi : i ∈ U := mem_filter.mpr ⟨mem_univ _, hu⟩
  rw [← eq] at hi
  exact (mem_filter.mp hi).2 h

theorem gridTag_eq_none_iff_unusable (i : PairGrid (S.P.space (Q - 6))) :
    gridTag (tg a Q input sel).T a (domain a Q) Q (Fin S.dk.N)
      S.P S.tagRow i = none ↔ ¬ S.B.usable i.1 := by
  letI : Nonempty (Fin S.dk.N) := S.neFin
  letI : Nonempty (S.P.space (Q - 6)) := S.neSpace
  let t := tg a Q input sel
  refine tags_complete (gridTag t.T a (domain a Q) Q (Fin S.dk.N) S.P S.tagRow)
    S.B.usable t.T.w (lostMass (F a Q input) t.T)
    (tag_total (F a Q input) t.T t.rep_tags t.hu t.full) S.count S.idle_of_unusable ?_ i
  intro b
  let z := slots t.T a Q panels b
  exact total_obs _ (gridObs t.T a (domain a Q) Q (Fin S.dk.N) S.P S.obsHead)
    (atomLaw (Q - 2) (gameAt (F a Q input) t.T Q z t.hu b)
      (optionsAt (F a Q input) t.T Q z b))
    ((Fintype.card (S.P.space (Q - 6)) : ℚ) * (2^128 * 2^128)) (t.T.w b)
    (by positivity) (t.T.w_nn b)
    (observation_count (F a Q input) t.T a (domain a Q) Q (Fin S.dk.N) S.P
      z t.hu S.tagRow S.obsHead (S.rowCount b) S.hRows b)

def usableEta {Ω : Type} (Us : Ω → Prop) (η : Ω → Half → Half → Prop)
    (ω : Ω) (x y : Half) : Prop := Us ω ∧ η ω x y

theorem usableEta_eq_of_usable {Ω : Type} {Us : Ω → Prop} (η : Ω → Half → Half → Prop)
    (ω : {ω // Us ω}) (x y : Half) : usableEta Us η ω.val x y = η ω.val x y :=
  propext ⟨And.right, fun h => ⟨ω.property, h⟩⟩

theorem usableEta_idle (η : S.P.space (Q - 6) → Half → Half → Prop)
    (i : PairGrid (S.P.space (Q - 6)))
    (h : gridTag (tg a Q input sel).T a (domain a Q) Q (Fin S.dk.N)
      S.P S.tagRow i = none) : ¬ usableEta S.B.usable η i.1 i.2.1 i.2.2 :=
  fun he => (S.gridTag_eq_none_iff_unusable i).mp h he.1

#print axioms gridTag_eq_none_iff_unusable
#print axioms usableEta_eq_of_usable
#print axioms usableEta_idle
end ConcretePopulationSpec
end
end Uniform2752.Reader.ConcretePopulation
