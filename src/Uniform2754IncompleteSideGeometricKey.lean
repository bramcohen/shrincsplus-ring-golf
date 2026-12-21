import Uniform2754IncompleteSideGeometric
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout.Backward
namespace Geometric

theorem massBound (a : _root_.Uniform2754.IncompleteRows.Primary) (M : ℕ → ℚ≥0)
    (q c : ℕ) (v : ℚ≥0)
    (limit : (a.scalar : ℚ) + ∑ e ∈ range (q+1-c), (a.p:ℚ)^e * (a.degree e:ℚ) ≤ (v:ℚ)) :
    a.mass M q c ≤ v * premium M q c a.p := by
  have bill : a.scalar + ∑ e ∈ range (q+1-c), a.p^e * a.degree e ≤ v := by
    exact_mod_cast limit
  refine le_trans ?_ (mul_le_mul_of_nonneg_right bill zero_le)
  rw [add_mul,sum_mul,Primary.mass]
  refine add_le_add le_rfl (sum_le_sum fun e he => ?_)
  have le : M (e+c) / a.p^e ≤ premium M q c a.p :=
    le_sup (f := fun j => M (j+c) / a.p^j) he
  refine le_trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ (pow_pos a.positive e)).mp le)
    zero_le) ?_
  exact le_of_eq (by ring)

structure Key (m L H d : ℕ) (p v : ℚ≥0) where
  positive : 0 < p
  prices : ℤ → ℚ
  mark : ∀ y ∈ Icc (0:ℤ) (2048-L),
    SidePair L y (markStep m p (envelope L H d y.toNat))
      (markStep m p (mirrorEnvelope L H d y)) finish ∅ (prices y)
  cap : ∑ y ∈ Icc (0:ℤ) (2048-L), prices y ≤ (v:ℚ)

theorem Key.offer {m L H d n q h c : ℕ} {p v : ℚ≥0} (T : Key m L H d p v)
    (len : 1 ≤ L) (age : m ≤ n) (ht : h ≤ H) (cap : c ≤ d)
    (width : (L:ℤ)*size h ≤ 2048) :
    ∃ a : _root_.Uniform2754.IncompleteRows.Primary, StartChoice n q L h c a ∧
      ∀ M, a.mass M q c ≤ v * premium M q c p := by
  obtain ⟨b,nn,Q⟩ := envelopeExists len ht cap width
  have pos : 0 < (p:ℚ) := T.positive
  have hb (y z) : 0 ≤ siteBound L h c (b y) y z := Grouped.ceilingNN _ (nn y) _ _
  have hF y := atLevelNN n (fun z => add_nonneg pos.le (hb y z))
  have hG y := atLevelNN n (markedNN pos (hb y))
  have flags : 0 ≤ startFlags n q L h c b p := by
    unfold startFlags bothFlags rightFlags
    exact sum_nonneg fun y _ => flagReplayNN _ _ _ _ _ _ _ (hF y) (hG y)
      (flagReplayNN _ _ _ _ _ _ _ (hF y) (hG y) finishNN _ _ _) _ _ _ _
  have degrees (e) : 0 ≤ startDegrees n q L h c e b := by
    unfold startDegrees bothDegrees rightDegrees
    exact sum_nonneg fun y _ => degreeReplayNN _ _ _ _ _ _ _ (hb y)
      (degreeReplayNN _ _ _ _ _ _ _ (hb y) (targetNN e) _ _ _) _ _ _ _
  let a : _root_.Uniform2754.IncompleteRows.Primary :=
    ⟨p,T.positive,⟨_,flags⟩,fun e => ⟨_,degrees e⟩⟩
  refine ⟨a,⟨b,nn,Or.inr ⟨le_rfl,b,nn,fun _ _ => le_rfl⟩⟩,fun M =>
    massBound a M q c v ?_⟩
  refine (combined (L := L) (h := h) (c := c) nn pos n q (range (q+1-c))).trans
    ((sum_le_sum fun y hy => ?_).trans T.cap)
  unfold bothFlags rightFlags
  rw [scanFlags,scanFlags]
  refine pairScan _ _ _ _ _ _ ?_ hy (flagOrder (hF y) (hG y)) (q+2)
  apply (T.mark y hy).lower
  · exact fun z hz live => markStepLe age pos (envelopeNN _ _ _ _) ((Q y hy z hz).1 live)
  exact fun z hz live => markStepLe age pos
    (fun u => envelopeNN _ _ _ _ (reflectSpot u)) ((Q y hy z hz).2 live)

#print axioms Key.offer
end Geometric
end Stem.Layout.Backward
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
