import Uniform2754IncompleteSideEnvelope
import Uniform2754IncompleteSideMixed
import Uniform2754IncompleteSidePricing
import Uniform2754IncompleteSideKeyMono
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

def markStep (m : ℕ) (p : ℚ) (B : Spot → ℚ) :=
  flagStep (atLevel m (fun z => p+B z)) (atLevel m (markedFee p B))

variable {m n : ℕ} {p : ℚ} {B C : Spot → ℚ} {z : Spot}

private theorem levelLe {F G : Spot → ℚ} (age : m ≤ n) (nn : 0 ≤ G z) (le : F z ≤ G z) :
    atLevel n F z ≤ atLevel m G z := by
  unfold atLevel
  split_ifs <;> first | assumption | exact le_rfl | omega

theorem markStepLe (age : m ≤ n) (pos : 0 < p) (nn : ∀ z, 0 ≤ C z) (le : B z ≤ C z)
    (v : Flags → ℚ) (hv : ∀ a, 0 ≤ v a) : markStep n p B z v ≤ markStep m p C z v := by
  intro a
  unfold markStep flagStep
  refine add_le_add (mul_le_mul_of_nonneg_right (levelLe age
    (add_nonneg pos.le (nn z)) (add_le_add le_rfl le)) (hv a)) ?_
  split
  · exact le_rfl
  refine mul_le_mul_of_nonneg_right (levelLe age (markedNN pos nn z) ?_) (hv _)
  unfold markedFee
  split
  · exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (div_le_div_of_nonneg_right le pos.le)) (GapEdges.aliasNN _)
  exact le_rfl

theorem degreeStepLe (age : m ≤ n) (nn : 0 ≤ C z) (le : B z ≤ C z)
    (v : ℕ → ℚ) (hv : ∀ a, 0 ≤ v a) : degreeStep n B z v ≤ degreeStep m C z v := by
  intro i
  unfold degreeStep
  split_ifs
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right le (hv i))
  · omega
  · exact add_nonneg (hv _) (mul_nonneg nn (hv i))
  exact le_rfl

#print axioms markStepLe
#print axioms degreeStepLe

open _root_.Uniform2754.SideEval

def envelope (L H d stop : ℕ) (z : Spot) : ℚ :=
  (paid L stop z.1 z.2.toNat H 0 d : ℚ) / 2048

theorem envelopeNN (L H d stop : ℕ) (z : Spot) : 0 ≤ envelope L H d stop z := by
  unfold envelope
  positivity

theorem quotedBound {L h c H d stop : ℕ} {b : ℕ → Spot → ℚ} (ht : h ≤ H)
    (cap : c ≤ d) (Q : Quoted L h c stop b) (z : Spot) (mem : z ∈ slotsHere 1 11)
    (live : intervals.right z ≤ (stop:ℤ)) :
    siteBound L h c b stop z ≤ envelope L H d stop z := by
  apply (le_div_iff₀ (by norm_num : (0:ℚ) < 2048)).2
  exact (Q.2 z mem live).trans (Nat.cast_le.mpr (paidMono _ _ _ _ _ _ ht cap))

def mirrorEnvelope (L H d : ℕ) (y : ℤ) (z : Spot) : ℚ :=
  envelope L H d (2048-y.toNat-L) (reflectSpot z)

theorem envelopeExists {L h c H d : ℕ} (len : 1 ≤ L) (ht : h ≤ H)
    (cap : c ≤ d) (width : (L:ℤ)*size h ≤ 2048) :
    ∃ b : Threshold, (∀ y i z, 0 ≤ b y i z) ∧
      ∀ y ∈ Icc (0:ℤ) (2048-L), ∀ z ∈ slotsHere 1 11,
        (intervals.right z ≤ y → siteBound L h c (b y) y z ≤ envelope L H d y.toNat z) ∧
        ((intervals.flip 2048).right z ≤ 2048-y-L →
          siteBound L h c (b y) y z ≤ mirrorEnvelope L H d y z) := by
  let S := Icc (0:ℤ) (2048-L)
  have ex : ∀ y : ℤ, ∃ b : ℕ → Spot → ℚ, (∀ i z, 0 ≤ b i z) ∧
      (y ∈ S → Quoted L h c y.toNat b ∧ Quoted L h c (2048-y.toNat-L) (reverseThreshold b)) := by
    intro y
    by_cases hy : y ∈ S
    · obtain ⟨lo,hi⟩ := mem_Icc.mp hy
      obtain ⟨b,l,r⟩ := splitQuote L h c y.toNat (2048-y.toNat-L) width (by omega)
      exact ⟨b,l.1,fun _ => ⟨l,r⟩⟩
    exact ⟨fun _ _ => 0,fun _ _ => le_rfl,fun h => (hy h).elim⟩
  choose b nn quotes using ex
  refine ⟨b,nn,?_⟩
  intro y hy z hz
  obtain ⟨lo,hi⟩ := mem_Icc.mp hy
  obtain ⟨l,r⟩ := quotes y hy
  constructor
  · intro live
    have eq := quotedBound ht cap l z hz (by omega)
    rwa [Int.toNat_of_nonneg lo] at eq
  intro live
  have age := ((slotsMem z).mp hz).1
  have e : ((2048-y.toNat-L : ℕ):ℤ) = 2048-y-L := by omega
  have bound := quotedBound ht cap r (reflectSpot z) (reflectedMem hz)
    (by rw [reflectedRight z age,e]; exact live)
  unfold siteBound at bound ⊢
  rw [reflectedCeiling _ _ _ _ _ _ age (nn y c z)]
  rw [e] at bound
  exact bound

structure MixedTable (m L H d qMax : ℕ) (P : _root_.Uniform2754.IncompleteRows.Primary) where
  flags : ℤ → ℚ
  degrees : ℕ → ℤ → ℚ
  mark : ∀ y ∈ Icc (0:ℤ) (2048-L),
    SidePair L y (markStep m P.p (envelope L H d y.toNat))
      (markStep m P.p (mirrorEnvelope L H d y)) finishFee ∅ (flags y)
  coeff : ∀ e ∈ range (qMax+1), ∀ y ∈ Icc (0:ℤ) (2048-L),
    SidePair L y (degreeStep m (envelope L H d y.toNat))
      (degreeStep m (mirrorEnvelope L H d y)) (targetDegree e) 0 (degrees e y)
  fcap : ∑ y ∈ Icc (0:ℤ) (2048-L), flags y ≤ (P.scalar : ℚ)
  dcap : ∀ e ∈ range (qMax+1), ∑ y ∈ Icc (0:ℤ) (2048-L), degrees e y ≤ (P.degree e : ℚ)

theorem MixedTable.choice {m L H d qMax n q h c : ℕ}
    {P : _root_.Uniform2754.IncompleteRows.Primary} (T : MixedTable m L H d qMax P)
    (len : 1 ≤ L) (age : m ≤ n) (ht : h ≤ H) (cap : c ≤ d) (load : q ≤ qMax+c)
    (width : (L:ℤ)*size h ≤ 2048) : StartChoice n q L h c P := by
  obtain ⟨b,nn,Q⟩ := envelopeExists len ht cap width
  have lim (e) (he : e ∈ range (q+1-c)) : e ∈ range (qMax+1) := by
    rw [mem_range] at he ⊢
    omega
  refine mixedEntries n q L h c P nn nn T.flags T.degrees ?_ ?_ T.fcap
    (fun e he => T.dcap e (lim e he))
  · intro y hy
    have pos : 0 < (P.p:ℚ) := P.positive
    apply (T.mark y hy).lower
    · exact fun z hz live => markStepLe age pos (envelopeNN _ _ _ _) ((Q y hy z hz).1 live)
    exact fun z hz live => markStepLe age pos
      (fun u => envelopeNN _ _ _ _ (reflectSpot u)) ((Q y hy z hz).2 live)
  intro e he y hy
  apply (T.coeff e (lim e he) y hy).lower
  · exact fun z hz live => degreeStepLe age (envelopeNN _ _ _ _ _) ((Q y hy z hz).1 live)
  exact fun z hz live => degreeStepLe age (envelopeNN _ _ _ _ _) ((Q y hy z hz).2 live)

#print axioms MixedTable.choice
end Stem.Layout.Backward
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
