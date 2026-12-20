import Uniform2754IncompleteWaveBlockIndex
import Uniform2754IncompleteWaveStageFee
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open _root_.Uniform2754.IncompleteSlots (groupOf)
open _root_.Uniform2754.IncompleteBlockFold
open _root_.Uniform2754.BlockFold (Vec)
open _root_.Uniform2754.IncompleteLaw (Spec)

variable {ι : Type}

def penaltyFor (G : Group) : ℚ≥0 := if G.lo = 0 then 3 else if G.lo = 6 then 8 else 15

theorem groupFor {G : Group} {B : ℕ}
    (mem : G ∈ _root_.Uniform2754.IncompleteSlots.groups capacity28 B 28 29) :
    ∃ lo hi, G = groupOf capacity28 B 28 29 lo hi (penaltyFor G) := by
  simp only [_root_.Uniform2754.IncompleteSlots.groups,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact ⟨0,5,rfl⟩
  · exact ⟨6,12,rfl⟩
  exact ⟨13,29,rfl⟩

structure BlockIndex.Fits (b : BlockIndex n) (B : ℕ) (K S : Finset (Fin n))
    (u : Stage n) (z : Slip n) (R L : Finset (Fin n)) : Prop where
  hist : History u K (S \ b.E) b.a b.good b.m b.i
  choice : z ∈ u.choices B (penaltyFor b.G)
  early : z.part true = b.E
  late : z.part false = b.F
  repair : R ∈ z.names.powersetCard b.v.l
  ordinary : L ⊆ u.departed

def BlockIndex.tailFee (b : BlockIndex n) (D : WordBlock) (T : Vec Cut ℚ≥0)
    (d : Finset (Fin n)) :=
  b.x.factorial * nextMass D b.G T b.i (b.v.l+d.card) b.x b.y

def stageFee (D : WordBlock) (P : Spec) (u : Stage n) (z : Slip n)
    (R L : Finset (Fin n)) (p : ℚ≥0) :=
  namedRun P u.centers u.fresh u.x * recordFee D z R L p

theorem blockFeeLe (D : WordBlock) (T : Vec Cut ℚ≥0) (s : Cut)
    (P : Spec) (hc : 0 < P.count) (hr : 0 < P.r) (word : D.word = earlyTable P)
    (B : ℕ) (groups : D.groups = _root_.Uniform2754.IncompleteSlots.groups capacity28 B 28 29)
    (K S U : Finset (Fin n)) (hk : K.card = s.k) (hs : S.card = s.a) (hu : U.card = s.u)
    (A : Finset ι) (b : ι → BlockIndex n) (u : ι → Stage n) (z : ι → Slip n)
    (R L : ι → Finset (Fin n)) (p : ι → ℚ≥0)
    (valid : ∀ j ∈ A, (b j).Valid D s S U)
    (fits : ∀ j ∈ A, (b j).Fits B K S (u j) (z j) (R j) (L j))
    (rest : ∀ C ⊆ A, ∀ w : BlockIndex n, ∀ t f r d,
      (∀ j ∈ C, b j = w ∧ u j = t ∧ z j = f ∧ R j = r ∧ L j = d) →
      ∑ j ∈ C, p j ≤ w.tailFee D T d) :
    ∑ j ∈ A, stageFee D P (u j) (z j) (R j) (L j) (p j) ≤ orders s * stepBlock D T s := by
  refine indexedLe D T s S U hs hu A b _ valid ?_
  intro C sub w same
  rcases C.eq_empty_or_nonempty with h|⟨j,hj⟩
  · rw [h,sum_empty]; exact zero_le
  have ok := valid j (sub hj)
  rw [same j hj] at ok
  have fit (l) (hl : l ∈ C) : w.Fits B K S (u l) (z l) (R l) (L l) :=
    same l hl ▸ fits l (sub hl)
  obtain ⟨lo,hi,eq⟩ := groupFor (groups ▸ ok.group : w.G ∈
    _root_.Uniform2754.IncompleteSlots.groups capacity28 B 28 29)
  obtain ⟨he,ce⟩ := mem_powersetCard.mp ok.early
  have hv : (S \ w.E).card = w.a-s.k := by
    have a := congrArg Cut.a ok.ok.2.2.2.2
    simp only [_root_.Uniform2754.IncompleteBlockFold.target] at a
    rw [card_sdiff_of_subset he,hs,ce]
    omega
  refine le_trans ?_ (stageFeeLe D w.G T P hc hr word B lo hi (penaltyFor w.G) eq K
    (S \ w.E) w.a s.k hk hv w.good w.m w.i w.v w.x w.y ok.mon w.E w.F ce
    (mem_powersetCard.mp ok.late).2 C u z R L (fun l hl => (fit l hl).hist) ?_ p ?_)
  · apply le_of_eq
    refine sum_congr rfl fun l hl => ?_
    rw [stageFee,(fit l hl).hist.centers,(fit l hl).hist.fresh]
  · intro l hl
    have d := fit l hl
    exact ⟨d.choice,d.early,d.late,d.repair,d.ordinary⟩
  intro I si t f r d key
  exact rest I (Subset.trans si sub) w t f r d fun l hl => ⟨same l (si hl),key l hl⟩

#print axioms groupFor
#print axioms blockFeeLe
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
