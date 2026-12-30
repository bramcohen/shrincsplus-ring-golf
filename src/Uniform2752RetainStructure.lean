import Uniform2752RetainPicks
import Uniform2752RetainJointDefs
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open PhysicalSum.ChainRim.PackedRow PhysicalSum.ChainRim.PackedRow.MenuDP
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
set_option exponentiation.threshold 65536

open Tight.Bulk.Joint2752 (jointTable zRow)

def peak (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => max 0 (f 0)
  | n+1 => max (peak f n) (f (n+1))

/-- Actual installed menu at a fixed assignment degree, with l recent survivors. -/
def response (q : ℕ) (d : Fin 4) (m v : Mask) (K j b c p l : ℕ) : ℚ :=
  let h := j+b
  let limit := if h ≤ 5 then h else min q (Wide.History2754.Draws.blockLimit h)
  let W := sharedRaw.expand
  max 0 (∑ reg ∈ ([.short,.early,.late] : List Region).toFinset,
    ∑ s ∈ range (K-j+1), ∑ r ∈ range (q+1), ∑ y ∈ range (q+1),
      (W.P q d K m reg r * W.T q d limit v reg s r).coeff ((q+1)*p+y) *
      (((p.factorial * (K-j).descFactorial s : ℕ) : ℚ) *
        Signed.mix (PhysicalSum.ChainRim.Temperature.sleepers
          (h-c) (q-c-(p+s)) (K+b-c+l-s)) (PhysicalSum.ChainRim.price c) y))

/-- The only menu comparison used by the scan contraction. -/
def CellBound (q : ℕ) (d : Fin 4) (Y : Offset.WordPrice) : Prop :=
  ∀ s : Marked, Sound s q → ∀ m ∈ first d, ∀ j n t r y x tag,
    n < 26 → j ≤ s.base.lit+n → tag ≤ 1 → (j=s.base.lit+n → tag=0) →
    ∀ (v : Mask) (c b u w z h : ℕ),
    let K := s.base.lit+n
    let C := q-(K+b)
    let a := s.base.one-u
    let f := s.one-w
    let T := s.step j n t r tag
    b < 26 → c ≤ j+b → K+b ≤ q → u ≤ s.base.one → f ≤ a → a ≤ C →
    max 0 (Y s m j n t r y x tag v c b u w z h) ≤
      Assignment.aggregate
        (PhysicalSum.ChainRim.PackedRow.Adjusted.terminal q d s T n b c u w y x z h).ctx.blocks
        (fun p hit => response q d m v K j b c p (a-hit))

def bill (q : ℕ) (d : Fin 4) (m : Mask) (A : PairCharges) (D : EndCharges)
    (k n b p l : ℕ) : ℚ :=
  if n < 26 ∧ b < 26 then
    ∑ j ∈ range (k+n+1),
      peak (fun t => A 7 m k n t j false + A 7 m k n t j true) n *
      (∑ v : Mask, ∑ c ∈ range (j+b+1),
        peak (fun t => D v j b t c) b * response q d m v (k+n) j b c p l)
  else 0

/-- Choose r older positions, split off n for seven, then split the rest
    together with the age-one picks between eight and assignment. -/
def grouped (q : ℕ) (d : Fin 4) (A : PairCharges) (D : EndCharges) (s : Marked) : ℚ :=
  let k := s.base.lit
  let i := s.base.one
  let N := q-k-i
  ∑ m ∈ first d, ∑ r ∈ range (N+1),
    (picks N (s.base.two+s.base.three) (s.two+s.three) r : ℚ) *
    ∑ n ∈ range (r+1), (r.choose n : ℚ) *
    ∑ a ∈ range (i+1), (picks i i s.one a : ℚ) *
    ∑ b ∈ range (r-n+a+1), ((r-n+a).choose b : ℚ) *
      bill q d m A D k n b (r-n+a-b) (i-a) / 2048^(r-n+a-b)

def prefixPrice (u q : ℕ) (A : PairCharges) (V : Marked → ℚ) : ℕ → Marked → ℚ
  | 0, s => V s
  | p+1, s =>
    let b : Fin 11 := ⟨7-(p+1),by omega⟩
    ChainRim.pairedStep s q 26 (current u b) (A b ∅ s.base.lit)
      fun j n t c z => prefixPrice u q A V p (s.step j n t c z)

def groupedRow (t : Fin 28) : ℚ :=
  let q := t.val+1
  (∑ k : Fin 3, Load.commonPrice k t *
    ∑ d : Fin 4, Load.unitCap k *
      rootMix (Event.width k) q (fun i =>
        if i = 0 then 0 else
          let A := lanes shelf (2^500) (Event.width k)
          let D := finalLane HistU16B8N1.catalogue (2^500)
          prefixPrice (Event.width k) q A (grouped q d A D) 7 ⟨⟨i,0,0,0⟩,0,0,0⟩)) * 10^6

def LastScans (t : Fin 28) : Prop :=
  let q := t.val+1
  ∀ k : Fin 3, ∀ d : Fin 4, ∀ s : Marked, Sound s q →
    let A := lanes shelf (2^500) (Event.width k)
    let D := finalLane HistU16B8N1.catalogue (2^500)
    pooled (Event.width k) 26 q d A D s (jointTable k q d) ≤ grouped q d A D s

theorem prefix_le {u q : ℕ} {d : Fin 4} {A : PairCharges} {D : EndCharges}
    {Y : Offset.WordPrice} {V : Marked → ℚ} (ac : Accounts u q A D)
    (localBound : ∀ s, Sound s q → pooled u 26 q d A D s Y ≤ V s)
    (p : ℕ) {s : Marked} (hs : Sound s q) :
    sweep u 26 q d A D Y p s ≤ prefixPrice u q A V p s := by
  induction p generalizing s with
  | zero => exact localBound s hs
  | succ p ih =>
    let b : Fin 11 := ⟨7-(p+1), by omega⟩
    rw [sweep, prefixPrice]
    unfold ChainRim.pairedStep
    apply ChainRim.planOrder (currentPos ..) hs
    intro n t c r
    split
    · apply sum_le_sum
      intro j hj
      have jle := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have nn (z) : 0 ≤ A b ∅ s.base.lit n t j z :=
        (le_max_left ..).trans (ac.safe b (by unfold b; simp; omega) ∅ _ _ _
          r.1 r.fit.2.1 _ jle z)
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (ih (hs.advance r jle (by decide) (fun _ => rfl))) (nn false)
      · by_cases eq : j = s.base.lit+n
        · subst j
          simp only [ac.stop, zero_mul, le_refl]
        exact mul_le_mul_of_nonneg_left (ih (hs.advance r jle le_rfl (fun h => (eq h).elim))) (nn true)
    exact le_rfl

theorem row_le (t : Fin 28) (lo : 3 ≤ t.val+1) (h : LastScans t) :
    zRow t ≤ groupedRow t := by
  unfold zRow groupedRow
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ (by unfold Load.commonPrice Load.common; positivity)
  rw [accountRate, if_neg (by omega : ¬ t.val+1 ≤ 2)]
  apply sum_le_sum
  intro d _
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  unfold rootMix
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold entry
  by_cases e : i = 0
  · simp only [e, if_true, le_refl]
  simp only [if_neg e]
  exact prefix_le (ledger allRanks HistU16B8N1.checked (by positivity : 0 < 2^500)
    (Event.width k) (t.val+1) (by omega)) (h k d) 7
      (by simp [Sound, Counts.size, Nat.lt_succ_iff.mp (mem_range.mp hi)])

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
