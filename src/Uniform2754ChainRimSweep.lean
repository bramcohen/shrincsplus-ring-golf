import Uniform2754ChainRimFallback
import Uniform2754StoppedChainRows2752
import Mathlib.Algebra.Polynomial.Degree.Lemmas
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack












open _root_.Short2755.Primary.RootGame.Alias29.Geometry


/-- At time p there are p remaining prefix words, then the two terminal words. -/
def index (p : ℕ) : Fin 11 := ⟨7-(p+1),by omega⟩

structure RowPlan where
  keep : ℕ → Marked → Bool
  quoted : ℕ → Marked → ℚ
  wild : ℕ → ℕ → ℚ
  major : ℕ → ℕ → ℕ → ℕ → ℚ

def RowPlan.read (W : RowPlan) (p : ℕ) (s : Marked) :=
  if W.keep p s then W.quoted p s else W.wild p s.base.lit

def RowPlan.step (W : RowPlan) (u k q : ℕ) (A : PairCharges) (p : ℕ) (s : Marked) :=
  pairedStep s q k (current u (index p)) (A (index p) ∅ s.base.lit)
    (fun j n t c z => W.read p (s.step j n t c z))

structure RowPlan.Ready (W : RowPlan) (u k q : ℕ) (A : PairCharges) (D : EndCharges)
    (d : Fin 4) (T : WordPrice) : Prop where
  wildNN : ∀ p ≤ 7,∀ j,0 ≤ W.wild p j
  majorNN : ∀ p < 7,∀ l ≤ q,∀ n j,0 ≤ W.major p l n j
  safe : ∀ p < 7,∀ l ≤ q,∀ n t,t ≤ n → l+n ≤ q → n < k → ∀ j ≤ l+n,
    A (index p) ∅ l n t j false + A (index p) ∅ l n t j true ≤ W.major p l n j
  baseAll : ∀ s,Sound s q → pooled u k q d A D s T ≤ W.wild 0 s.base.lit
  baseKept : ∀ s,Sound s q → W.keep 0 s → pooled u k q d A D s T ≤ W.quoted 0 s
  rollAll : ∀ p < 7,∀ l ≤ q, fallback q k l (W.major p l) (W.wild p) ≤ W.wild (p+1) l
  rollKept : ∀ p < 7,∀ s, Sound s q → W.keep (p+1) s →
    W.step u k q A p s ≤ W.quoted (p+1) s

variable {u k q : ℕ} {A : PairCharges} {D : EndCharges} {d : Fin 4} {T : WordPrice}

theorem pairedOrder (h : Accounts u q A D) {w : Fin 11} (hw : w.val<8)
    {s : Marked} (hs : Sound s q) {F G : Marked → ℚ}
    (e : ∀ v,Sound v q → F v ≤ G v) :
    pairedStep s q k (current u w) (A w ∅ s.base.lit) (fun j n t c z => F (s.step j n t c z)) ≤
    pairedStep s q k (current u w) (A w ∅ s.base.lit) (fun j n t c z => G (s.step j n t c z)) := by
  apply planOrder (currentPos ..) hs
  intro n t c r
  split
  case isFalse => exact le_rfl
  apply sum_le_sum
  intro j hj
  have a := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have nz (z : Bool) := (le_max_left ..).trans (h.safe w hw ∅ _ _ _ r.1 r.fit.2.1 j a z)
  refine add_le_add (mul_le_mul_of_nonneg_left (e _ (hs.advance r a (by decide) (fun _ => rfl)))
      (nz false)) ?_
  by_cases eq : j = s.base.lit+n
  · simp [eq,h.stop]
  exact mul_le_mul_of_nonneg_left (e _ (hs.advance r a le_rfl (fun z => (eq z).elim))) (nz true)

theorem RowPlan.checked {W : RowPlan} (hu : Width u) (h : Accounts u q A D)
    (r : W.Ready u k q A D d T) {p : ℕ} (hp : p ≤ 7) :
    ∀ s, Sound s q →
      sweep u k q d A D T p s ≤ W.wild p s.base.lit ∧
      sweep u k q d A D T p s ≤ W.read p s := by
  let Live := fun p (x : Marked × Bool) => p ≤ 7 ∧ Sound x.1 q
  let actual := fun p (x : Marked × Bool) => sweep u k q d A D T p x.1
  let allowance := fun p (x : Marked × Bool) =>
    if x.2 then W.read p x.1 else W.wild p x.1.base.lit
  let row := fun p (x : Marked × Bool) (f : Marked × Bool → ℚ) =>
    pairedStep x.1 q k (current u (index p)) (A (index p) ∅ x.1.base.lit)
      (fun j n t c z => f (x.1.step j n t c z, x.2 && W.keep (p+1) x.1))
  have bound : ∀ p x, Live p x → actual p x ≤ allowance p x := by
    refine _root_.Uniform2754.StoppedChain.row_bound Live actual allowance row ?_ ?_ ?_ ?_
    · rintro ⟨s, c⟩ ⟨_, hs⟩
      cases c with
      | false => exact r.baseAll s hs
      | true =>
        by_cases kept : W.keep 0 s
        · simpa [actual, allowance, sweep, RowPlan.read, kept] using
            r.baseKept s hs kept
        · simpa [actual, allowance, sweep, RowPlan.read, kept] using
            r.baseAll s hs
    · rintro p ⟨s, c⟩ _
      exact le_rfl
    · rintro p ⟨s, c⟩ ⟨hp, hs⟩ f g le
      have hw : (index p).val < 8 := by unfold index; simp; omega
      exact pairedOrder (w:=index p) h hw hs
        (fun v hv => le (v, c && W.keep (p+1) s) ⟨by omega, hv⟩)
    · rintro p ⟨s, c⟩ ⟨hp, hs⟩
      by_cases kept : (c && W.keep (p+1) s) = true
      · have both : c = true ∧ W.keep (p+1) s = true := by
          simpa only [Bool.and_eq_true] using kept
        obtain ⟨rfl, hk⟩ := both
        simpa [row, allowance, RowPlan.read, RowPlan.step, hk] using r.rollKept p hp s hs hk
      · have hw : (index p).val < 8 := by unfold index; simp; omega
        have hl : s.base.lit ≤ q := by unfold Sound Counts.size at hs; omega
        have major := (fallbackBound (w:=index p) (V:=fun v => W.wild p v.base.lit)
          (F:=W.wild p) (M:=W.major p s.base.lit) hu hs h hw (r.wildNN _ (by omega)) (fun _ _ => le_rfl)
          (r.majorNN p hp _ hl) (r.safe p hp _ hl)).trans (r.rollAll p hp _ hl)
        cases c with
        | false => simpa [row, allowance] using major
        | true =>
          have hk : W.keep (p+1) s ≠ true := by simpa using kept
          simpa [row, allowance, RowPlan.read, hk] using major
  intro s hs
  exact ⟨bound p (s, false) ⟨hp, hs⟩, bound p (s, true) ⟨hp, hs⟩⟩

def RowPlan.initial (W : RowPlan) (i : ℕ) :=
  if i=0 then 0 else W.read 7 ⟨⟨i,0,0,0⟩,0,0,0⟩

theorem RowPlan.root {W : RowPlan} (hu : Width u) (h : Accounts u q A D)
    (r : W.Ready u k q A D d T) :
    rootMix u q (entry u k q d A D T) ≤ rootMix u q W.initial := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold entry initial
  split
  · exact le_rfl
  have hq := Nat.lt_succ_iff.mp (mem_range.mp hi)
  exact (RowPlan.checked hu h r le_rfl _ (by simp [Sound,Counts.size,hq])).2

abbrev Plans := Fin 3 → ℕ → Fin 4 → RowPlan

def Verified (W : Plans) (A : ℕ → PairCharges) (D : EndCharges) (Y : Tables) :=
  ∀ i n,3≤n → n≤28 → ∀ d,(W i n d).Ready (Event.width i) 26 n (A (Event.width i)) D d (Y i n d)

def planRate (W : Plans) : Rates := fun i j =>
  if j.val+1 ≤ 2 then 0 else ∑ d : Fin 4, Load.unitCap i *
    rootMix (Event.width i) (j.val+1) (W i (j.val+1) d).initial

theorem priceByPlan {W : Plans} {B : ℕ → PairCharges} {Y : Tables}
    (h : ∀ u q,q≤28 → Accounts u q (B u) D)
    (r : Verified W B D Y) :
    tableCost (accountRate B D Y) ≤ tableCost (planRate W) := by
  apply tableMono
  intro i j
  unfold accountRate planRate
  split
  · exact le_rfl
  have hu : Width (Event.width i) := by fin_cases i <;> unfold Width <;> decide
  apply sum_le_sum
  intro d _
  exact mul_le_mul_of_nonneg_left
    (RowPlan.root hu (h _ _ (by omega)) (r i _ (by omega) (by omega) d)) (Load.capPos i)

