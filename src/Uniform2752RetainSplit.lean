import Uniform2752RetainComplete

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Tight.Bulk.Joint2752 (zRow)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option exponentiation.threshold 65536

/-- Only the free choices e pay the width factor. -/
def freeFactor (k : Fin 3) (b : Fin 11) (F e : ℕ) : ℚ :=
  if b = 1 ∨ b = 2 then
    (F.choose e : ℚ) * (Event.width k : ℚ)^e / ((Event.width k - 1 : ℕ) : ℚ)^e
  else (F.choose e : ℚ) * (current (Event.width k) b)^e

theorem width_rate (k : Fin 3) (b : Fin 11) (hb : b = 1 ∨ b = 2) :
    current (Event.width k) b = (Event.width k : ℚ) / ((Event.width k - 1 : ℕ) : ℚ) := by
  rcases hb with rfl | rfl <;> fin_cases k <;> decide +kernel

theorem freeFactor_eq (k : Fin 3) (b : Fin 11) (F e : ℕ) :
    freeFactor k b F e = Cohorts.unit F (current (Event.width k) b) e := by
  unfold freeFactor Cohorts.unit
  split
  · rename_i hb
    rw [width_rate k b hb, div_pow, mul_div_assoc]
  rfl

def widthPrefix (k : Fin 3) (q : ℕ) (A : PairCharges) (V : Marked → ℚ) :
    ℕ → Marked → ℚ
  | 0, s => V s
  | p+1, s =>
    let b : Fin 11 := ⟨7-(p+1),by omega⟩
    let F := q-s.base.size
    dualScan s.base.two s.two fun t c =>
      dualScan s.base.three s.three fun y _ =>
        ∑ e ∈ range (F+1), freeFactor k b F e *
          (let n := t+y+e
           if n < 26 then
             ∑ j ∈ range (s.base.lit+n+1),
               (A b ∅ s.base.lit n t j false * widthPrefix k q A V p (s.step j n t c 0) +
                A b ∅ s.base.lit n t j true * widthPrefix k q A V p (s.step j n t c 1))
           else 0)

theorem widthPrefix_eq (k : Fin 3) (q : ℕ) (A : PairCharges) (V : Marked → ℚ)
    (p : ℕ) (s : Marked) :
    widthPrefix k q A V p s = prefixPrice (Event.width k) q A V p s := by
  induction p generalizing s with
  | zero => rfl
  | succ p ih =>
    simp only [widthPrefix, prefixPrice, ChainRim.pairedStep, Cohorts.planned, scan,
      freeFactor_eq, ih]

/-- Keep the empty rear mask separate before any maximum over the rest. -/
def splitRear (D R : Mask → ℚ) : ℚ :=
  D ∅ * R ∅ + ∑ v ∈ univ.erase (∅ : Mask), D v * R v

theorem splitRear_eq (D R : Mask → ℚ) : splitRear D R = ∑ v, D v * R v :=
  add_sum_erase univ (fun v => D v * R v) (mem_univ (∅ : Mask))

theorem splitRear_le (D R : Mask → ℚ) (U : ℚ) (nn : ∀ v, 0 ≤ D v)
    (upper : ∀ v, v ≠ ∅ → R v ≤ U) :
    splitRear D R ≤ D ∅ * R ∅ + (∑ v ∈ univ.erase (∅ : Mask), D v) * U := by
  unfold splitRear
  rw [sum_mul]
  exact add_le_add le_rfl (sum_le_sum fun v hv =>
    mul_le_mul_of_nonneg_left (upper v (mem_erase.mp hv).1) (nn v))

def splitBill (q : ℕ) (d : Fin 4) (m : Mask) (A : PairCharges) (D : EndCharges)
    (k n b p l : ℕ) : ℚ :=
  if n < 26 ∧ b < 26 then
    ∑ j ∈ range (k+n+1),
      peak (fun t => A 7 m k n t j false + A 7 m k n t j true) n *
      ∑ c ∈ range (j+b+1), splitRear (fun v => peak (fun t => D v j b t c) b)
        (fun v => response q d m v (k+n) j b c p l)
  else 0

theorem splitBill_eq (q : ℕ) (d : Fin 4) (m : Mask) (A : PairCharges) (D : EndCharges)
    (k n b p l : ℕ) : splitBill q d m A D k n b p l = bill q d m A D k n b p l := by
  unfold splitBill bill
  split
  · apply sum_congr rfl
    intro j _
    simp only [splitRear_eq]
    rw [sum_comm (s := range (j+b+1))]
  rfl

def splitGrouped (q : ℕ) (d : Fin 4) (A : PairCharges) (D : EndCharges) (s : Marked) : ℚ :=
  let k := s.base.lit
  let i := s.base.one
  let N := q-k-i
  ∑ m ∈ first d, ∑ r ∈ range (N+1),
    (picks N (s.base.two+s.base.three) (s.two+s.three) r : ℚ) *
    ∑ n ∈ range (r+1), (r.choose n : ℚ) *
    ∑ a ∈ range (i+1), (picks i i s.one a : ℚ) *
    ∑ b ∈ range (r-n+a+1), ((r-n+a).choose b : ℚ) *
      splitBill q d m A D k n b (r-n+a-b) (i-a) / 2048^(r-n+a-b)

theorem splitGrouped_eq (q : ℕ) (d : Fin 4) (A : PairCharges) (D : EndCharges) :
    splitGrouped q d A D = grouped q d A D := by
  funext s
  simp only [splitGrouped, grouped, splitBill_eq]

def refinedGroupedRow (t : Fin 28) : ℚ :=
  let q := t.val+1
  (∑ k : Fin 3, Load.commonPrice k t *
    ∑ d : Fin 4, Load.unitCap k *
      rootMix (Event.width k) q (fun i =>
        if i = 0 then 0 else
          let A := lanes shelf (2^500) (Event.width k)
          let D := finalLane HistU16B8N1.catalogue (2^500)
          widthPrefix k q A (splitGrouped q d A D) 7 ⟨⟨i,0,0,0⟩,0,0,0⟩)) * 10^6

theorem refinedGroupedRow_eq (t : Fin 28) : refinedGroupedRow t = groupedRow t := by
  simp only [refinedGroupedRow, groupedRow, widthPrefix_eq, splitGrouped_eq]

theorem zRow_le_refinedGroupedRow (t : Fin 28) (lo : 3 ≤ t.val+1) :
    zRow t ≤ refinedGroupedRow t := by
  rw [refinedGroupedRow_eq]
  exact zRow_le_groupedRow t lo

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
