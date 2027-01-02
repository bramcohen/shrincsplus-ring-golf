import Uniform2754SmallDueGroup
import Uniform2754SmallDueAudit
import Uniform2754SmallDueBalance
import Uniform2754ChainRimCells
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
open Bands.Cohorts.Early
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
section
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

abbrev Price8 (n : ℕ) := Mask → Trace8 (Fin n)

def dutyReceipt (choose : Guide) (i : Fin 3) (d : Fin 4) (m : Mask)
    (g : Fin n → Status) (r : Fin n → Choice) (V : Price8 n) :=
  let t := afterwards 7 g defer r
  ∀ z ∈ Wide.available (Event.width i) 8 t, Bands.activations t z < 26 →
    0 < (∏ j,Wide.fee (Event.width i) 8 (t j) (z j)) →
    Bands.Cohorts.Tariffs (Event.width i) n d m g r z (choose i n d m g r z)
      (fun v => V v (entered t z) (live (moved 8 t z)).card)

def total8 (g : Fin n → Status) (u : ℕ) (V : Price8 n) :=
  ∑ v : Mask,groupPrice g u 26 v (V v)

theorem receiptBound {V : Price8 n} (lim : n ≤ 28)
    (dom : Paired.History2754Arrival.domain 8 (afterwards 7 g defer r))
    (nn : ∀ v S j,0 ≤ V v S j) (pay : dutyReceipt choose i d m g r V) :
    lastKept (Event.width i) 26 (netComputed choose i n d) m g r ≤
      total8 (afterwards 7 g defer r) (Event.width i) V := by
  let t := afterwards 7 g defer r
  let u := Event.width i
  refine le_trans (b:=∑ v : Mask,groupMass t u 26 v (V v)) ?_
    (sum_le_sum fun v _ => groupBound dom v u 26 (V v) (nn v))
  unfold lastKept plainKeep groupMass
  conv_rhs => rw [sum_comm]
  apply sum_le_sum
  intro z hz
  have pos : 0 ≤ (∏ j,Wide.fee u 8 (t j) (z j)) :=
    prod_nonneg fun _ _ => Paired.costPos ..
  simp only [finalMass,show (8:Fin 11).val = 8 by rfl,mul_assoc,←mul_sum]
  by_cases low : Bands.activations t z < 26
  · have old : Paired.History2754Arrival.count t (Choice.plain ∘ z) < 26 := low
    simp only [t,u] at pos old low ⊢
    rw [if_pos old]
    simp only [if_pos low]
    rcases pos.eq_or_lt with zero|yes
    · rw [←zero,zero_mul,zero_mul]
    apply mul_le_mul_of_nonneg_left _ yes.le
    refine (min_le_left ..).trans ?_
    have row := tariffRow (pay z hz low yes)
    simp only [max_eq_right (nn _ _ _)] at row
    exact row
  have old : ¬ Paired.History2754Arrival.count t (Choice.plain ∘ z) < 26 := low
  simp only [t,u] at old low ⊢
  simp only [if_neg low,if_neg old,mul_zero,sum_const_zero,le_refl]
#print axioms receiptBound
end

section
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open Duty
abbrev Stack := Mask → EndQuote
variable {p : Paired.Pick (Fin n)} {incoming first : Bool} {w : Window}

def EndChecks (choose : Guide) (i : Fin 3) (d : Fin 4) (g : Fin n → Status)
    (p : Paired.Pick (Fin n)) (incoming first : Bool) (F : Stack) :=
  ∀ m ∈ Duty.selected d incoming first,
    (∀ a s, 0 ≤ F m a s) ∧
    ∀ x : Bits 4, let l := Partial.due incoming d m
    ∀ a : Paired.Labeling l (Fin n), ∀ y : Paired.Choices g (Event.width i) 7 (stencil 7 x) (Paired.role a),
      p = pickBand g (Paired.picked y) →
      Paired.History2754Arrival.count g (Paired.picked y) < 26+l.card*2 →
      ∃ V : Price8 n, (∀ v S j, 0 ≤ V v S j) ∧ dutyReceipt choose i d m g (Paired.picked y) V ∧
        total8 (afterwards 7 g defer (Paired.picked y)) (Event.width i) V ≤
          F m (Paired.tagOf l (Paired.picked y)) (Paired.stays (Paired.picked y))

theorem dutyStackBound (lim : n ≤ 28) (fit : FullFits 7 g w) (dom : Paired.History2754Arrival.domain 7 g)
    (hp : Paired.weight g (Event.width i) 7 p ≠ 0) {F : Stack}
    (cert : EndChecks choose i d g p incoming first F) :
    terminalPanel (Event.width i) 26 d (netComputed choose i n d) incoming first g p ≤
      billEnd (Event.width i) w.k (Paired.load p) d incoming first F := by
  apply totalEnd fit hp (fun m h => (cert m h).1)
  intro m h x a y eq low
  obtain ⟨V,nn,pay,price⟩ := (cert m h).2 x a y eq low
  exact (receiptBound lim (Paired.History2754Arrival.next dom y) nn pay).trans price
#print axioms dutyStackBound
end

variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow

def cellChecks (choose : Guide) (i : Fin 3) (d : Fin 4) (m : Mask)
    (g : Fin n → Status) (r : Fin n → Choice) (V : Price8 n) :=
  let t := afterwards 7 g defer r
  ∀ z, ∀ hz : z ∈ Wide.available (Event.width i) 8 t, Bands.activations t z < 26 →
    0 < (∏ j,Wide.fee (Event.width i) 8 (t j) (z j)) →
    Check n d m (choose i n d m g r z)
      (fun v => V v (entered t z) (live (moved 8 t z)).card) (PackedRow.physical (exactPrices (clearLast (g:=g) (r:=r) hz) d) n 4)

theorem byCells {V : Price8 n} (lim : n ≤ 28)
    (old : Paired.History2754Arrival.domain 7 g)
    (dom : Paired.History2754Arrival.domain 8 (afterwards 7 g defer r))
    (cert : cellChecks choose i d m g r V) : dutyReceipt choose i d m g r V := by
  intro z hz low positive
  have hu : Width (Event.width i) := by fin_cases i <;> unfold Width <;> decide
  exact dutyCell hu old (by simpa using lim) dom hz (exactPrices (clearLast (g:=g) (r:=r) hz) d) (cert z hz low positive)
open Duty

variable {p : Paired.Pick (Fin n)} {incoming first : Bool} {w : Window}

def EndCells (choose : Guide) (i : Fin 3) (d : Fin 4) (g : Fin n → Status)
    (p : Paired.Pick (Fin n)) (incoming first : Bool) (F : Stack) :=
  ∀ m ∈ Duty.selected d incoming first,
    (∀ a s, 0 ≤ F m a s) ∧
    ∀ x : Bits 4, let l := Partial.due incoming d m
    ∀ a : Paired.Labeling l (Fin n), ∀ y : Paired.Choices g (Event.width i) 7 (stencil 7 x) (Paired.role a),
      p = pickBand g (Paired.picked y) →
      Paired.History2754Arrival.count g (Paired.picked y) < 26+l.card*2 →
      ∃ V : Price8 n, (∀ v S j, 0 ≤ V v S j) ∧ cellChecks choose i d m g (Paired.picked y) V ∧
        total8 (afterwards 7 g defer (Paired.picked y)) (Event.width i) V ≤
          F m (Paired.tagOf l (Paired.picked y)) (Paired.stays (Paired.picked y))

theorem stackCells (lim : n ≤ 28) (fit : FullFits 7 g w) (dom : Paired.History2754Arrival.domain 7 g)
    (hp : Paired.weight g (Event.width i) 7 p ≠ 0) {F : Stack}
    (cert : EndCells choose i d g p incoming first F) :
    terminalPanel (Event.width i) 26 d (netComputed choose i n d) incoming first g p ≤
      billEnd (Event.width i) w.k (Paired.load p) d incoming first F := by
  apply totalEnd fit hp (fun m h => (cert m h).1)
  intro m h x a y eq low
  obtain ⟨V,nn,pay,price⟩ := (cert m h).2 x a y eq low
  exact (receiptBound lim (Paired.History2754Arrival.next dom y) nn (byCells lim dom (Paired.History2754Arrival.next dom y) pay)).trans price
def cellAt (choose : Guide) (D : QuotesByLoad) (i : Fin 3) (n : ℕ)
    (d : Fin 4) (incoming first : Bool) (g : Fin n → Status) (w : Window) :=
  ∀ p, Paired.weight g (Event.width i) 7 p ≠ 0 →
    ∃ F : Stack, EndCells choose i d g p incoming first F ∧
      billEnd (Event.width i) w.k (Paired.load p) d incoming first F ≤
        D i n d incoming first w (Paired.load p false) (Paired.load p true)

def cellsChecked (choose : Guide) (D : QuotesByLoad) :=
  ∀ i n, 3 ≤ n → n ≤ 28 → ∀ d,
    (∀ incoming g w, LegalFits 7 g w → cellAt choose D i n d incoming false g w) ∧
    (∀ g, Well 7 g → cellAt choose D i n d false true g (Duty.start (detail 7 g)))

theorem fromCells {D : QuotesByLoad} (h : cellsChecked choose D) :
    Bands.Cohorts.ChainRim.Due choose (priceDue D) := by
  apply Bands.Cohorts.ChainRim.dutyMenus
  intro i n lo hi d
  obtain ⟨a,b⟩ := h i n lo hi d
  constructor
  · intro incoming g w fit p v
    obtain ⟨F,pay,cost⟩ := a incoming g w fit p v
    exact (stackCells hi fit.toFullFits fit.ready v pay).trans cost
  intro g hg p v
  obtain ⟨F,pay,cost⟩ := b g hg p v
  exact (stackCells hi (Duty.fits hg) hg.ready v pay).trans cost
/-- Shared guide across all five bands. Both input prices include their own
    truncations. The outside price is in full units, with no baseline deduction. -/
theorem cellBill {choose : Guide} {Y : Band → Tables} {D : QuotesByLoad}
    {outside : ℚ} (plain : CellArithmetic choose Y) (duty : cellsChecked choose D)
    (rest : tableCost otherLayers * 10^6 ≤ outside) :
    smallBill deepRate ≤ (Bands.Cohorts.ChainRim.retainedPrice Y (priceDue D) + outside) / 10^6 := by
  have h := Bands.Cohorts.ChainRim.retained (directByCell plain) (fromCells duty)
  rw [actual_split, retained_exact, le_div_iff₀ (by norm_num : (0:ℚ) < 10^6),
    add_mul, div_mul_cancel₀ _ (by norm_num)]
  exact add_le_add h rest
#print axioms cellBill
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
