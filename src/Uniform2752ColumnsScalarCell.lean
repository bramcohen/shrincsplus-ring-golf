import Uniform2752FinalPProductAssemblyC
import Uniform2752FinalPHfeeExpand
import Uniform2752FinalPDiagLemmas
import Uniform2752FinalPFromDrawsOffsetATrue
import Uniform2752FinalPProductCellBoundsB
import Alias29Settled
/-!
# A scalar cell from the two public literals (Columns §2)

At every cell (k,i): `literalMean k i ≤ …` and `literalFee`, the literal ratios
`m = dyad a / u^q`, `f = dyad d / u^q` of `literal k i`, satisfy

    T(0) ≤ C m,        T(width) ≤ C f,       T(θ) = rd k i (ordFeeAt θ)        (2)

(`T0_le`, `Twidth_le`: `firstCellRate selectedPlan`, `cellDirect`, `trueDirectFee_le`, and the
per-cell literal comparison inside `checkedMean`/`checkedDirect` at `fullTable`).

`threeLaneCell k i m h f hT : CellDataC k i`: one root of weight 1, ν uniform on `Bucket q`,
Z = C · ordinaryMass, a = 1, b = 0, t16 = width, lanes m below 14, h at 14 and 15, f from 16,
`st` false, and the zero page (V = Cst = 0, G = 0, offers with payment 0 and no items). Its only
input is `TBounds k i m h f`: T(0) ≤ C m, T(width/4) ≤ C h, T(width) ≤ C f. Readouts:
`meanRoot = m`, `feeRoot = f`, `diagRoot ≤ 4h/7` (d = 2).
`scalarCell k i := threeLaneCell` at the literals (m, m, f), with `TBounds_lit`: no open input.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.ScalarCell
open Finset Contacts PhysicalRanks Paths RateAudit Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

instance (n : ℕ) : Nonempty (Bucket n) :=
  ⟨fun _ => ((⟨0, by norm_num⟩, ⟨0, by positivity⟩), ⟨0, by positivity⟩)⟩

/-- The uniform law on buckets. -/
def bucketLaw (n : ℕ) : Short2755.Primary.RateAudit.Law (Bucket n) where
  wt := fun _ => 1 / Fintype.card (Bucket n)
  pos := fun _ => by positivity
  unit := by
    have h : (0:ℚ) < Fintype.card (Bucket n) := by exact_mod_cast Fintype.card_pos
    rw [sum_const, card_univ, nsmul_eq_mul]; field_simp

theorem ev_bucketLaw (n : ℕ) (g : Bucket n → ℚ) : (bucketLaw n).ev g = avg g := by
  unfold Short2755.Primary.RateAudit.Law.ev bucketLaw avg
  rw [← mul_sum]; ring

theorem mass_nonneg (k : Fin 3) {n : ℕ} (a : Bucket n) : 0 ≤ ordinaryMass k a := by
  unfold ordinaryMass avg
  refine div_nonneg (sum_nonneg fun _ _ => ?_) (Nat.cast_nonneg _)
  unfold Masks.ind; split_ifs <;> norm_num

/-- The score `X = C · ordinaryMass`. -/
def Z (k : Fin 3) (n : ℕ) : Bucket n → ℚ := fun a => Load.unitCap k * ordinaryMass k a

theorem Z_nonneg (k : Fin 3) (n : ℕ) (a : Bucket n) : 0 ≤ Z k n a :=
  mul_nonneg (Load.capPos k) (mass_nonneg k a)

theorem fee1_eq (k : Fin 3) (i : Fin 28) (θ : ℚ) :
    fee1 (bucketLaw (i.val+1)) (Z k (i.val+1)) θ = rd k i (ordFeeAt θ) := by
  rw [rd_ordFeeAt]; unfold fee1; rw [ev_bucketLaw]; rfl

theorem fee1_anti (k : Fin 3) (n : ℕ) {θ θ' : ℚ} (h0 : 0 ≤ θ) (h : θ ≤ θ') :
    fee1 (bucketLaw n) (Z k n) θ' ≤ fee1 (bucketLaw n) (Z k n) θ := by
  unfold fee1 Short2755.Primary.RateAudit.Law.ev
  exact sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
    (Draw2754P.DiagLemmas.fee_antitone h0 h (Z_nonneg k n c)) ((bucketLaw n).pos c)

/-! ### (2) from the literals -/

/-- `m = dyad a / u^q`. -/
def mLit (k : Fin 3) (i : Fin 28) : ℚ := dyad (literal k.val i.val).1 / (Event.width k:ℚ)^(i.val+1)
/-- `f = dyad d / u^q`. -/
def fLit (k : Fin 3) (i : Fin 28) : ℚ := dyad (literal k.val i.val).2 / (Event.width k:ℚ)^(i.val+1)

theorem quoteFirst_le (k : Fin 3) (i : Fin 28) :
    quoteFirst candidatePlan k i ≤ Load.unitCap k * mLit k i := by
  have e := initialBill _ _ 0 (fullTable k i).fits (by decide)
  rw [(fullTable k i).values.1] at e
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right e (by positivity : 0 ≤ (Event.width k:ℚ)^(i.val+1))) (Load.capPos k)

theorem quoteOwners_le (k : Fin 3) (i : Fin 28) :
    quoteOwners candidatePlan k i ≤ Load.unitCap k * fLit k i := by
  have e := initialBill _ _ 16 (fullTable k i).fits (by decide)
  rw [(fullTable k i).values.2] at e
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right e (by positivity : 0 ≤ (Event.width k:ℚ)^(i.val+1))) (Load.capPos k)

theorem T0_le (k : Fin 3) (i : Fin 28) : rd k i (ordFeeAt 0) ≤ Load.unitCap k * mLit k i := by
  have h := firstCellRate (k := k) selectedPlan i
  have e : tableRead Load.linearFee k i = repairRate k i + rd k i (ordFeeAt 0) := by
    rw [tableRead_eq, ← rd_first_eq, ← repair_read]
    exact rd_add k i (fun p => p.repair) (fun p => p.first)
  rw [e] at h
  linarith [quoteFirst_le k i]

theorem Twidth_le (k : Fin 3) (i : Fin 28) :
    rd k i (ordFeeAt Moment.width) ≤ Load.unitCap k * fLit k i := by
  have h1 : tableRead Draw2754P.trueDirectFee k i ≤ tableRead Load.directFee k i := by
    unfold tableRead
    exact avgMono fun b => Draw2754P.trueDirectFee_le _
  have h2 : tableRead Load.directFee k i ≤ repairRate k i + quoteOwners candidatePlan k i :=
    cellDirect k (Nat.succ_pos i.val) i.isLt (selectedPlan.nz k i) (selectedPlan.step k i)
      (selectedPlan.last k i)
  have e : tableRead Draw2754P.trueDirectFee k i = repairRate k i + rd k i (ordFeeAt Moment.width) := by
    rw [tableRead_eq, ← ordFee0_eq_at, ← repair_read]
    exact rd_add k i (fun p => p.repair) (fun p => Draw2754P.ordFee0 p)
  rw [e] at h1
  linarith [quoteOwners_le k i]

/-! ### The cell -/

/-- Three lanes: `m` below 14, `h` at 14 and 15, `f` from 16. -/
def lanes3 (m h f : ℚ) : ℕ → ℚ := fun r => if r < 14 then m else if r < 16 then h else f

theorem width_pos : (0:ℚ) < Moment.width := by decide +kernel

theorem Th_nonneg (r : ℕ) : 0 ≤ Th Moment.width r := by
  unfold Th; split_ifs
  · exact le_rfl
  · have := width_pos; positivity

theorem Th_ge {r n : ℕ} (hn : n ≤ 16) (hr : n ≤ r) (h0 : r ≠ 0) :
    Moment.width * 2^n / 2^16 ≤ Th Moment.width r := by
  unfold Th
  rw [if_neg h0]
  have hp : (2:ℚ)^n ≤ 2^r := pow_le_pow_right₀ (by norm_num) hr
  have := width_pos
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith

theorem width_le_Th {r : ℕ} (hr : 16 ≤ r) : Moment.width ≤ Th Moment.width r := by
  have e : Moment.width * 2^16 / 2^16 = Moment.width := by ring
  exact (le_of_eq e.symm).trans (Th_ge le_rfl hr (by omega))

/-- The three `T` bounds of a three-lane cell: `T(0) ≤ C m`, `T(width/4) ≤ C h`, `T(width) ≤ C f`. -/
def TBounds (k : Fin 3) (i : Fin 28) (m h f : ℚ) : Prop :=
  rd k i (ordFeeAt 0) ≤ Load.unitCap k * m ∧
  rd k i (ordFeeAt (Moment.width/4)) ≤ Load.unitCap k * h ∧
  rd k i (ordFeeAt Moment.width) ≤ Load.unitCap k * f

theorem lane3_ok (k : Fin 3) (i : Fin 28) {m h f : ℚ} (hT : TBounds k i m h f) (r : ℕ) :
    fee1 (bucketLaw (i.val+1)) (Z k (i.val+1)) (Th Moment.width r) ≤
      Load.unitCap k * lanes3 m h f r := by
  have hw := width_pos
  unfold lanes3
  split_ifs with h1 h2
  · refine (fee1_anti k _ le_rfl (Th_nonneg r)).trans ?_
    rw [fee1_eq]; exact hT.1
  · have e : Moment.width * 2^14 / 2^16 = Moment.width/4 := by ring
    refine (fee1_anti k _ (by positivity) ((le_of_eq e.symm).trans (Th_ge (n := 14) (by norm_num) (by omega) (by omega)))).trans ?_
    rw [fee1_eq]; exact hT.2.1
  · have e : Moment.width * 2^16 / 2^16 = Moment.width := by ring
    refine (fee1_anti k _ hw.le ((le_of_eq e.symm).trans (Th_ge (n := 16) le_rfl (by omega) (by omega)))).trans ?_
    rw [fee1_eq]; exact hT.2.2

/-- The zero offers. -/
def zeroOffers : Uniform2754.ChainDetailed.Product.Offers := ⟨fun _ _ => 0, fun _ _ => []⟩

theorem zeroReceipt (q : ℕ) :
    Uniform2754.ChainDetailed.Product.Receipt q (fun _ _ _ => 0) zeroOffers (fun _ _ => 0) where
  nz := fun _ _ _ _ _ _ => le_rfl
  anti := fun _ _ _ _ _ _ => le_rfl
  wt := fun _ _ _ _ it hit => by simp [zeroOffers] at hit
  step := fun _ _ _ _ _ _ => by
    simp [Uniform2754.ChainDetailed.Product.StepHolds, Uniform2754.ChainDetailed.Product.stepSum,
      zeroOffers]
  last := fun _ _ _ _ => le_rfl

theorem zeroModel (q : ℕ) :
    Uniform2754.ChainDetailed.Product.Model q zeroOffers (fun _ _ => 0) (fun _ _ _ => 0) where
  term := fun _ _ _ _ => le_rfl
  recur := fun _ _ _ _ _ _ => by
    simp [Uniform2754.ChainDetailed.Product.stepSum, zeroOffers]

/-- **A three-lane cell** on the zero page: one root of weight 1, `ν` uniform on buckets,
`Z = C · ordinaryMass`, `a = 1`, `b = 0`, `t16 = width`, `st` false, lanes `lanes3 m h f`. Its only
input is `TBounds k i m h f`. -/
def threeLaneCell (k : Fin 3) (i : Fin 28) (m h f : ℚ) (hT : TBounds k i m h f) : CellDataC k i where
  ι := Unit
  C := Bucket (i.val+1)
  finι := inferInstance
  finC := inferInstance
  w := fun _ => 1
  ν := fun _ => bucketLaw (i.val+1)
  Z := fun _ => Z k (i.val+1)
  L := fun _ => lanes3 m h f
  a := 1
  b := 0
  t16 := Moment.width
  hw0 := fun _ => zero_le_one
  hZ := fun _ c => Z_nonneg k _ c
  ha := zero_le_one
  hb := le_rfl
  hab := by norm_num
  ht := width_pos
  hwid := by ring
  hfeeAt := fun θ _ => by
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
    rw [fee1_eq]
  q := i.val+1
  V := fun _ _ _ => 0
  Cst := fun _ _ _ => 0
  O := zeroOffers
  G := fun _ _ => 0
  R := zeroReceipt _
  M := zeroModel _
  st := fun _ => False
  rs := fun _ => ⟨1, 0, 0, 0, 0⟩
  sc := fun _ => 0
  hroot := fun _ h => h.elim
  hsc := fun _ h => h.elim
  hL := fun _ h => h.elim
  rootCost := fun _ h => h.elim
  scalarLane := fun _ _ r _ => lane3_ok k i hT r

theorem threeLane_meanRoot (k : Fin 3) (i : Fin 28) (m h f : ℚ) (hT : TBounds k i m h f) :
    (threeLaneCell k i m h f hT).meanRoot = m := by
  show ∑ _j : Unit, (1:ℚ) * lanes3 m h f 0 = m
  rw [Fintype.sum_unique]; simp [lanes3]

theorem threeLane_feeRoot (k : Fin 3) (i : Fin 28) (m h f : ℚ) (hT : TBounds k i m h f) :
    (threeLaneCell k i m h f hT).feeRoot = f := by
  show ∑ _j : Unit, (1:ℚ) * Phi 1 0 (lanes3 m h f) 0 = f
  rw [Fintype.sum_unique]; simp [Phi, lanes3]

/-- The diagonal readout at the choice d = 2: `diagRoot ≤ 4 h / 7`. -/
theorem threeLane_diagRoot_le (k : Fin 3) (i : Fin 28) (m h f : ℚ) (hT : TBounds k i m h f) :
    (threeLaneCell k i m h f hT).diagRoot ≤ 4 * h / 7 := by
  show qCell 1 0 (fun _ : Unit => lanes3 m h f) (fun _ => 1) ≤ 4 * h / 7
  unfold qCell
  refine (min_le_right _ _).trans ((Finset.inf'_le _ (Finset.mem_range.mpr (by norm_num : 2 < 16))).trans ?_)
  rw [Fintype.sum_unique]
  simp [Phi, lanes3]
  ring_nf; exact le_rfl

theorem threeLane_diagRoot_le_mean (k : Fin 3) (i : Fin 28) (m h f : ℚ) (hT : TBounds k i m h f) :
    (threeLaneCell k i m h f hT).diagRoot ≤ m / 2 := by
  show qCell 1 0 (fun _ : Unit => lanes3 m h f) (fun _ => 1) ≤ m / 2
  unfold qCell
  refine (min_le_left _ _).trans ?_
  rw [Fintype.sum_unique]; simp [lanes3]

theorem threeLane_diagRoot_le_fee (k : Fin 3) (i : Fin 28) (m h f : ℚ) (hT : TBounds k i m h f) :
    (threeLaneCell k i m h f hT).diagRoot ≤ f := by
  show qCell 1 0 (fun _ : Unit => lanes3 m h f) (fun _ => 1) ≤ f
  unfold qCell
  refine (min_le_right _ _).trans ((Finset.inf'_le _ (Finset.mem_range.mpr (by norm_num : 0 < 16))).trans ?_)
  rw [Fintype.sum_unique]; simp [Phi, lanes3]; norm_num

theorem TBounds_lit (k : Fin 3) (i : Fin 28) : TBounds k i (mLit k i) (mLit k i) (fLit k i) := by
  refine ⟨T0_le k i, ?_, Twidth_le k i⟩
  have hw := width_pos
  exact ((fee1_eq k i _).symm.le.trans (fee1_anti k _ le_rfl (by positivity))).trans
    ((fee1_eq k i 0).le.trans (T0_le k i))

/-- **The scalar cell** (Columns §2): the three-lane cell at the literals `(m, m, f)`; no open input. -/
def scalarCell (k : Fin 3) (i : Fin 28) : CellDataC k i :=
  threeLaneCell k i (mLit k i) (mLit k i) (fLit k i) (TBounds_lit k i)

theorem scalarCell_meanRoot (k : Fin 3) (i : Fin 28) : (scalarCell k i).meanRoot = mLit k i :=
  threeLane_meanRoot k i _ _ _ _

theorem scalarCell_feeRoot (k : Fin 3) (i : Fin 28) : (scalarCell k i).feeRoot = fLit k i :=
  threeLane_feeRoot k i _ _ _ _

end
end Short2755.Primary.RootGame.Alias29.Reentry.ScalarCell
