import Uniform2752FinalPDiagLemmas
import Uniform2752FinalPFromDrawsOffsetATrue
import Uniform2752FinalPCellDiagMix

/-!
Statement and proofs; built by the lead before landing.

Statement first. `Product.cellBounds` (note A33 3.3): the three per-cell bounds of one Product cell `(k,i)` from ONE receipt, as a statement over abstract data, with the table
data and the physical items 11-12 as hypotheses. No old counterpart (new module); written against the landed `Draw2754P.DiagLemmas` (`fee_secant`, `diagAt_le_half`,
`diagAt_le_env`, `fee_zero`), `RootGame.mono/add/mul`, `Reentry.cellMean`, `trueDirectFee` (Uniform2752FinalPFromDrawsOffsetATrue). Namespace `Reentry`.
Data: a finite index `j` of root counts `k'` with weights `w j >= 0` (`p_{q,u}(k')`), for each root a law `nu j` on a coin type with ordinary scores `Z j c >= 0` (the
`p.pre.amount (fun _ => 0)` of the cell's blocks conditioned on the root), and the store readouts `L j r` (the root lane values `V 0 <k',0,0,0,0> r / (rho^(q-k') 2^172)`, the scalar bank
for `k' >= 9` being a root with its own `L`), lane thresholds `Th t16 r := 0 (r = 0), t16 * 2^r/2^16 (r >= 1)` with `width = (a + 2b) * t16`, `a + b = 1`, `a,b >= 0`
(`a = 1, b = 0` at `u = 16`; `a = 15/82, b = 67/82` at `u = 32`).
`fee1 nu Z theta := nu.ev (fun c => Moment.fee theta (Z c))`, `diag1 nu Z := nu.ev (fun c => diagAt width (Z c))`, `Phi j d := a * L j (16-d) + b * L j (17-d)`,
`qRoot j := min (L j 0/2) (inf' d < 16, Phi j d/(2 - (1/2)^d))`.
Physical hypotheses (status (c), OPEN items 11-12 and the root decomposition; nothing here proves them):
* `hfee : rd k i ordFee0 = sum_j w j * fee1 (nu j) (Z j) width`, `hdiag : rd k i ordDiag = sum_j w j * diag1 (nu j) (Z j)` (the cell read is the root mixture; `rd k i f` is
  `(actualGrid.dist k i).ev (fun b => f (actualGrid.cell k i b))`, equal to `tableRead f k i` by `cellMean`);
* `hrep : rd k i (fun p => p.repair) = repairRate k i`;
* `hmean : rd k i (fun p => p.first) <= unitCap k * sum_j w j * L j 0`;
* `lane : forall j, forall r <= 48, fee1 (nu j) (Z j) (Th t16 r) <= unitCap k * L j r` (the checked lane table at the cell).
Conclusions: `cellMean : tableRead Load.linearFee k i <= repairRate k i + unitCap k * sum_j w j * L j 0`; `cellFee : tableRead trueDirectFee k i <= repairRate k i + unitCap k *
sum_j w j * Phi j 0`; `cellDiag : rd k i ordDiag <= unitCap k * sum_j w j * qRoot j`. Proof: `fee1_secant` (pointwise `fee_secant`, `RootGame.mono/add/mul`), `diag1_le_half` (`diagAt_le_half`
with `fee_zero`), `diag1_le_env` (`diagAt_le_env`, `l = (1/2)^d`), the lane identities `l*width = a Th(16-d) + b Th(17-d)`.
Joint satisfiability: `L j r := fee1 (nu j) (Z j) (Th t16 r) / unitCap k` makes `lane` `le_rfl` when `unitCap k > 0`; the other hypotheses are the cell decomposition.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths RateAudit Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

def rd (k : Fin 3) (i : Fin 28) (f : Block → ℚ) : ℚ :=
  (actualGrid.dist k i).ev (fun b => f (actualGrid.cell k i b))

theorem tableRead_eq (k : Fin 3) (i : Fin 28) (f : Block → ℚ) : tableRead f k i = rd k i f :=
  (cellMean k i f).symm

theorem rd_add (k : Fin 3) (i : Fin 28) (f g : Block → ℚ) : rd k i (fun p => f p + g p) = rd k i f + rd k i g := by
  unfold rd
  exact RootGame.add _ _ _

variable {C : Type} [Fintype C]

def fee1 (ν : Law C) (Z : C → ℚ) (θ : ℚ) : ℚ := ν.ev (fun c => Moment.fee θ (Z c))
def diag1 (ν : Law C) (Z : C → ℚ) : ℚ := ν.ev (fun c => Draw2754P.diagAt Moment.width (Z c))

/-- The lane thresholds: `0` at `r = 0`, then `t16 * 2^r/2^16` (so `Th 16 = t16`, `Th 17 = 2 t16`). -/
def Th (t16 : ℚ) (r : ℕ) : ℚ := if r = 0 then 0 else t16 * 2^r / 2^16

theorem fee1_secant (ν : Law C) (Z : C → ℚ) (hZ : ∀ c, 0 ≤ Z c) {t1 t2 a b : ℚ} (h1 : 0 < t1) (h2 : 0 < t2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    fee1 ν Z (a*t1 + b*t2) ≤ a * fee1 ν Z t1 + b * fee1 ν Z t2 := by
  unfold fee1
  rw [← RootGame.mul,← RootGame.mul,← RootGame.add]
  exact RootGame.mono ν fun c => Draw2754P.DiagLemmas.fee_secant h1 h2 ha hb hab (hZ c)

theorem diag1_le_half (ν : Law C) (Z : C → ℚ) (hZ : ∀ c, 0 ≤ Z c) :
    diag1 ν Z ≤ fee1 ν Z 0 / 2 := by
  unfold diag1 fee1
  rw [← RootGame.div]
  refine RootGame.mono ν fun c => ?_
  show Draw2754P.diagAt Moment.width (Z c) ≤ Moment.fee 0 (Z c) / 2
  rw [Draw2754P.DiagLemmas.fee_zero (hZ c)]
  exact Draw2754P.DiagLemmas.diagAt_le_half (by decide +kernel : (0:ℚ) < Moment.width) (hZ c)

theorem diag1_le_env (ν : Law C) (Z : C → ℚ) (hZ : ∀ c, 0 ≤ Z c) {l : ℚ} (hl : 0 < l) (hl1 : l ≤ 1) :
    diag1 ν Z ≤ fee1 ν Z (l * Moment.width) / (2 - l) := by
  unfold diag1 fee1
  rw [← RootGame.div]
  exact RootGame.mono ν fun c =>
    Draw2754P.DiagLemmas.diagAt_le_env (by decide +kernel : (0:ℚ) < Moment.width) hl hl1 (hZ c)

theorem Th_sixteen (t16 : ℚ) : Th t16 16 = t16 := by
  unfold Th
  rw [if_neg (by norm_num)]
  ring

theorem Th_seventeen (t16 : ℚ) : Th t16 17 = 2 * t16 := by
  unfold Th
  rw [if_neg (by norm_num)]
  ring

theorem Th_shift (t16 : ℚ) {d : ℕ} (hd : d ≤ 15) :
    ((1:ℚ)/2)^d * t16 = Th t16 (16 - d) ∧ ((1:ℚ)/2)^d * (2*t16) = Th t16 (17 - d) := by
  have e1 : (2:ℚ)^16 = 2^(16-d) * 2^d := by rw [← pow_add]; congr 1; omega
  have e2 : (2:ℚ)^16 = 2^(17-d) * 2^d / 2 := by
    have h17 : (2:ℚ)^17 = 2^(17-d) * 2^d := by rw [← pow_add]; congr 1; omega
    have : (2:ℚ)^17 = 2 * 2^16 := by norm_num
    linarith
  have h1 : (16 - d) ≠ 0 := by omega
  have h2 : (17 - d) ≠ 0 := by omega
  constructor
  · symm
    unfold Th
    rw [if_neg h1,e1,one_div,inv_pow]
    field_simp
  · symm
    unfold Th
    rw [if_neg h2,e2,one_div,inv_pow]
    field_simp
    try ring

variable {ι : Type} [Fintype ι]

/-- The lane readout of one root at the cell width: `Phi d = a L(16-d) + b L(17-d)`. -/
def Phi (a b : ℚ) (L : ℕ → ℚ) (d : ℕ) : ℚ := a * L (16 - d) + b * L (17 - d)

def qRoot (a b : ℚ) (L : ℕ → ℚ) : ℚ :=
  min (L 0 / 2) (Finset.inf' (Finset.range 16) ⟨0,by simp⟩ (fun d => Phi a b L d / (2 - ((1:ℚ)/2)^d)))

theorem root_fee (ν : Law C) (Z : C → ℚ) (hZ : ∀ c, 0 ≤ Z c) (L : ℕ → ℚ) (cap a b t16 : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (ht : 0 < t16) (hwid : (a + 2*b) * t16 = Moment.width)
    (lane : ∀ r, r ≤ 48 → fee1 ν Z (Th t16 r) ≤ cap * L r) :
    fee1 ν Z Moment.width ≤ cap * Phi a b L 0 := by
  have w : Moment.width = a * Th t16 16 + b * Th t16 17 := by
    rw [Th_sixteen,Th_seventeen,← hwid]; ring
  rw [w]
  refine (fee1_secant ν Z hZ (by rw [Th_sixteen]; exact ht) (by rw [Th_seventeen]; linarith) ha hb hab).trans ?_
  have l1 := lane 16 (by norm_num)
  have l2 := lane 17 (by norm_num)
  unfold Phi
  simp only [Nat.sub_zero]
  nlinarith [mul_le_mul_of_nonneg_left l1 ha, mul_le_mul_of_nonneg_left l2 hb]

theorem root_diag (ν : Law C) (Z : C → ℚ) (hZ : ∀ c, 0 ≤ Z c) (L : ℕ → ℚ) (cap a b t16 : ℚ) (hcap : 0 ≤ cap)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (ht : 0 < t16) (hwid : (a + 2*b) * t16 = Moment.width)
    (lane : ∀ r, r ≤ 48 → fee1 ν Z (Th t16 r) ≤ cap * L r) :
    diag1 ν Z ≤ cap * qRoot a b L := by
  have first : diag1 ν Z ≤ cap * (L 0 / 2) := by
    refine (diag1_le_half ν Z hZ).trans ?_
    have l0 := lane 0 (by norm_num)
    have : Th t16 0 = 0 := by unfold Th; simp
    rw [this] at l0
    linarith
  have second : diag1 ν Z ≤ cap * Finset.inf' (Finset.range 16) ⟨0,by simp⟩
      (fun d => Phi a b L d / (2 - ((1:ℚ)/2)^d)) := by
    have key : ∀ d ∈ Finset.range 16, diag1 ν Z ≤ cap * (Phi a b L d / (2 - ((1:ℚ)/2)^d)) := by
      intro d hd
      have hd15 : d ≤ 15 := by have := Finset.mem_range.mp hd; omega
      have hl : (0:ℚ) < ((1:ℚ)/2)^d := by positivity
      have hl1 : ((1:ℚ)/2)^d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h2 : (0:ℚ) < 2 - ((1:ℚ)/2)^d := by linarith
      refine (diag1_le_env ν Z hZ hl hl1).trans ?_
      obtain ⟨s1,s2⟩ := Th_shift t16 hd15
      have e : ((1:ℚ)/2)^d * Moment.width = a * Th t16 (16-d) + b * Th t16 (17-d) := by
        rw [← s1,← s2,← hwid]; ring
      rw [e]
      have t1 : 0 < Th t16 (16-d) := by rw [← s1]; positivity
      have t2 : 0 < Th t16 (17-d) := by rw [← s2]; positivity
      have sec := fee1_secant ν Z hZ t1 t2 ha hb hab
      have l1 := lane (16-d) (by omega)
      have l2 := lane (17-d) (by omega)
      have h2' := h2.ne'
      rw [div_le_iff₀ h2]
      have : fee1 ν Z (a * Th t16 (16-d) + b * Th t16 (17-d)) ≤ cap * Phi a b L d := by
        unfold Phi
        nlinarith [mul_le_mul_of_nonneg_left l1 ha, mul_le_mul_of_nonneg_left l2 hb]
      calc _ ≤ cap * Phi a b L d := this
        _ = cap * (Phi a b L d / (2 - ((1:ℚ)/2)^d)) * (2 - ((1:ℚ)/2)^d) := by field_simp
    have : diag1 ν Z ≤ cap * Finset.inf' (Finset.range 16) ⟨0,by simp⟩
        (fun d => Phi a b L d / (2 - ((1:ℚ)/2)^d)) := by
      obtain ⟨d,hd,hmin⟩ := Finset.exists_mem_eq_inf' (s := Finset.range 16) ⟨0,by simp⟩
        (fun d => Phi a b L d / (2 - ((1:ℚ)/2)^d))
      rw [hmin]
      exact key d hd
    exact this
  unfold qRoot
  rcases min_choice (L 0 / 2) (Finset.inf' (Finset.range 16) ⟨0,by simp⟩
    (fun d => Phi a b L d / (2 - ((1:ℚ)/2)^d))) with h | h
  · rw [h]; exact first
  · rw [h]; exact second

theorem cellBounds (k : Fin 3) (i : Fin 28) (w : ι → ℚ) (ν : ι → Law C) (Z : ι → C → ℚ) (L : ι → ℕ → ℚ)
    (a b t16 : ℚ) (hw0 : ∀ j, 0 ≤ w j) (hZ : ∀ j c, 0 ≤ Z j c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (ht : 0 < t16) (hwid : (a + 2*b) * t16 = Moment.width)
    (hfee : rd k i Draw2754P.ordFee0 = ∑ j, w j * fee1 (ν j) (Z j) Moment.width)
    (hdiag : rd k i Draw2754P.ordDiag = ∑ j, w j * diag1 (ν j) (Z j))
    (hrep : rd k i (fun p => p.repair) = repairRate k i)
    (hmean : rd k i (fun p => p.first) ≤ Load.unitCap k * ∑ j, w j * L j 0)
    (lane : ∀ j r, r ≤ 48 → fee1 (ν j) (Z j) (Th t16 r) ≤ Load.unitCap k * L j r) :
    tableRead Load.linearFee k i ≤ repairRate k i + Load.unitCap k * ∑ j, w j * L j 0 ∧
    tableRead Draw2754P.trueDirectFee k i ≤ repairRate k i + Load.unitCap k * ∑ j, w j * Phi a b (L j) 0 ∧
    rd k i Draw2754P.ordDiag ≤ Load.unitCap k * ∑ j, w j * qRoot a b (L j) := by
  have hc : 0 ≤ Load.unitCap k := Load.capPos k
  refine ⟨?_,?_,?_⟩
  · rw [tableRead_eq]
    have : rd k i Load.linearFee = rd k i (fun p => p.repair) + rd k i (fun p => p.first) :=
      rd_add k i (fun p => p.repair) (fun p => p.first)
    rw [this,hrep]
    exact add_le_add le_rfl hmean
  · rw [tableRead_eq]
    have : rd k i Draw2754P.trueDirectFee = rd k i (fun p => p.repair) + rd k i Draw2754P.ordFee0 :=
      rd_add k i (fun p => p.repair) Draw2754P.ordFee0
    rw [this,hrep,hfee]
    refine add_le_add le_rfl ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := root_fee (ν j) (Z j) (hZ j) (L j) (Load.unitCap k) a b t16 ha hb hab ht hwid (lane j)
    calc w j * fee1 (ν j) (Z j) Moment.width ≤ w j * (Load.unitCap k * Phi a b (L j) 0) :=
          mul_le_mul_of_nonneg_left this (hw0 j)
      _ = Load.unitCap k * (w j * Phi a b (L j) 0) := by ring
  · rw [hdiag,Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := root_diag (ν j) (Z j) (hZ j) (L j) (Load.unitCap k) a b t16 hc ha hb hab ht hwid (lane j)
    calc w j * diag1 (ν j) (Z j) ≤ w j * (Load.unitCap k * qRoot a b (L j)) :=
          mul_le_mul_of_nonneg_left this (hw0 j)
      _ = Load.unitCap k * (w j * qRoot a b (L j)) := by ring

#print axioms rd_add
#print axioms fee1_secant
#print axioms diag1_le_half
#print axioms diag1_le_env
#print axioms Th_shift
#print axioms root_fee
#print axioms root_diag
#print axioms cellBounds
end
end Short2755.Primary.RootGame.Alias29.Reentry
