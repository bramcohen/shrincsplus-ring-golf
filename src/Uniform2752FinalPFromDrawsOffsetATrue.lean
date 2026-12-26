import Uniform2752FinalPFromDrawsOffsetA

/-! Statement and proofs; built by the lead before landing.

Adapted from `Uniform2752FinalPFromDrawsOffsetA.lean` (on main): `value_fee_split`, `ordFee`, `sumFee_ordFee`, `billOrdinary`, `billGrid`, `fromDrawsOffsetA`.
Changes: the bill is bounded by the TRUE direct fee `trueDirectFee p := p.repair + ordFee0 p`, `ordFee0 p := p.mu.ev (fun c => Moment.fee width (p.pre.amount (fun _ => 0) c))`
(the repair plus the value at the ordinary amounts), instead of `Load.directFee p = p.repair + min p.direct p.first` (which carries the Cauchy-Schwarz guard `min`).
The landed statement that used `Load.directFee` is `value_fee_split` (via `ordFee c p := Load.directFee p + c*ordDiag p`, the step `hmin := le_min B1 B2`), hence
`billOrdinary`, `billGrid` (right-hand side `r*(g.sumFee Load.directFee + (width/w0-1)*tableCost quoteDiag)`) and `fromDrawsOffsetA` (hypothesis
`regular : ratio P*g.sumFee Load.directFee + reserve <= a/10^6`). The new ones replace it: `ordFeeT c p := trueDirectFee p + c*ordDiag p`;
`value_fee_splitT : p.value (Moment.fee w0) <= ordFeeT (width/w0-1) p` (the same proof, step A without `hmin`: the repair `p.mu.ev p.extra` and `ordFee0 p` come out of `A` exactly);
`trueDirectFee_le : trueDirectFee p <= Load.directFee p` (`le_min B1 B2`, the two bounds of the old proof stated as `ordFee0_le_direct`, `ordFee0_le_first`);
`sumFee_ordFeeT`, `billOrdinaryT`, `billGridT` and `fromDrawsOffsetAT` with `regular : ratio P*g.sumFee trueDirectFee + reserve <= a/10^6` (the only change in the
statement of `fromDrawsOffsetA`; the proof is copied, `reg_arith`/`close_arith` are reused). Since `trueDirectFee <= directFee`, `regular` of the landed chain implies this
`regular`, never the converse. All other hypotheses and the conclusion are those of `fromDrawsOffsetA`.
Open inputs: as in `fromDrawsOffsetA` (`cellDiag`, `diagL`, `hdb`, ...); `regular` is now a bound on `sumFee trueDirectFee`, (c) numeric for the candidate.
Joint satisfiability: the same as for `fromDrawsOffsetA` (`quoteDiag` the cell mean of `ordDiag`, `dOff = cutoff P`), `regular` with `reserve := 0` and `a := 10^6*ratio P*g.sumFee trueDirectFee`.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Draw2754P
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix Distinct Census Batch
open _root_.Alias29.U2754.Digest ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 90000000
set_option maxRecDepth 90000
set_option exponentiation.threshold 100000


def ordFee0 (p : _root_.Short2755.Primary.RootGame.Alias29.Block) : ℚ :=
  p.μ.ev (fun c => Moment.fee width (p.pre.amount (fun _ => 0) c))

/-- The repair plus the value at the ordinary amounts (no `min direct first`). -/
def trueDirectFee (p : _root_.Short2755.Primary.RootGame.Alias29.Block) : ℚ := p.repair + ordFee0 p

theorem ordFee0_le_direct (p : _root_.Short2755.Primary.RootGame.Alias29.Block) : ordFee0 p ≤ p.direct := by
  have h := p.pre.averaged p.hq (fun _ => 0) (fun _ => le_rfl)
  rw [RootGame.const,zero_add] at h
  exact h

theorem ordFee0_le_first (p : _root_.Short2755.Primary.RootGame.Alias29.Block) : ordFee0 p ≤ p.first := by
  have hw : (0:ℚ) < width := by decide +kernel
  have sp : ∀ i, 0 ≤ p.pre.amount (fun _ => 0) i := fun i =>
    add_nonneg le_rfl (sum_nonneg fun j _ => mul_nonneg (p.pre.pos j) (p.pre.obs j i))
  have h1 : ∀ i, Moment.fee width (p.pre.amount (fun _ => 0) i) ≤ ∑ j, p.pre.x j * p.pre.g j i := by
    intro i
    have h := Moment.optimalAt (b := width) hw (sp i)
    have h0 : ((0:ℚ))^2/(4*width) = 0 := by simp
    have e : p.pre.amount (fun _ => 0) i = ∑ j, p.pre.x j * p.pre.g j i := by
      change 0 + ∑ j, p.pre.x j * p.pre.g j i = _
      rw [zero_add]
    linarith only [h,h0,e]
  refine (RootGame.mono p.μ h1).trans ?_
  rw [interchange p.μ (fun j i => p.pre.x j * p.pre.g j i)]
  apply sum_le_sum
  intro j _
  rw [RootGame.mul]
  exact mul_le_mul_of_nonneg_left (p.pre.first j) (p.pre.pos j)

theorem trueDirectFee_le (p : _root_.Short2755.Primary.RootGame.Alias29.Block) : trueDirectFee p ≤ Load.directFee p := by
  have hd : Load.directFee p = p.μ.ev p.extra + min p.direct p.first := rfl
  have hr : p.repair = p.μ.ev p.extra := rfl
  unfold trueDirectFee
  rw [hd,hr]
  exact add_le_add le_rfl (le_min (ordFee0_le_direct p) (ordFee0_le_first p))

theorem trueDirectFee_nn (p : _root_.Short2755.Primary.RootGame.Alias29.Block) : 0 ≤ trueDirectFee p := by
  have hr : 0 ≤ p.repair :=
    sum_nonneg fun i _ => mul_nonneg (p.μ.pos i) (p.extraPos i)
  have ho : 0 ≤ ordFee0 p :=
    sum_nonneg fun i _ => mul_nonneg (p.μ.pos i) (Moment.nonneg (by decide +kernel : (0:ℚ) < width) _)
  exact add_nonneg hr ho

/-- The true direct fee plus `c` times the diagonal of the ordinary part. -/
def ordFeeT (c : ℚ) (p : _root_.Short2755.Primary.RootGame.Alias29.Block) : ℚ :=
  trueDirectFee p + c * ordDiag p

theorem value_fee_splitT (p : _root_.Short2755.Primary.RootGame.Alias29.Block) {w0 : ℚ} (hw0 : 0 < w0)
    (hle : w0 ≤ width) : p.value (Moment.fee w0) ≤ ordFeeT (width/w0 - 1) p := by
  have hw : (0:ℚ) < width := by decide +kernel
  have sp : ∀ i, 0 ≤ p.pre.amount (fun _ => 0) i := fun i =>
    add_nonneg le_rfl (sum_nonneg fun j _ => mul_nonneg (p.pre.pos j) (p.pre.obs j i))
  have dec : ∀ i, p.pre.amount p.extra i = p.extra i + p.pre.amount (fun _ => 0) i := by
    intro i
    change p.extra i + ∑ j, p.pre.x j * p.pre.g j i =
      p.extra i + (0 + ∑ j, p.pre.x j * p.pre.g j i)
    rw [zero_add]
  have A : p.value (Moment.fee w0) ≤ p.μ.ev (fun i => p.extra i +
      Moment.fee width (p.pre.amount (fun _ => 0) i) +
      (width/w0 - 1) * diagAt width (p.pre.amount (fun _ => 0) i)) := by
    unfold _root_.Short2755.Primary.RootGame.Alias29.Block.value
    apply RootGame.mono
    intro i
    rw [dec i]
    exact fee_split_opt hw0 (p.extraPos i) (sp i)
  rw [RootGame.add,RootGame.add,RootGame.mul] at A
  have hr : p.repair = p.μ.ev p.extra := rfl
  have hf : ordFee0 p = p.μ.ev (fun i => Moment.fee width (p.pre.amount (fun _ => 0) i)) := rfl
  have ho : ordDiag p = p.μ.ev (fun i => diagAt width (p.pre.amount (fun _ => 0) i)) := rfl
  unfold ordFeeT trueDirectFee
  rw [hr,hf,ho]
  linarith only [A]

theorem ordFeeT_nn {c : ℚ} (hc : 0 ≤ c) (p : _root_.Short2755.Primary.RootGame.Alias29.Block) :
    0 ≤ ordFeeT c p :=
  add_nonneg (trueDirectFee_nn p) (mul_nonneg hc (ordDiag_nn p))

theorem sumFee_ordFeeT {B : Type} [Fintype B] (g : Load.Grid B) (c : ℚ) :
    g.sumFee (ordFeeT c) = g.sumFee trueDirectFee + c * g.sumFee ordDiag := by
  unfold Load.Grid.sumFee ordFeeT
  rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro u _
  ring

theorem billOrdinaryT {I J B : Type} [Fintype I] [Fintype J] [Fintype B] {μ : Law I} {x : J → I → ℚ}
    (d : Mixture μ x B) {w0 : ℚ} (hw0 : 0 < w0) (hle : w0 ≤ width) :
    μ.ev (Moment.bill w0 x) ≤ ∑ i, d.rate i * ordFeeT (width/w0 - 1) (d.b i) := by
  unfold Moment.bill
  rw [interchange μ (fun j i => Moment.fee w0 (x j i))]
  have h2 : (0:ℚ) ≤ 2*w0 := by linarith
  refine (d.covers (Moment.fee w0) ?_ (fun _ _ => Moment.nonneg hw0 _)).trans ?_
  · simp [Moment.fee,Moment.cut,min_eq_left h2]
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (value_fee_splitT (d.b i) hw0 hle) (d.pos i)

theorem billGridT {X K B I : Type} [Fintype X] [DecidableEq X] [Fintype K] [Fintype B] [Fintype I]
    (g : Load.Grid B) (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows)
    (ν : Law K) (m : K → Mask X) (μ : Law I) (x : _root_.Alias29.S0 X → I → ℚ)
    (hw : w ∈ tightTable) (marg : g.Marginal w ν m μ x) {w0 : ℚ} (hw0 : 0 < w0) (hle : w0 ≤ width)
    (quoteDiag : Fin 3 → Fin 28 → ℚ)
    (cellDiag : ∀ k i, (g.dist k i).ev (fun b => ordDiag (g.cell k i b)) ≤ quoteDiag k i) :
    μ.ev (Moment.bill w0 x) ≤
      r * (g.sumFee trueDirectFee + (width/w0 - 1) * Reentry.tableCost quoteDiag) := by
  have hκ : 0 ≤ width/w0 - 1 := sub_nonneg.mpr ((one_le_div hw0).mpr hle)
  have hr := zero_le_one.trans (windowRows w r h).1
  have s3 := g.rescale w r h (ordFeeT (width/w0 - 1)) (fun p => ordFeeT_nn hκ p)
  have e : g.sumFee (ordFeeT (width/w0 - 1)) ≤
      g.sumFee trueDirectFee + (width/w0 - 1) * Reentry.tableCost quoteDiag := by
    rw [sumFee_ordFeeT]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ordTable g quoteDiag cellDiag) hκ)
  exact ((billOrdinaryT (g.mixture w ν m μ x hw marg) hw0 hle).trans s3).trans
    (mul_le_mul_of_nonneg_left e hr)




variable {B I K : Type} [Fintype B] [Fintype I] [Fintype K]

/-- Fix (A): `fromDrawsOffsetA` with `regular` on `trueDirectFee`, on the actual grid. -/
theorem fromDrawsOffsetAT (P : _root_.Alias29.U2754.DigestP.Point) (cap heavy lin dOff F L : ℚ)
    {q : ℕ} (t : Trial I q) {w : Row} {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG)
    (x : Place → I → ℚ) {a d : ℚ} (total : a+d ≤ cap) (hd : d ≤ heavy)
    (hdPos : 0 < dOff) (hdb : dOff ≤ cutoff P)
    (nn : ∀ j i, 0 ≤ x j i) (ν : Law K) (m : K → Mask (Fin 512))
    (g : Load.Grid B) (localLaw : Load.TableLaw g)
    (carry : K → _root_.Alias29.U2754.DigestP.Carry P)
    (ordinary : replay P localLaw w ν m t.tape.toLaw x carry)
    (quoteDiag : Fin 3 → Fin 28 → ℚ)
    (cellDiag : ∀ k i, (g.dist k i).ev (fun b => ordDiag (g.cell k i b)) ≤ quoteDiag k i)
    (diagL : ratio P * Reentry.tableCost quoteDiag ≤ (F*L)/10^6)
    (mean : ratio P*g.sumFee Load.linearFee ≤ lin/10^6)
    (other : I → ℚ) (z reserve : ℚ) (hz : z ≤ r*reserve)
    (point : ∀ i, t.tape.mx i ≤ max Alt131.c ((∑ j, liftScore x P j i)/2^127) + z/2^127 + other i)
    (regular : ratio P*g.sumFee trueDirectFee + reserve ≤ a/10^6)
    (c : Load.Charges) (high : ratio P*(c.pooledCost + 2/10^16) ≤ d/10^6)
    (big : Load.HighLaw c) (y : Place → I → ℚ)
    (large : ∀ j, t.tape.toLaw.ev (y j) ≤ ν.ev fun k =>
      batch (conditionalDraw P (m k) (carry k)) (big.readAt m k j)
        (2^40+w.cap) (fun _ => 0) default)
    (excess : t.tape.ev other ≤ t.tape.ev (sumAt (liftScore y P))/2^127 + Cap.F w)
    (he : t.tape.ev (terminalCost t.count.n w t.earlyScore) ≤ q*PrefixMean.fee w)
    (p : ℚ) (pay : p ≤ t.tape.cost q + t.tape.ev (terminalCost t.count.n w t.earlyScore)) :
    t.tape.ev t.tape.mx ≤ Alt131.c + availableOff P dOff F L cap heavy lin w r/2^127 := by
  have hrp : ratio P ≠ 0 := (ratio_pos P).ne'
  obtain ⟨w0, hw0, rfl⟩ : ∃ w0 : ℚ, 0 < w0 ∧ ratio P * w0 = dOff :=
    ⟨dOff / ratio P, div_pos hdPos (ratio_pos P), by field_simp⟩
  let old : K → _root_.Alias29.Digest.Carry := fun _ _ _ _ _ _ => 0
  have hw : w ∈ tightTable := by
    change w ∈ AllRows.rows.map Prod.fst
    exact List.mem_map.mpr ⟨(w,r), h, rfl⟩
  have h1 := (windowRows w r h).1
  have hr := zero_le_one.trans h1
  have hdb' : ratio P * w0 ≤ ratio P * width := hdb
  have hle : w0 ≤ width := le_of_mul_le_mul_left hdb' (ratio_pos P)
  have hk : cutoff P / (ratio P * w0) = width / w0 := by
    unfold cutoff
    exact mul_div_mul_left _ _ hrp
  have hκ : 0 ≤ width/w0 - 1 := sub_nonneg.mpr ((one_le_div hw0).mpr hle)
  have l := (replay_iff P localLaw w ν m _ _ carry old).mp ordinary
  have u : big.Replay w ν m old t.tape.toLaw y := by
    have e : ∀ k, conditionalDraw P (m k) (carry k) = Load.conditionalDraw (m k) (old k) :=
      fun k => same_draw P (m k) (carry k) (old k)
    intro j
    have hj := large j
    simp only [e] at hj
    exact hj
  have marg := localLaw.marginal w ν m t.tape.toLaw x l
  let mix := g.mixture w ν m t.tape.toLaw x hw marg
  have first : t.tape.ev (sumAt (liftScore x P)) ≤ r*lin/10^6 := by
    rw [sum_scale,mul_div_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (mix.ordinaryMean.trans
      (g.rescale w r h Load.linearFee Load.linearNN)) (ratio_pos P).le) ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left mean hr
  have heavyB : t.tape.ev other ≤ r*r*d/10^6/2^127 + Cap.F w := by
    refine excess.trans (add_le_add_left (div_le_div_of_nonneg_right ?_ (by positivity)) _)
    rw [sum_scale,mul_div_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ((big.aggregate w ν m old _ _ u).trans
      (c.total w r h hw ν m)) (ratio_pos P).le) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left high (mul_nonneg hr hr))
    rw [mul_left_comm (r*r),mul_add (r*r)]
    exact mul_le_mul_of_nonneg_left (add_le_add_right
      (le_mul_of_one_le_left (by norm_num) (by nlinarith)) _) (ratio_pos P).le
  have sB := billGridT g w r h ν m t.tape.toLaw x hw marg hw0 hle quoteDiag cellDiag
  have reg : t.tape.ev (bill (ratio P * w0) (liftScore x P)) + z ≤
      r*a/10^6 + (width/w0 - 1)*(r*(F*L))/10^6 := by
    rw [billAt_scale t.tape.toLaw x P hw0]
    exact reg_arith (ratio_pos P).le hr hκ sB diagL regular hz
  have joint := Reweighted.tape t.tape.toLaw ν (Moment.lit w0 x) w hw Census.tier
    (fun k => (m k).allowed) (fun k => (m k).weight) (g.test (Load.clipperAt w0)) (fun k => (m k).limits)
    (fun k u => census u _ _ _ _ (m k).hx (m k).ha (m k).hb (m k).hc (m k).hd)
    (g.good _ (Load.clipperAt_pos hw0)) (fun k => (m k).law) (fun k => (m k).exactRate)
    (marg _ (Load.clipperAt_zero hw0) (Load.clipperAt_pos hw0))
    (fun j l' ne => (localLaw.binaryAt w0 hw0 _ _ _ _ _ l j l' ne).le)
  have bound : t.tape.ev (sumAt (liftScore x P)) ≤ meanCap P lin r := first.trans (le_max_right _ _)
  have est := _root_.Short2755.Primary.RootGame.Alias29.measured t.tape.toLaw (ratio P * w0)
    (liftScore x P) hdPos (fun j i => mul_nonneg (ratio_pos P).le (nn j i)) (meanCap P lin r) bound
    (jointAt_scale t.tape.toLaw x P joint) t.tape.mx other z point
  have limit := poolCost (heavy := heavy) h1 total hd
  unfold availableOff
  rw [hk]
  exact close_arith est reg heavyB limit


#print axioms trueDirectFee_le
#print axioms value_fee_splitT
#print axioms sumFee_ordFeeT
#print axioms billOrdinaryT
#print axioms billGridT
#print axioms fromDrawsOffsetAT
end
end Short2755.Primary.RootGame.Alias29.Draw2754P
