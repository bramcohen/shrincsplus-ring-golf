import Uniform2754HeaderScale
import Uniform2754HeaderValid
import Uniform2754DrawReplay
import Alias29Physical
namespace Short2755.Primary.RootGame.Alias29.Draw2754
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix Distinct Census Batch
open _root_.Alias29.U2754.Digest
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000
variable {B I K : Type} [Fintype B] [Fintype I] [Fintype K]

def highReplay {c : Load.Charges} (a : Load.HighLaw c)
    (w : Row) (ν : Law K) (m : K → Mask (Fin 512)) (t : K → Carry)
    (μ : Law I) (y : Place → I → ℚ) := ∀ j, μ.ev (y j) ≤ ν.ev fun k =>
    batch (Draw2754.conditionalDraw (m k) (t k)) (a.readAt m k j)
      (2^40+w.cap) (fun _ => 0) default

theorem highReplay_iff {c : Load.Charges} (a : Load.HighLaw c)
    (w : Row) (ν : Law K) (m : K → Mask (Fin 512)) (t : K → Carry)
    (μ : Law I) (y : Place → I → ℚ) (old : K → _root_.Alias29.Digest.Carry) :
    highReplay a w ν m t μ y ↔ a.Replay w ν m old μ y := by
  have h (k : K) := same_draw (m k) (t k) (old k)
  simp only [highReplay, Load.HighLaw.Replay,h]

theorem fromDraws {q : ℕ} (t : Trial I q) {w : Row} {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG)
    (x : Place → I → ℚ) {a d : ℚ} (total : a+d ≤ cap) (hd : d ≤ 3200)
    (nn : ∀ j i, 0 ≤ x j i) (ν : Law K) (m : K → Mask (Fin 512))
    (g : Load.Grid B) (localLaw : Load.TableLaw g)
    (carry : K → Carry)
    (ordinary : replay localLaw w ν m t.tape.toLaw x carry)
    (mean : ratio*g.sumFee Load.linearFee ≤ 40000/10^6)
    (other : I → ℚ) (z reserve : ℚ) (hz : z ≤ r*reserve)
    (point : ∀ i, t.tape.mx i ≤ max Alt131.c ((∑ j, liftScore x j i)/2^127) + z/2^127 + other i)
    (regular : ratio*g.sumFee Load.directFee + reserve ≤ a/10^6)
    (c : Load.Charges) (high : ratio*(c.pooledCost + 2/10^16) ≤ d/10^6)
    (big : Load.HighLaw c) (y : Place → I → ℚ)
    (large : highReplay big w ν m carry t.tape.toLaw y)
    (excess : t.tape.ev other ≤ t.tape.ev (sumAt (liftScore y))/2^127 + Cap.F w)
    (he : t.tape.ev (terminalCost t.count.n w t.earlyScore) ≤ q*PrefixMean.fee w)
    (p : ℚ) (pay : p ≤ t.tape.cost q + t.tape.ev (terminalCost t.count.n w t.earlyScore)) :
    CellChoice.Prefix.loaded q p ≤ q*(1/2^127) := by
  let old : K → _root_.Alias29.Digest.Carry := fun _ _ _ _ _ _ => 0
  have hw : w ∈ tightTable := by
    change w ∈ AllRows.rows.map Prod.fst
    exact List.mem_map.mpr ⟨(w,r), h, rfl⟩
  have h1 := (windowSchedule w r h).1
  have hr := zero_le_one.trans h1
  have l := (replay_iff localLaw w ν m _ _ carry old).mp ordinary
  have u := (highReplay_iff big w ν m carry _ _ old).mp large
  have marg := localLaw.marginal w ν m t.tape.toLaw x l
  let mix := g.mixture w ν m t.tape.toLaw x hw marg
  have first : t.tape.ev (sumAt (liftScore x)) ≤ r*40000/10^6 := by
    rw [sum_scale,mul_div_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (mix.ordinaryMean.trans
      (g.rescale w r h Load.linearFee Load.linearNN)) ratio_pos.le) ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left mean hr
  have reg : t.tape.ev (bill cutoff (liftScore x)) + z ≤ r*a/10^6 := by
    rw [bill_scale,mul_div_assoc]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (mix.ordinary.trans
      (g.rescale w r h Load.directFee Load.directNN)) ratio_pos.le) hz) ?_
    rw [mul_left_comm ratio,←mul_add]
    exact mul_le_mul_of_nonneg_left regular hr
  have heavy : t.tape.ev other ≤ r*r*d/10^6/2^127 + Cap.F w := by
    refine excess.trans (add_le_add_left (div_le_div_of_nonneg_right ?_ (by positivity)) _)
    rw [sum_scale,mul_div_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ((big.aggregate w ν m old _ _ u).trans
      (c.total w r h hw ν m)) ratio_pos.le) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left high (mul_nonneg hr hr))
    rw [mul_left_comm (r*r),mul_add (r*r)]
    exact mul_le_mul_of_nonneg_left (add_le_add_right
      (le_mul_of_one_le_left (by norm_num) (by nlinarith)) _) ratio_pos.le
  have joint := Reweighted.tape t.tape.toLaw ν (lit width x) w hw Census.tier
    (fun k => (m k).allowed) (fun k => (m k).weight) (g.test Load.LocalLaw.clipper) (fun k => (m k).limits)
    (fun k u => census u _ _ _ _ (m k).hx (m k).ha (m k).hb (m k).hc (m k).hd)
    (g.good _ Load.LocalLaw.pos) (fun k => (m k).law) (fun k => (m k).exactRate)
    (marg _ Load.LocalLaw.zero Load.LocalLaw.pos) (fun j l' ne => (localLaw.binary _ _ _ _ _ l j l' ne).le)
  exact funded2754 t w r h low edge (window t.tape.toLaw (liftScore x) h total hd
    (fun j i => mul_nonneg ratio_pos.le (nn j i)) first (joint_scale _ _ joint) t.tape.mx other z
    point reg heavy) he p pay
#print axioms fromDraws
end
end Short2755.Primary.RootGame.Alias29.Draw2754
