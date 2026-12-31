import Alias29ExternalWideRepeat
import Alias29ExternalRefined
namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census _root_.Alias29.Digest Batch
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open CellChoice.Build CellChoice.Build.KeyTail
structure Ledger {B : Type} [Fintype B] {g : Load.Grid B} {c : Load.Charges}
    (x : Load.TableLaw g) (y : Load.HighLaw c) (a d : ℚ) : Prop where
  pool : a+d ≤ 22400
  hd : d ≤ 3200
  mean : g.sumFee Load.linearFee ≤ 40000/10^6
  reg : g.sumFee Load.directFee + reserve ≤ a/10^6
  hc : c.pooledCost + 2/10^16 ≤ d/10^6
  nx : ∀ k n b, 0 ≤ x.score k n b
  ny : ∀ k n b, 0 ≤ y.score k n b
  localPrice : ∀ k n b, regular k n b ≤ x.score k n b + y.score k n b

variable {B : Type} [Fintype B] {g : Load.Grid B} {c : Load.Charges}
    {x : Load.TableLaw g} {y : Load.HighLaw c} {a d : ℚ} (L : Ledger x y a d)
variable {Msg : Type} [Fintype Msg] [DecidableEq Msg]
    (u : Key) (adv : Adv Salt Msg Answer) (q n : ℕ)
include L in
theorem Ledger.base (v : Key) (policy : Adv Salt Msg Answer) : Wide.Base := by
  let z := { v with m := Search.bare }
  have hw : tightO ∈ tightTable := by simp [tightTable]
  obtain ⟨r,hr⟩ := AllRows.coverage tightO hw
  have t := (withMean oneKey (fun _ => z) (fun _ => policy) tightO.lo tightO x y hr
    (by decide +kernel) (.inl le_rfl) hw (by decide +kernel)
    L.pool L.hd L.mean L.reg L.hc L.nx L.ny L.localPrice headerOK).1
  rw [RootGame.const] at t
  exact ⟨z,rfl,t⟩
include L in
theorem Ledger.fixed (hi : q ≤ 2^127) :
    Pr[detBad event | detGame (config u.model.game) adv q (2^40)] ≤
      ENNReal.ofReal (allowanceAt q:ℝ) := by
  have t := allQueries oneKey (fun _ => u) (fun _ => adv) q x y hi
    L.pool L.hd L.mean L.reg L.hc L.nx L.ny L.localPrice
  unfold risk at t
  rw [Fintype.sum_unique,show oneKey.wt default = 1 from rfl,Rat.cast_one,ENNReal.ofReal_one,one_mul] at t
  exact t

def strongKey (f : Failures) (h : strong f) : Key :=
  {u with m := ⟨f.leaf,f.branch,f.suffix,f.top,h.1,h.2.1,h.2.2.1,Nat.eq_zero_of_le_zero h.2.2.2,
    Fintype.card_fin _⟩}
def conditionalPay (f : Failures) :=
  if h : strong f then
    Pr[detBad event | detGame (config (strongKey u f h).model.game) adv q (2^40)]
  else if w : usable f then
    Pr[detBad event | detGame (config (Wide.game (Wide.data w) u)) adv q (2^40)] +
      ENNReal.ofReal ((1-(Wide.tries w u.t)^n : ℚ):ℝ)
  else 1
def extraRetry (f : Failures) :=
  if h : strong f then ENNReal.ofReal ((1-(Search.tries (strongKey u f h))^n : ℚ):ℝ) else 0
include L in
theorem Ledger.weak (f : Failures) (nw : ¬strong f) (w : usable f)
    (lo : 1 ≤ q) (hi : q ≤ 2^127) (hn : n ≤ 2^41) :
    conditionalPay u adv q n f ≤ ENNReal.ofReal ((3*allowanceAt q:ℚ):ℝ) := by
  rw [conditionalPay,dif_neg nw,dif_pos w]
  have t := Wide.uniformBound (Wide.data w) u adv q (L.base u adv) lo hi
  have p := ENNReal.ofReal_le_ofReal ((Rat.cast_le (K:=ℝ)).mpr (Wide.repeated w u.t n hn))
  refine (add_le_add t p).trans ?_
  have h := allowancePos q
  rw [←ENNReal.ofReal_add (Rat.cast_nonneg.mpr (by positivity)) (Rat.cast_nonneg.mpr (by positivity)),
    ←Rat.cast_add]
  apply ENNReal.ofReal_le_ofReal
  apply (Rat.cast_le (K:=ℝ)).mpr
  have z : (1:ℚ) ≤ q := by exact_mod_cast lo
  linarith only [Weak.room q,z]
#print axioms Ledger.weak
#print axioms Ledger.fixed
end
end Short2755.Primary.RootGame.Alias29.External

-- rss41004
