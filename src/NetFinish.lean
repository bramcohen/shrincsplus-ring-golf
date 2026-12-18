import NetMean
import NetCap
import SeventeenFinish
namespace Short2755.Primary.RootGame.CellChoice
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInactive (both pooled)
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
open _root_.Short2755.Primary.Grid.Join.Measure
open AllRows Trio.Track.Both Trio.Track Reserve
open Grid.Join.CoverageSplit.Ledger.Terminal.ActiveCert (cell)
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000
open Wide Seventeen

theorem netAt (u : ℚ) (hu : 0 ≤ u) (z : Row → ℚ) (hz : compatible z)
    (hp : both tightG price + z tightG ≤ Seventeen.pool + Net.reclaim u)
    (out : outside range13 z ≤ Seventeen.rest + Net.reclaim u) (later : outside nine z ≤ Seventeen.late + Net.reclaim u)
    (w : Row) (hw : w ∈ tightTable) : both w price + z w ≤ Seventeen.cap w + u*Net.high w := by
  obtain ⟨r,h⟩ := coverage w hw
  obtain ⟨a,b,d,_⟩ := spread w r h
  have main := mul_le_mul_of_nonneg_left hp a
  have side := mul_le_mul_of_nonneg_left out (sub_nonneg.mpr d)
  have upper := mul_le_mul_of_nonneg_left later (sub_nonneg.mpr b)
  have disc := discountFor (fun i => i.val ≤ 8) (by intros; omega) w r h (nineBound w r h)
  unfold AllRows.outside at side upper
  unfold nine at upper
  have credit := mul_le_mul_of_nonneg_left (Net.ratio w r h) hu
  unfold Net.reclaim at main upper side
  linarith only [credit,disc,hz w r h,main,side,upper,Seventeen.capacity w r h]

def pricedGame (u : ℚ) (q : ℕ) (p : ℚ) (z : Row → ℚ) (w : Row) :=
  ∃ (K I : Type) (_fk : Fintype K) (_fi : Fintype I)
    (ν : Law K) (bad : K → Bad) (F : K → Frozen) (o : ∀ k, Ordinary (F k) (bad k))
    (a : Trial I q) (π : I → K × Sample P) (other b : I → ℚ),
    Assemble.scanMarginal (CountCert.scans ν bad F o) w a.tape.toLaw π ∧
    Assemble.Remaining a p w (z w) (Assemble.pull (score (layout ν bad)) π) other b ∧
    a.tape.ev other + u*Net.high w/2^127 ≤ acc*Cap.U w + Cap.F w ∧
    both w spill + 251/1000 + a.tape.ev b ≤ Net.fraction w*(w.second*scale^2) ∧
    ∃ c : FactorialCount a.tape.toLaw q, a.count.n = c.n

theorem netWindow (u : ℚ) (hu : 0 ≤ u) (su : u ≤ 2/3) (q : ℕ) (p : ℚ)
    (z : Row → ℚ) (w : Row) (hw : w ∈ tightTable) (pos : 0 ≤ z w)
    (hm : envelope z ≤ 1)
    (pay : both w price + z w ≤ Seventeen.cap w + u*Net.high w)
    (low : 380688 ≤ q) (l : w.lo ≤ q ∨ w = tightG) (h : q ≤ w.hi)
    (game : pricedGame u q p z w) : p ≤ q*(1/2^127) := by
  obtain ⟨K,I,fk,fi,ν,bad,F,o,a,π,other,b,m,r,high,test,c,same⟩ := game
  obtain ⟨L,i⟩ := Assemble.fromBatch (CountCert.scans ν bad F o) hw a π m other b r
  have n := means z hm w hw
  have bounds := Net.room w hw
  have sq := Seventeen.improve hw pos n _ _ _ pay (Net.shift w hw su) i test
  have le : Net.squareLimit w ≤ w.second := by
    by_cases e : w = tightG
    · rw [e]; decide +kernel
    exact (bounds.2.2 e).le
  have witness : Witness a p w (z w) (Assemble.pull (score (layout ν bad)) π) other := by
    refine ⟨i.light,i.extra,i.nn,i.law,i.cover,?_,i.high,sq.trans le,i.reduction⟩
    rw [i.light]
    exact i.clipped.bound hw
  have link' := link pos witness
  have mean := Net.direct hw pos n i _ _ (mul_nonneg hu bounds.1) pay high
  by_cases ne : w = tightG
  · subst w
    exact Seventeen.stepDirect low h c same link' sq mean
  have rate : targetRate/2^127 ≤ (1:ℚ)/2^127 := by decide +kernel
  exact (Reserve.stepDirect hw (l.resolve_right ne) h link' _ (Seventeen.valid w hw ne).2 mean).trans
    (mul_le_mul_of_nonneg_left rate (by positivity))

theorem netBudgets (u : ℚ) (hu : 0 ≤ u) (su : u ≤ 2/3) (q : ℕ) (p : ℚ)
    (z : Row → ℚ) (pos : ∀ w ∈ tightTable, 0 ≤ z w)
    (hz : compatible z) (hm : envelope z ≤ 1)
    (out : outside range13 z ≤ Seventeen.rest + Net.reclaim u)
    (hp : extendedBill range13 z ≤ Seventeen.pool + Net.reclaim u)
    (later : extendedBill four z ≤ Seventeen.late + Net.reclaim u)
    (game : ∀ w ∈ tightTable, 380688 ≤ q → (w.lo ≤ q ∨ w = tightG) →
      q ≤ w.hi → pricedGame u q p z w)
    (zero : q < 380688 → p = 0) (one : p ≤ 1) :
    p ≤ q * (1/2^127) := by
  by_cases lo : q < 380688
  · rw [zero lo]; positivity
  by_cases hi : 2^127 ≤ q
  · apply one.trans
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast hi
  have prices := netAt u hu z hz ((extendedFirst z).trans hp) out ((extendedLast z).trans later)
  have low := Nat.le_of_not_lt lo
  obtain ⟨w,hw,l,h⟩ : ∃ w ∈ tightTable, (w.lo ≤ q ∨ w = tightG) ∧ q ≤ w.hi := by
    by_cases early : q ≤ tightG.hi
    · exact ⟨tightG,by simp [tightTable],.inr rfl,early⟩
    obtain ⟨w,hw,l,h⟩ := tightCovered q
      ((show 761376 ≤ tightG.hi by decide +kernel).trans (Nat.lt_of_not_ge early).le)
      (Nat.lt_of_not_ge hi).le
    exact ⟨w,hw,.inl l,h⟩
  exact netWindow u hu su q p z w hw (pos _ hw) hm (prices _ hw) low l h (game w hw low l h)
#print axioms netBudgets
end
end Short2755.Primary.RootGame.CellChoice
