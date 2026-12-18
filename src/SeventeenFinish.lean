import ExtendedFinish
import SeventeenFirst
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

theorem higherAt (z : Row → ℚ) (hz : compatible z)
    (hp : both tightG price + z tightG ≤ Seventeen.pool)
    (out : outside range13 z ≤ Seventeen.rest) (later : outside nine z ≤ Seventeen.late)
    (w : Row) (hw : w ∈ tightTable) : both w price + z w ≤ Seventeen.cap w := by
  obtain ⟨r,h⟩ := coverage w hw
  obtain ⟨a,b,d,_⟩ := spread w r h
  have main := mul_le_mul_of_nonneg_left hp a
  have side := mul_le_mul_of_nonneg_left out (sub_nonneg.mpr d)
  have upper := mul_le_mul_of_nonneg_left later (sub_nonneg.mpr b)
  have disc := discountFor (fun i => i.val ≤ 8) (by intros; omega) w r h (nineBound w r h)
  unfold AllRows.outside at side upper
  unfold nine at upper
  linarith only [disc,hz w r h,main,side,upper,Seventeen.capacity w r h]

def tested (q : ℕ) (p : ℚ) (z : Row → ℚ) (w : Row) :=
  ∃ (K I : Type) (_fk : Fintype K) (_fi : Fintype I)
    (ν : Law K) (bad : K → Bad) (F : K → Frozen) (o : ∀ k, Ordinary (F k) (bad k))
    (a : Trial I q) (π : I → K × Sample P) (other b : I → ℚ),
    Assemble.scanMarginal (CountCert.scans ν bad F o) w a.tape.toLaw π ∧
    Assemble.Remaining a p w (z w) (Assemble.pull (score (layout ν bad)) π) other b ∧
    (w = tightG → both w spill + 251/1000 + a.tape.ev b ≤ 335/1000*(w.second*scale^2)) ∧
    ∃ c : FactorialCount a.tape.toLaw q, a.count.n = c.n

theorem seventeenBudgets (q : ℕ) (p : ℚ)
    (z : Row → ℚ) (pos : ∀ w ∈ tightTable, 0 ≤ z w)
    (hz : compatible z) (hm : envelope z ≤ 1)
    (out : outside range13 z ≤ Seventeen.rest)
    (hp : extendedBill range13 z ≤ Seventeen.pool)
    (later : extendedBill four z ≤ Seventeen.late)
    (game : ∀ w ∈ tightTable, (w.lo ≤ q ∨ (w = tightG ∧ 380688 ≤ q)) →
      q ≤ w.hi → tested q p z w)
    (zero : q < 380688 → p = 0) (one : p ≤ 1) :
    p ≤ q * (1/2^127) := by
  by_cases lo : q < 380688
  · rw [zero lo]
    positivity
  by_cases hi : 2^127 ≤ q
  · apply one.trans
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast hi
  have total := (extendedFirst z).trans hp
  by_cases early : q ≤ tightG.hi
  · have hw : tightG ∈ tightTable := by simp [tightTable]
    have low := Nat.le_of_not_lt lo
    obtain ⟨K,I,fk,fi,ν,bad,F,o,a,π,other,b,m,r,test,c,same⟩ :=
      game _ hw (.inr ⟨rfl,low⟩) early
    obtain ⟨L,i⟩ := Assemble.fromBatch (CountCert.scans ν bad F o) hw a π m other b r
    have n := means z hm tightG hw
    have old := total.trans Seventeen.firstNumbers.2.2.1
    have link' := link (pos _ hw) (Assemble.exactWitness hw (pos _ hw) ⟨n,old⟩ i)
    have sq := Seventeen.improve hw (pos _ hw) n _ _ _ total Seventeen.earlyRoom i (test rfl)
    refine Seventeen.step low early c same link' (RootInactive.within tightG hw _ (pos _ hw) n old) sq ?_
    · simp only [Flex.payAll,Shared.payAll,RootInactive.pooled,Raw.norm,normScalar,normSquare]
      rw [RootInactive.eqCost] at total
      exact (add_right_comm _ _ _).le.trans total
  have enough : 761376 ≤ q := le_trans (show 761376 ≤ tightG.hi by decide +kernel)
    (Nat.lt_of_not_ge early).le
  obtain ⟨w,hw,l,h⟩ := tightCovered q enough (Nat.lt_of_not_ge hi).le
  have ne : w ≠ tightG := fun e => early (e ▸ h)
  obtain ⟨K,I,fk,fi,ν,bad,F,o,a,π,other,b,m,r,_⟩ := game w hw (.inl l) h
  obtain ⟨L,i⟩ := Assemble.fromBatch (CountCert.scans ν bad F o) hw a π m other b r
  have n := means z hm w hw
  have pay := higherAt z hz total out ((extendedLast z).trans later) w hw
  have numbers := Seventeen.valid w hw ne
  have old := pay.trans numbers.1
  have link' := link (pos w hw) (Assemble.exactWitness hw (pos w hw) ⟨n,old⟩ i)
  have rate : targetRate/2^127 ≤ (1:ℚ)/2^127 := by decide +kernel
  refine le_trans (Reserve.stepAt hw l h link' (RootInactive.within w hw _ (pos w hw) n old)
    _ numbers.2 ?_) (mul_le_mul_of_nonneg_left rate (by positivity))
  simp only [Flex.payAll,Shared.payAll,RootInactive.pooled,Raw.norm,normScalar,normSquare]
  rw [RootInactive.eqCost] at pay
  exact (add_right_comm _ _ _).le.trans pay

#print axioms seventeenBudgets
end
end Short2755.Primary.RootGame.CellChoice
