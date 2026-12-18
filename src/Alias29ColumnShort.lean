import Alias29ColumnLong
namespace Short2755.Primary.RootGame.Alias29.External.Stopped.Sm
open _root_.Short2755.Primary.RootGame.Alias29.External.Sm
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census _root_.Alias29.Digest Batch
variable {Msg : Type} [DecidableEq Msg] (u : Key) (adv : Adv Salt Msg Answer) (q L : ℕ)
local notation "U" => sample u.model.game adv q q _root_.Short2755.Primary.RootGame.Alias29.External.Sm.w

theorem shortRaw [Fintype Msg] (h : q ≤ 380688) :
    (U).law.ev (charge u.model.game adv q q _root_.Short2755.Primary.RootGame.Alias29.External.Sm.w) ≤
      q * Alt131.c + 20 * average u (q+8)+1/2^344 := by
  let f := fun (i : (U).I) => density u (tracks u adv q i)
  let g := fun (i : (U).I) => leave event q 8 ((U).out i).1
    ((U).out i).2.1 ((U).out i).2.2.core.early.length
  refine (RootGame.mono _ (g:=fun i => q*Alt131.c + 4*f i + g i) ?_).trans ?_
  · intro i
    let t := tracks u adv q i
    obtain ⟨l,b,_⟩ := rates u.model.game t
    refine add_le_add (show cost (price u.model.game t) q ≤ q*Alt131.c + 4*f i from ?_) (le_refl (g i))
    have z : (q:ℚ)*Alt131.acc ≤ 4 := by
      have h' : (q:ℚ) ≤ 380688 := by exact_mod_cast h
      exact (mul_le_mul_of_nonneg_right h' (by decide +kernel : 0 ≤ Alt131.acc)).trans
        (by decide +kernel)
    have pos := dens_nn u t
    have v : price u.model.game t ≤ Alt131.c + Alt131.acc * density u t := by
      rw [fresh]
      refine max_le (le_add_of_nonneg_right (mul_nonneg (by decide +kernel) pos)) ?_
      refine le_add_of_nonneg_of_le (by decide +kernel) ?_
      have e : ∑ j, score u t j = odds u.m * density u t := by
        unfold score density Law.ev atPlace
        rw [mul_sum]
        simp only [mul_assoc]
      exact e.le.trans (mul_le_mul_of_nonneg_right (odds_hi _) pos)
    apply (bounds l b q).2.trans
    apply (mul_le_mul_of_nonneg_left v (Nat.cast_nonneg q)).trans
    rw [mul_add,←mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right z pos)
  rw [RootGame.add,RootGame.add,RootGame.const,RootGame.mul]
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (dens_mean u adv q).le (by norm_num))) (leavePay u adv q h)).trans_eq ?_
  rw [show _root_.Short2755.Primary.RootGame.Alias29.External.Sm.w.cap = 8 from rfl]
  ring

variable {K : Type} [Fintype K] [Fintype Msg] (ν : Law K) (keys : K → Key) (policy : K → Adv Salt Msg Answer)
local notation "G" => (fun k => Model.game (Key.model (keys k)))
theorem capRisk (h : q ≤ 380688) :
    splitRisk ν G policy q ≤ ENNReal.ofReal ((q * Alt131.c + 20 * avg ν keys (q+8)+1/2^344:ℚ):ℝ) := by
  refine (split_le ν G policy q q _root_.Short2755.Primary.RootGame.Alias29.External.Sm.w (.inr ⟨rfl,by omega⟩)).trans (ENNReal.ofReal_le_ofReal ((Rat.cast_le (K:=ℝ)).mpr ?_))
  rw [splitBill,law,jointLaw.ev]
  refine (RootGame.mono ν (fun k => shortRaw (keys k) (policy k) q h)).trans_eq ?_
  rw [RootGame.add,RootGame.add,RootGame.const,RootGame.mul,RootGame.const]
  rfl
#print axioms capRisk
end
end Short2755.Primary.RootGame.Alias29.External.Stopped.Sm

namespace Short2755.Primary.RootGame.Alias29.External.Stopped
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census _root_.Alias29.Digest Batch
variable {K Msg B : Type} [Fintype K] [Fintype Msg] [DecidableEq Msg] [Fintype B]
    (ν : Law K) (keys : K → Key) (adv : K → Adv Salt Msg Answer) (q : ℕ) (w : Row)
local notation "U" => (fun k => Key.model (keys k))
local notation "G" => (fun k => Model.game (U k))
local notation "M" => (fun k => Model.m (U k))
local notation "T" => (fun k => Model.t (U k))
local notation "I" => Space G adv q (2^40) w
local notation "R" => trial ν G adv q (2^40) w
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
variable {g : Load.Grid B} (x : Load.TableLaw g) {c : Load.Charges} (y : Load.HighLaw c)
open _root_.Short2755.Primary.Grid.Join.Measure
theorem allQueries (positive : 1 ≤ q) (hi : q ≤ 2^127)
    {a d : ℚ} (total : a+d ≤ 22400) (hd : d ≤ 3200)
    (mean : g.sumFee Load.linearFee ≤ 40000/10^6)
    (reg : g.sumFee Load.directFee + reserve ≤ a/10^6)
    (hc : c.pooledCost + 2/10^16 ≤ d/10^6)
    (nx : ∀ k n b, 0 ≤ x.score k n b) (ny : ∀ k n b, 0 ≤ y.score k n b)
    (localPrice : ∀ k n b, regular k n b ≤ x.score k n b + y.score k n b)
     :
    splitRisk ν G adv q ≤ ENNReal.ofReal (ceilingAt q:ℝ) := by
  by_cases large : 380688 ≤ q
  · obtain ⟨z,hz,l,h⟩ : ∃ z ∈ tightTable, (z.lo ≤ q ∨ z = tightG) ∧ q ≤ z.hi := by
      by_cases early : q ≤ tightG.hi
      · exact ⟨tightG,by simp [tightTable],.inr rfl,early⟩
      obtain ⟨z,hz,l,h⟩ := tightCovered q
        ((show 761376 ≤ tightG.hi by decide +kernel).trans (Nat.lt_of_not_ge early).le) hi
      exact ⟨z,hz,.inl l,h⟩
    obtain ⟨r,hr⟩ := AllRows.coverage z hz
    obtain ⟨p,hp,hle⟩ := byTicket ν keys adv q z x y hr large l hz h total hd mean reg hc nx ny localPrice
    rw [ceilingAt,if_pos (show 100 ≤ q by omega)]
    exact hp.trans (ENNReal.ofReal_le_ofReal ((Rat.cast_le (K:=ℝ)).mpr
      ((CellChoice.Prefix.ceilingIff _ _).mpr hle)))
  · by_cases low : 1 ≤ q
    · have hw : tightG ∈ tightTable := by simp [tightTable]
      obtain ⟨r,hr⟩ := AllRows.coverage tightG hw
      have m := (withMean ν keys adv 380688 tightG x y hr le_rfl (.inr rfl) hw (by decide +kernel)
        total hd mean reg hc nx ny localPrice headerOK).1
      exact (Sm.capRisk q ν keys adv (by omega)).trans (ENNReal.ofReal_le_ofReal
        ((Rat.cast_le (K:=ℝ)).mpr (shortPrice ν keys q low (by omega) m)))
    · omega
#print axioms allQueries
end
end Short2755.Primary.RootGame.Alias29.External.Stopped
