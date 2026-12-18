import Uniform2754HeaderAllowance
import Uniform2754HeaderReplay
import Alias29ExternalTicket
namespace Short2755.Primary.RootGame.Alias29.Draw2754
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix Distinct Census Batch
open _root_.Alias29.U2754.Digest ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000

def header (k : Fin 3) (n : ℕ) (H : Bucket n) := ratio * External.header k n H

theorem headerOK (k : Fin 3) (n : ℕ) : umean (Bucket n) (header k n) ≤ extra k n := by
  unfold header External.header External.amount extra
  rw [umean_mul_left,umean_mul_left,cap_scale,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Event.detached k n) (Load.capPos k)) ratio_pos.le

def readHeader (m : Mask (Fin 512)) (j : Place) (c : Place → ℕ) (H : Body c) :=
  if j ∈ m.allowed then header (Census.tier j) (c j) (H j) else 0

theorem header_at (m : Mask (Fin 512)) (t : Carry) (j : Place) (n : ℕ) :
    batch (Draw2754.conditionalDraw m t) (readHeader m j) n (fun _ => 0) default ≤
      Distinct.single (Reweighted.rate m.weight (Census.tier j))
        (if j ∈ m.allowed then extra (Census.tier j) else fun _ => 0) n 0 := by
  let g := if j ∈ m.allowed then extra (Census.tier j) else fun _ => 0
  rw [same_draw m t (fun _ _ _ _ _ => 0),Load.conditioned]
  have bound (c : Place → ℕ) : umean (Body c) (readHeader m j c) ≤ g (c j) := by
    by_cases e : j ∈ m.allowed
    · unfold readHeader g; simp only [if_pos e]
      exact (FitsCert.one (fun i => Bucket (c i)) j (header (Census.tier j) (c j))).le.trans (headerOK _ _)
    · unfold readHeader g; simp only [if_neg e]
      exact (umean_const _ _).le
  refine (Load.rollMono m.law bound _ _).trans_eq ?_
  refine (Distinct.first m.law j g n (fun _ => 0)).trans ?_
  refine Load.replaceRate _ _ _ _ ?_
  by_cases e : j ∈ m.allowed
  · exact Or.inl (m.exactRate j e)
  · exact Or.inr (if_neg e)

theorem header_forecast {I K : Type} [Fintype I] [Fintype K]
    (w : Row) (hw : w ∈ tightTable) (ν : Law K) (m : K → Mask (Fin 512)) (t : K → Carry)
    (μ : Law I) (y : Place → I → ℚ)
    (h : ∀ j, μ.ev (y j) ≤ ν.ev fun k =>
      batch (Draw2754.conditionalDraw (m k) (t k)) (readHeader (m k) j)
        (2^40+w.cap) (fun _ => 0) default) :
    μ.ev (sumAt y) ≤ 157263/10^12 := by
  refine (Load.HighLaw.collectTotal ν μ y _ h).trans ?_
  refine le_trans (RootGame.mono ν ?_) (RootGame.const ν _).le
  intro k
  refine le_trans (b:=Distinct.total (2^40+w.cap)
    (fun l j => Reweighted.rate (m l).weight (Census.tier j))
    (masked Census.tier (fun l => (m l).allowed) extra) k) ?_ ?_
  · exact sum_le_sum fun j _ => header_at (m k) (t k) j _
  rw [Reweighted.group]
  exact extra_total w hw (m k)
#print axioms header_forecast
end
end Short2755.Primary.RootGame.Alias29.Draw2754
