import Uniform2754TransportBottomDriverLists
import Uniform2754TransportBottomDriverJoinData
namespace Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Windows RateAudit Counter92 Finset
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open _root_.Alias29.TableRun
open Projection
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

variable {I : Type} [Fintype I] (μ : Law I)
open _root_.Uniform2754.Compiler.Tape (Scenario ExternalData paired paired_ev combined_cost joinData)
theorem avg_nonneg (f : I → ℚ) (nn : ∀ i, 0 ≤ f i) :
    avg μ (fun i => ENNReal.ofReal (f i:ℝ)) = ENNReal.ofReal (μ.ev f:ℝ) := by
  rw [avg,Law.ev,Rat.cast_sum,ENNReal.ofReal_sum_of_nonneg
    (fun i _ => Rat.cast_nonneg.mpr (mul_nonneg (μ.pos i) (nn i)))]
  refine sum_congr rfl ?_
  intro i _
  rw [Rat.cast_mul,ENNReal.ofReal_mul (Rat.cast_nonneg.mpr (μ.pos i)),mul_comm]

variable {V : Type} [Fintype V] (ν : Law V) (z : V → Scenario)
    (x : ℚ) {n : ℕ} (h : ExternalData ν z x n)

def combined (e : ExternalData ν z x n) :=
  ENNReal.ofReal ((paired ν n).ev (fun w =>
    (z w.1).spent w.2 n + e.fee n w +
    (1 - (z w.1).clean w.2 n * e.survive n w)):ℝ)

theorem combined_le (e : ExternalData ν z x n)
    (low : _root_.Uniform2754.Menu.c ≤ x) (lo : floorQ ≤ x) (hi : x ≤ 1) :
    combined ν z x e ≤ ENNReal.ofReal (cost x n:ℝ) := by
  unfold combined
  apply ENNReal.ofReal_le_ofReal
  apply Rat.cast_le.mpr
  rw [paired_ev]
  exact combined_cost ν z x low lo hi (joinData ν z x e)
    (fun w => (z w.1).spent w.2 n + e.fee n w + (1 - (z w.1).clean w.2 n * e.survive n w))
    (fun _ => le_rfl)
variable {Msg D : Type} [DecidableEq Msg] [Fintype Msg] [Inhabited D]
    (g : Game D) (d : ProbComp (Option D)) (A : I → Adv Salt Msg D)
    (q L : Nat) (w : Row) (R : I → Reward Msg D)

structure RowProof (b e : List D) where
  V : Type
  finite : Fintype V
  ν : @Law V finite
  issued : V → Scenario
  process : @ExternalData V finite ν issued (price g (b++e)) q
  finish : avg μ (fun i => expectedValue (current g A q L i b e) (active g (R i) b e)) ≤
    @combined V finite ν issued (price g (b++e)) q process

def Ready : Prop :=
  ∀ b e : List D, b.length = L → e.length = w.cap →
    Nonempty (RowProof μ g A q L R b e)

omit [Fintype Msg] [Inhabited D] in
theorem fixed (p : Ready μ g A q L w R) : FixedLists μ g A q L w R := by
  intro b e hb he
  obtain ⟨r⟩ := p b e hb he
  let := r.finite
  have hx : _root_.Uniform2754.Menu.c ≤ price g (b++e) :=
    le_trans (show _root_.Uniform2754.Menu.c ≤ Alt131.c by decide +kernel) (le_max_left _ _)
  obtain ⟨lo,hi,_⟩ := rates g (b++e)
  exact r.finish.trans (combined_le r.ν r.issued _ r.process hx lo hi)

theorem quote_ev (law : 𝒮[accDist (config g)] = 𝒮[d]) (p : Ready μ g A q L w R) :
    avg μ (fun i => tables g d (A i) q L (R i)) ≤
    ENNReal.ofReal (μ.ev (fun i =>
      (sample g (A i) q L w).law.ev (charge g (A i) q L w)):ℝ) := by
  refine (averaged μ g d A q L w R law (fixed μ g A q L w R p)).trans_eq ?_
  apply avg_nonneg μ
  intro i
  refine sum_nonneg fun j _ => mul_nonneg ((sample g (A i) q L w).law.pos j) ?_
  let t := (sample g (A i) q L w).out j
  have b := rates g (t.1++t.2.1)
  exact add_nonneg (bounds b.1 b.2.1 q).1 (leaveNN _ _ _ _ _ _)

#print axioms quote_ev
end
end Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
