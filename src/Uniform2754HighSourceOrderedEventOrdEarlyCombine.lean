import Uniform2754HighSourceOrderedEventOrdEarlyInject
import Uniform2754HighSourceOrderedEventOrdEarlyBlocks
import Uniform2754HighSourceOrderedEventOrdEarlyScale

/-! Each nonzero witness consists of a flag set, a forest route and
the states at the retained daily boundaries. It suffices for the
encoding to expose these three kinds of coordinates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
open Finset RunChain ForestMass ForestJoint
open _root_.Uniform2754.EarlyReplay
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

namespace Blocks
variable {R : ℕ → Slice} (B : Blocks R) (l : List Arm) (W : Finset Pin)
  (F : Field) (d : ℕ → ℚ) (s : Pin → ℝ)

abbrev Witness := Finset Pin × List Shape × B.States

def domain : Finset B.Witness := W.powerset ×ˢ (Arm.routes l ×ˢ univ)

def weight (w : B.Witness) :=
  Choice.score w.1 (Arm.outcome R F w.1 l w.2.1) * B.cost d s w.1 w.2.2

def valid (w : B.Witness) := w ∈ B.domain l W ∧ B.weight l F d s w ≠ 0

theorem expose (code : B.Witness → Env)
    (he : ∀ u v, B.valid l W F d s u → B.valid l W F d s v → code u = code v →
      (∀ p ∈ W, p ∈ u.1 ↔ p ∈ v.1) ∧ u.2.2 = v.2.2 ∧
      (∀ i p, Arm.kept R W l i p → Arm.readBit u.2.1 i p = Arm.readBit v.2.1 i p)) :
    Set.InjOn code (↑((B.domain l W).filter (fun i => B.weight l F d s i ≠ 0)) : Set B.Witness) := by
  have h (w : B.Witness) (hw : B.valid l W F d s w) :
      w.1 ⊆ W ∧ w.2.1 ∈ Arm.routes l ∧ (Arm.outcome R F w.1 l w.2.1).cost ≠ 0 := by
    have hm := mem_product.mp hw.1
    refine ⟨mem_powerset.mp hm.1, (mem_product.mp hm.2).1, ?_⟩
    intro hz
    exact hw.2 (by simp [weight, Choice.score, hz])
  intro u hu v hv hc
  obtain ⟨ha,hs,hr⟩ := he u v (mem_filter.mp hu) (mem_filter.mp hv) hc
  obtain ⟨su,ru,cu⟩ := h u (mem_filter.mp hu)
  obtain ⟨sv,rv,cv⟩ := h v (mem_filter.mp hv)
  have e : u.1 = v.1 := Subset.antisymm
    (fun p hp => (ha p (su hp)).mp hp) (fun p hp => (ha p (sv hp)).mpr hp)
  rw [← e] at cv
  exact Prod.ext e (Prod.ext (Arm.recover su ru rv cu cv hr) hs)

end Blocks

theorem Arm.permuted_score {R : ℕ → Slice} {S : Slice} (E : Field) (A : Finset Pin)
    {l : List Arm} (hl : l.Perm (Arm.arms R S)) :
    ((shortChoices R E A S).map (Choice.score A)).sum =
      ∑ zs ∈ Arm.routes l, Choice.score A (Arm.outcome R E A l zs) := by
  have he (x : Choice) : x.atom.coeff A = Choice.score A x := by
    simp [Choice.atom,C_mul_coeff,Choice.monomial,Choice.score]
  rw [Arm.arms_score]
  simp_rw [← he]
  rw [← sum_coeff,← sum_coeff,Arm.routes_sum,Arm.routes_sum,(hl.map _).prod_eq]

variable {path : ℕ → Site} {bit : ℕ → Bool}
  (hp : ∀ t, path (t+1) = step (path t) (bit t)) (h0 : path 0 = 0)
  {E F : Field} {b d : ℕ → ℚ} {r s : Pin → ℝ} {W : Finset Pin}
local notation "Q" => fullRoots path bit
variable {L : List Arm} (hl : L.Perm (Arm.arms (fullRoots path bit) (starts8 path bit)))

include hp h0 hl in
theorem witness_mass (B : Blocks Q) (hf : ∀ t x, 0 ≤ F t x) (hup : ∀ t x, F t x ≤ 1)
    (hd : ∀ t, 0 ≤ d t) (hs : ∀ i, 0 ≤ s i) (hw : InDays W) :
    (∑ A ∈ W.powerset, shortMass path bit F d s A) ≤
      ∑ w ∈ B.domain L W, B.weight L F d s w := by
  rw [Blocks.domain, sum_product]
  refine sum_le_sum fun A ha => ?_
  have hm : InDays A := fun p h => hw p (mem_powerset.mp ha h)
  have hn : 0 ≤ ((shortChoices Q F A (starts8 path bit)).map (Choice.score A)).sum :=
    le_trans (le_trans (coeff_nonneg (zeroBundles_nonneg hf) A)
      (shared_le hf (fun _ _ => le_rfl) A))
      (short_score hp h0 hf hup (fun p h => lt_of_lt_of_le (by decide) (hm p h).1)
        (fun p h => (hm p h).2))
  refine le_trans (mul_le_mul_of_nonneg_left (B.bound hd hs A) hn) ?_
  rw [Arm.permuted_score _ _ hl, sum_mul, sum_product]
  exact le_of_eq (sum_congr rfl fun zs _ => mul_sum _ _ _)

include hp h0 hl in
theorem replay_window {I : Finset (Family 46)} (B : Blocks Q)
    (he : ∀ t x, 0 ≤ E t x) (hef : ∀ t x, E t x ≤ F t x) (hup : ∀ t x, F t x ≤ 1)
    (hb : ∀ t, 0 ≤ b t) (hbd : ∀ t, b t ≤ d t)
    (hr : ∀ i, 0 ≤ r i) (hrs : ∀ i, r i ≤ s i)
    (hw : InDays W) (hz : forced Q d s 46 36 ∅ ≤ 1002 / 1000)
    (code : B.Witness → Env) (a : Expr) (scale : ℕ) (hpScale : 0 < scale)
    (hex : ∀ u v, B.valid L W F d s u → B.valid L W F d s v → code u = code v →
      (∀ p ∈ W, p ∈ u.1 ↔ p ∈ v.1) ∧ u.2.2 = v.2.2 ∧
      (∀ i p, Arm.kept Q W L i p → Arm.readBit u.2.1 i p = Arm.readBit v.2.1 i p))
    (hfit : ∀ u, B.valid L W F d s u → Expr.Fits a.post (code u))
    (hprice : ∀ u, B.valid L W F d s u →
      B.weight L F d s u * (scale : ℝ) ^ (a.degree + 1) ≤ a.flat (code u))
    (hcert : ∀ u, 1002 * Expr.integrate a.post a.flat u ≤ 1004 * scale ^ (a.degree + 1)) :
    (∑ A ∈ (clusters I).filter (· ⊆ W), shared Q E 46 A * forced Q b r 46 36 A) ≤
      2 / 1000 := by
  have hm := witness_mass hp h0 hl B (fun t x => (he t x).trans (hef t x)) hup
    (fun t => (hb t).trans (hbd t)) (fun i => (hr i).trans (hrs i)) hw
  refine le_trans (short_window hp h0 he hef hup hb hbd hr hrs hw (by norm_num) hz)
    (le_trans (mul_le_mul_of_nonneg_left (sub_le_sub hm (le_refl (1 : ℝ))) (by norm_num)) ?_)
  exact Expr.scaled_budget _ _ code a scale hpScale (B.expose L W F d s code hex)
    (fun i hi hn => hfit i ⟨hi,hn⟩) (fun i hi hn => hprice i ⟨hi,hn⟩) hcert

#print axioms replay_window
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
