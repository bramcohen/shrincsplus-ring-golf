import Uniform2754ChainRepairGapExactSweep
import Uniform2754ChainRepairGapRouted
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
open Paired.Forest
variable {b : Fin 11} {c : ℕ} {i : Fin 63}
theorem coeffNN (m : ℕ) (f : ℕ → ℚ) (h : ∀ j,0 ≤ f j) (r : ℕ) : 0 ≤ Envelope.coeff m f r := by
  induction m generalizing f r with
  | zero => cases r <;> simp [Envelope.coeff]
  | succ m ih =>
    cases r with
    | zero => simp [Envelope.coeff]
    | succ r =>
      rw [Envelope.coeff]
      exact add_nonneg (ih _ (fun j => h (j+1)) _) (mul_nonneg (mul_nonneg
        (by positivity) (h _)) (ih _ (fun j => h (j+1)) _))

theorem partFeeNN (k : Fin 3) (g : Fin n → Paired.Status) (b c r h : ℕ) :
    0 ≤ partFee k g b c r h := by
  have d : 1 ≤ degreeScale k.val (4*b+c+1) := le_max_left ..
  refine mul_nonneg (mul_nonneg (by norm_num) (coeffNN _ _ ?_ _)) (by positivity)
  intro t
  unfold Envelope.rates
  split_ifs <;> norm_num

theorem lowPaid (hj : 4*b.val+c<26)
    (w : WindowPlan (4*b.val+c) i) (hw : w.depth ≤ 11)
    (hc : c<4) (lo : 29 ≤ n) (hi : n ≤ 73)
    (V : (Fin n → Paired.Status) → ℕ → ℚ)
    (costs : ∀ (z : Core k) (s : Paired.Ranks (Fin n)) (A : Fin n → Finset (Core k)) (M : Fin n → ℚ)
      (g g₀ : Fin n → Paired.Status) (d : Fin n → ℤ) (inner : Fin n) (T : Finset (Fin n))
      (p : Packet k A (routeOf k z) (4*b.val+c) M g d inner),
      Change b.val c g₀ g T →
      ∃ (R : ℕ) (u : ℚ) (J : Finset Layout) (W : Layout → ℚ),
        let F := singleRoster p hj w hw (b.val+1) s
        0 ≤ u ∧ (∀ a,(entry F a).d.residualPrice R ≤
          (entry F a).d.prior * (∏ z,(entry F a).d.uplift z) * u) ∧
        (∀ a,key F a∈J) ∧
        (∀ a∈J,BillAt (geom F a) n (4*b.val+c) (b.val+1) R (partFee k g₀ b.val c T.card) u (W a)) ∧
        (∑ a∈J,W a) ≤ V g₀ T.card) :
    Paid k n b c (lengthEvent (4*b.val+c) i) V := by
  intro z s A S M g g₀ d inner T p change inc
  obtain ⟨R,u,J,W,nu,other,sub,fee,ceiling⟩ := costs z s A M g g₀ d inner T p change
  apply cellPrice _ _ _ _ _ _ A inc
  let F := singleRoster p hj w hw (b.val+1) s
  have nc : 0 ≤ partBase k M (4*b.val+c) (b.val+1) z s :=
    mul_nonneg (volPos ..).le
      (prod_nonneg fun a _ => div_nonneg ((Nat.cast_nonneg _).trans (p.stage a).mass) (by positivity))
  have e := smallSweep F (singleRate p hj w hw (b.val+1) s) nc (partFeeNN k g₀ b.val c T.card)
    (singleRoll p hj w hw (b.val+1) s hc change) R (l:=b.val+1) lo hi
    (fun _ _ h => ⟨targetLoose h s.2,fun a => ownerLoose h (A a) (fun i => s.1 i a)⟩)
    nu other J sub W fee
  rw [←one_mul (avg _),←one_pow (need n (4*b.val+c+12) F.w.depth F.w.width)]
  exact (regional F _ (fun _ _ t => t.2.2) (le_refl (1:ℚ))
    (fun _ _ t => ⟨(),mem_univ _,t.1,t.2.1⟩)).trans (e.trans (mul_le_mul_of_nonneg_left ceiling nc))
#print axioms lowPaid
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

