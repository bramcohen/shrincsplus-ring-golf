import Uniform2754ChainRepairGapPairsJoin
import Uniform2754ChainRepairGapFreeChoice
import Uniform2754ChainRepairGapRoster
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
open AnyCut.Grouped
variable {j : ℕ} {i : Fin 63} {J : Type} [DecidableEq J] (F : Roster n k j i J)

def SharpAt (a : Grouped.Shape) (n j l R : ℕ) (M : ℕ → ℚ) (p q : ℚ) :=
  ∃ (B : ℕ → Spot → ℚ) (V : Finset Spot → ℚ),
    (∀ n u,0 ≤ B n u) ∧
    (∀ s∈smallSets a R,∀ u∈a.marks,(∑ z∈s,SheetMass.slotRate a.y u z) ≤ B s.card u) ∧
    (∀ s∈smallSets a R,Plan.localPrice n j l s (V s)) ∧ (∀ s∈smallSets a R,0 ≤ V s) ∧
    sharpPrice a M R B V p ≤ q

theorem sharpSweep (d : Tariff F) {M : ℕ → ℚ} {C : ℚ} (nc : 0 ≤ C) (nn : ∀ h,0 ≤ M h)
    (roll : ∀ b,RawGroups.rollup F.H (scaled F d) (mass F) b ≤ C*M b)
    (R : ℕ) {l : ℕ} (lo : 29 ≤ n) (hi : n ≤ 73)
    (fresh : ∀ z,∀ b, l ≤ b → loose b (entry F z).d.Q ∧ ∀ i,loose b ((entry F z).d.A i))
    {p : ℚ} (np : 0 ≤ p)
    (other : ∀ z,(entry F z).d.residualPrice R ≤
      (entry F z).d.prior * (∏ i,(entry F z).d.uplift i) * p)
    (T : Finset Layout) (sub : ∀ z,key F z∈T)
    (V : Layout → ℚ) (cost : ∀ s∈T,SharpAt (geom F s) n j l R M p (V s)) :
    Grouped.value univ (entry F) 1 ≤ C * ∑ s∈T,V s := by
  rw [Grouped.value,←sum_fiberwise_of_maps_to (fun z _ => sub z :
    ∀ z∈univ,key F z∈T),mul_sum]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨B,Y,b,sites,site,pos,e⟩ := cost s hs
  exact ((source F d s).sharpPriceBound (matchKey F s) nc nn roll R lo hi (fun z _ => fresh z)
    B b sites Y site pos np (fun z _ => other z)).trans (mul_le_mul_of_nonneg_left e nc)
end Forest

namespace Forest
open Paired.Forest
variable {b : Fin 11} {c : ℕ} {i : Fin 63}
theorem matchedLow (hj : 4*b.val+c<26)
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
        (∀ a∈J,SharpAt (geom F a) n (4*b.val+c) (b.val+1) R (partFee k g₀ b.val c T.card) u (W a)) ∧
        (∑ a∈J,W a) ≤ V g₀ T.card) :
    Paid k n b c (lengthEvent (4*b.val+c) i) V := by
  intro z s A S M g g₀ d inner T p change inc
  obtain ⟨R,u,J,W,nu,other,sub,fee,ceiling⟩ := costs z s A M g g₀ d inner T p change
  apply cellPrice _ _ _ _ _ _ A inc
  let F := singleRoster p hj w hw (b.val+1) s
  have nc : 0 ≤ partBase k M (4*b.val+c) (b.val+1) z s :=
    mul_nonneg (volPos ..).le
      (prod_nonneg fun a _ => div_nonneg ((Nat.cast_nonneg _).trans (p.stage a).mass) (by positivity))
  have e := sharpSweep F (singleRate p hj w hw (b.val+1) s) nc (partFeeNN k g₀ b.val c T.card)
    (singleRoll p hj w hw (b.val+1) s hc change) R (l:=b.val+1) lo hi
    (fun _ _ h => ⟨targetLoose h s.2,fun a => ownerLoose h (A a) (fun i => s.1 i a)⟩)
    nu other J sub W fee
  rw [←one_mul (avg _),←one_pow (need n (4*b.val+c+12) F.w.depth F.w.width)]
  exact (regional F _ (fun _ _ t => t.2.2) (le_refl (1:ℚ))
    (fun _ _ t => ⟨(),mem_univ _,t.1,t.2.1⟩)).trans (e.trans (mul_le_mul_of_nonneg_left ceiling nc))
theorem pairedPaid (hj : 4*b.val+c<26)
    (w : WindowPlan (4*b.val+c) i) (hw : w.depth ≤ 11)
    (hc : c<4) (lo : 29 ≤ n) (hi : n ≤ 73)
    (V : (Fin n → Paired.Status) → ℕ → ℚ)
    (costs : ∀ (z : Core k) (s : Paired.Ranks (Fin n)) (A : Fin n → Finset (Core k)) (M : Fin n → ℚ)
      (g g₀ : Fin n → Paired.Status) (d : Fin n → ℤ) (inner : Fin n) (T : Finset (Fin n))
      (p : Packet k A (routeOf k z) (4*b.val+c) M g d inner),
      Change b.val c g₀ g T →
      ∃ (R : ℕ) (u : ℚ) (J : Finset Layout) (W : Layout → ℚ),
        let F := singleRoster p hj w hw (b.val+1) s
        0 ≤ u ∧ Plan.residualTest n (4*b.val+c) w R u ∧
        (∀ a,key F a∈J) ∧
        (∀ a∈J,SharpAt (geom F a) n (4*b.val+c) (b.val+1) R (partFee k g₀ b.val c T.card) u (W a)) ∧
        (∑ a∈J,W a) ≤ V g₀ T.card) :
    Paid k n b c (lengthEvent (4*b.val+c) i) V := by
  apply matchedLow hj w hw hc lo hi V
  intro z s A M g g₀ d inner T p change
  obtain ⟨R,u,J,W,nu,check,sub,fee,v⟩ := costs z s A M g g₀ d inner T p change
  refine ⟨R,u,J,W,nu,?_,sub,fee,v⟩
  intro a
  have pre : b.val+1 ≤ 10 := by omega
  exact (entry (singleRoster p hj w hw (b.val+1) s) a).d.residualBill lo hi nu
    (targetLoose pre s.2) (fun z => ownerLoose pre (A z) (fun j => s.1 j z)) check
#print axioms pairedPaid
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

