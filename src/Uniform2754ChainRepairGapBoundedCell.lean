import Uniform2754ChainRepairGapSliceBill
import Uniform2754ChainRepairGapSweep
import Uniform2754ChainRepairGapWord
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
variable {b c : ℕ} {i : Fin 63} {z : Core k}
variable {A : Fin n → Finset (Core k)} {M : Fin n → ℚ} {g g₀ : Fin n → Paired.Status}
section
variable {d : Fin n → ℤ} {inner : Fin n} {T : Finset (Fin n)}

theorem linearFactor (C : ℕ → ℚ) (t B m : ℕ) (p : ℚ) (n : ℕ) (W : ℕ → ℚ) (a : ℚ) :
    Grouped.linear C t B m p n (fun j => a*W j)=a*Grouped.linear C t B m p n W := by
  unfold Grouped.linear
  rw [mul_sum]
  refine sum_congr rfl fun h _ => ?_
  have e : (∑ j∈Icc 2 h,(AnyCut.count n h j:ℚ)*(a*W j)/Suffix.discount B t^(j-1)) =
      a*∑ j∈Icc 2 h,(AnyCut.count n h j:ℚ)*W j/Suffix.discount B t^(j-1) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [e]
  ring

theorem singlePaid (p : Packet k A (routeOf k z) (4*b+c) M g d inner) (hj : 4*b+c<26)
    (w : WindowPlan (4*b+c) i) (hw : w.depth ≤ 11) (l : ℕ) (s : Paired.Ranks (Fin n))
    (hc : c<4) (t : Change b c g₀ g T)
    (lo : 29 ≤ n) (hi : n ≤ 73) {v : ℕ → ℕ} (cert : Plan.Projected n B v)
    (cut : 4*b+c+12 ≤ B) (pre : l ≤ B/4)
    {u : ℚ} {m : ℕ} (route : Route n (4*b+c+1) m u) (start : 4*b+c+1 ≤ m) (stop : m ≤ B)
    {D o R : ℚ} (hd : 1 ≤ D) (ho : 0 ≤ o) (hr : 0 ≤ R)
    (roll : ∀ h,partFee k g₀ b c T.card h  ≤  R * o^h)
    (Z : Scale) (zero : ∀ r,Z.V r 0=0) (W : ℕ → ℚ)
    (layout : ∀ h ≤ n,h≠1 → ∃ (J : Finset Layout) (x : ℚ),
      let F := singleRoster p hj w hw l s
      (∀ a,key F a∈J) ∧ 0 ≤ x ∧ 0<x^h ∧ R*cost F J D o x (Grouped.read Z h)/x^h  ≤  W h) :
    D^(need n (4*b+c+12) w.depth w.width) *
      avg (fun y => probability (fun h : Bucket n =>
        targetCore (4*b+c) l z s.2 y ∧ history (fun a => ownerCore k (A a) (ownerRank l s a)) h ∧
          lengthEvent (4*b+c) i k n h y))  ≤ 
      partBase k M (4*b+c) l z s *
        Grouped.linear (Coins.Integers.census v) (4*b+c+12) B m u n W := by
  let F := singleRoster p hj w hw l s
  let C := partBase k M (4*b+c) l z s
  have nn : 0 ≤ C := mul_nonneg (mul_nonneg (Paired.nonnegAvg _) (Paired.nonnegAvg _))
    (prod_nonneg fun a _ => div_nonneg ((Nat.cast_nonneg _).trans (p.stage a).mass) (by positivity))
  refine (regional F _ (fun _ _ e => e.2.2) hd
    (fun _ _ e => ⟨(),mem_univ _,e.1,e.2.1⟩)).trans ?_
  rw [←linearFactor]
  refine Grouped.projected univ (entry F) hd cert lo hi ?_ ?_ Z zero route start stop cut ?_
  · exact fun _ _ => targetLoose pre s.2
  · exact fun _ _ a => ownerLoose pre (A a) (fun i => s.1 i a)
  intro h hn nz
  obtain ⟨J,x,cover,hx,px,e⟩ := layout h hn nz
  refine (sweep F (singleRate p hj w hw l s) J cover hd ho (mul_nonneg nn hr) hx
    (fun a => (singleRoll p hj w hw l s hc t a).trans ?_) Z h px).trans ?_
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (roll a) nn
  rw [mul_assoc,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left e nn
#print axioms singlePaid
end

variable {d : Fin n → ℤ} {inner : Fin n} {T : Finset (Fin n)}

theorem boundedCell (p : Packet k A (routeOf k z) (4*b+c) M g d inner) (hj : 4*b+c<26)
    (w : WindowPlan (4*b+c) i) (hw : w.depth  ≤  11) (l : ℕ) (s : Paired.Ranks (Fin n))
    (hc : c<4) (t : Change b c g₀ g T)
    (lo : 29  ≤  n) (hi : n  ≤  73) {v : ℕ → ℕ} (cert : Plan.Projected n B v)
    (cut : 4*b+c+12  ≤  B) (pre : l  ≤  B/4)
    {u : ℚ} {m : ℕ} (route : Route n (4*b+c+1) m u) (start : 4*b+c+1  ≤  m) (stop : m  ≤  B)
    {D o R : ℚ} (hd : 1  ≤  D) (ho : 0  ≤  o) (hr : 0  ≤  R)
    (roll : ∀ h,partFee k g₀ b c T.card h   ≤   R * o^h)
    (Z : Scale) (zero : ∀ r,Z.V r 0=0) (W : ℕ → ℚ)
    (layout : ∀ h  ≤  n,h≠1 → ∃ (J : Finset Layout) (x : ℚ),
      let F := singleRoster p hj w hw l s
      (∀ a,key F a∈J) ∧ 0  ≤  x ∧ 0<x^h ∧ R*cost F J D o x (Grouped.read Z h)/x^h   ≤   W h)
    {q : ℚ} (ceiling : Grouped.linear (Coins.Integers.census v) (4*b+c+12) B m u n W  ≤ 
      D^(need n (4*b+c+12) w.depth w.width)*q)
    (S : Fin n → Finset (Core k)) (fit : ∀ a,S a⊆A a) :
    ∑ a∈Fintype.piFinset S,fixedCell (4*b+c) l z s (lengthEvent (4*b+c) i) a  ≤ 
      (∏ a,M a)*q := by
  apply cellPrice _ _ _ _ _ _ A fit
  have e := singlePaid p hj w hw l s hc t lo hi cert cut pre route start stop hd ho hr
    roll Z zero W layout
  have nn : 0 ≤ partBase k M (4*b+c) l z s :=
    mul_nonneg (volPos ..).le
      (prod_nonneg fun a _ => div_nonneg ((Nat.cast_nonneg _).trans (p.stage a).mass) (by positivity))
  have h := e.trans (mul_le_mul_of_nonneg_left ceiling nn)
  rw [mul_left_comm] at h
  exact le_of_mul_le_mul_left h (pow_pos (by linarith : 0<D) _)
#print axioms boundedCell
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
