import Uniform2754ChainRepairGapMission
import Uniform2754ChainRepairGapCaps
import Uniform2754ChainRepairGapSweep
import Uniform2754ChainRepairGapWord
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
open Paired Paired.Forest Paths
variable {j b c : ℕ} {i : Fin 63} {z : Core k}
variable {A : Fin n → Finset (Core k)} {M : Fin n → ℚ} {g g₀ : Fin n → Status}
    {d : Fin n → ℤ} {inner : Fin n} {T : Finset (Fin n)}

theorem oneMass (a : Finset (Core k)) (V : Vector11 → Prop) :
    probability (ownerCore k a V) =
      probability (onCore k a)*probability (fun x : Ticket => V (draw k x).2.1) := by
  have e : probability (fun x : Ticket => V (draw k x).2.1) =
      probability (fun r : _root_.Alias29.Digest.Ranks => V (splitRanks r).1) := by
    change probability (fun x : Ticket => V (splitRanks x.2).1) = _
    unfold probability
    rw [avgProd (A:=_root_.Alias29.Digest.Route) (B:=_root_.Alias29.Digest.Ranks)]
    simp only [avgConst]
  rw [e]
  exact GapReceipt.rankFactor (onCore k a) (fun r => V (splitRanks r).1)
    (by rintro ⟨x,u⟩ ⟨y,v⟩ (h : x=y);subst y;rfl)

theorem singleMass (p : Packet k A (routeOf k z) j M g d inner) (hj : j<26)
    (w : WindowPlan j i) (hw : w.depth ≤ 11) (l : ℕ) (s : Ranks (Fin n)) :
    mass (singleRoster p hj w hw l s) () =
      volume j l z s * (probability (history (onCore k ∘ A))*2) := by
  change probability (targetCore j l z s.2) *
    probability (history (fun a => ownerCore k (A a) (ownerRank l s a))) * 2 = _
  rw [←volEq,historyProb,historyProb]
  simp only [oneMass,prod_mul_distrib,Function.comp_apply]
  ring

def partBase (k : Fin 3) (M : Fin n → ℚ) (j l : ℕ) (z : Core k) (s : Ranks (Fin n)) :=
  volume j l z s * (∏ a,M a / (Fintype.card (Core k):ℚ))

def partFee (k : Fin 3) (g₀ : Fin n → Status) (b c r h : ℕ) :=
  2*Envelope.coeff n (Envelope.rates (high b c g₀ r) (mid b c g₀ r) (recent b c g₀ r)) h*
    (degreeScale k.val (4*b+c+1)/2048)^h

theorem singleRoll (p : Packet k A (routeOf k z) (4*b+c) M g d inner) (hj : 4*b+c<26)
    (w : WindowPlan (4*b+c) i) (hw : w.depth ≤ 11) (l : ℕ) (s : Ranks (Fin n))
    (hc : c<4) (t : Change b c g₀ g T) (h : ℕ) :
    let F := singleRoster p hj w hw l s
    RawGroups.rollup F.H (scaled F (singleRate p hj w hw l s)) (mass F) h  ≤ 
      partBase k M (4*b+c) l z s * partFee k g₀ b c T.card h := by
  let F := singleRoster p hj w hw l s
  let q := degreeScale k.val (4*b+c+1)/2048
  have q0 : 0 ≤ q := div_nonneg ((show (0:ℚ) ≤ 1 by norm_num).trans (le_max_left ..)) (by norm_num)
  have e := p.moment hc t.count.1 t.count.2 t.all h q q0
  have pos : 0 ≤ volume (4*b+c) l z s := mul_nonneg (nonnegAvg _) (nonnegAvg _)
  dsimp only [RawGroups.rollup]
  rw [show F.H=({()} : Finset Unit) by change (univ : Finset Unit)=_;simp,sum_singleton]
  rw [singleMass]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left e (mul_nonneg pos (by norm_num : (0:ℚ) ≤ 2))).trans ?_)
  · change volume _ _ _ _ * (probability _*2) *
      orderedCost univ (fun a => packetPrice (4*b+c) g d a*q) h  ≤  _
    exact le_of_eq (by ring)
  unfold partBase partFee q
  exact le_of_eq (by ring)
end Forest
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
open Paired.Forest
variable {b c : ℕ} {i : Fin 63} {z : Core k}
variable {A : Fin n → Finset (Core k)} {M : Fin n → ℚ} {g g₀ : Fin n → Paired.Status}
    {d : Fin n → ℤ} {inner : Fin n} {T : Finset (Fin n)}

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
end Forest
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Forest
open Paired.Forest
variable {b c : ℕ} {i : Fin 63} {z : Core k}
variable {A : Fin n → Finset (Core k)} {M : Fin n → ℚ} {g g₀ : Fin n → Paired.Status}
    {d : Fin n → ℤ} {inner : Fin n} {T : Finset (Fin n)}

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
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
