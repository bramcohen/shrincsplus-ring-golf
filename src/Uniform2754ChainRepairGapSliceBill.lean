import Uniform2754ChainRepairGapMission
import Uniform2754ChainRepairGapCaps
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
#print axioms singleRoll
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

