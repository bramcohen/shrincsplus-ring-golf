import Uniform2754ChainMomentEnvelope
import Uniform2754ChainRepairGapRoster
import Uniform2754ChainRepairGapPacket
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
theorem paidWeights (m M r R : Fin n → ℚ)
    (nn : ∀ i,0 ≤ m i) (pr : ∀ i,0 ≤ r i)
    (plain : ∀ i,m i ≤ M i) (paid : ∀ i,m i*r i ≤ M i*R i) (b : ℕ) :
    (∏ i,m i)*orderedCost univ r b ≤ (∏ i,M i)*orderedCost univ R b := by
  rw [orderedCost,orderedCost,mul_left_comm,mul_left_comm (∏ i,M i)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [subsetCost,subsetCost,mul_sum,mul_sum]
  refine sum_le_sum fun t _ => ?_
  have expr (a f : Fin n → ℚ) :
      (∏ i,a i)*(∏ i∈t,f i) = ∏ i,a i*(if i∈t then f i else 1) := by
    rw [prod_mul_distrib,←prod_filter,show univ.filter (fun i => i∈t)=t by ext;simp]
  rw [expr,expr]
  refine prod_le_prod ?_ ?_
  · intro i _
    exact mul_nonneg (nn _) (by split;exact pr i;exact zero_le_one)
  intro i _
  split
  · exact paid i
  simpa using plain i

theorem massBound (m M r R : Fin n → ℚ)
    (nn : ∀ i,0 ≤ m i) (pr : ∀ i,0 ≤ r i)
    (plain : ∀ i,m i ≤ M i) (paid : ∀ i,m i*r i ≤ M i*R i)
    {high mid recent : ℕ}
    (pos : ∀ i,0 ≤ R i) (top : ∀ i,R i ≤ 8)
    (four : (univ.filter fun a => 4 < R a).card ≤ high)
    (two : (univ.filter fun a => 2 < R a).card ≤ high+mid)
    (one : (univ.filter fun a => 1 < R a).card ≤ recent)
    (b : ℕ) (g : ℚ) (h : 0 ≤ g) :
    (∏ i,m i)*orderedCost univ (fun a => r a*g) b ≤
      (∏ i,M i)*Envelope.coeff n (Envelope.rates high mid recent) b*g^b := by
  rw [scaleProd,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg h b)
  refine (paidWeights m M r R nn pr plain paid b).trans ?_
  have u := Envelope.major univ R (fun a _ => pos a) (fun a _ => top a) four two one b
  rw [card_univ,Fintype.card_fin] at u
  exact mul_le_mul_of_nonneg_left u (prod_nonneg fun i _ => (nn i).trans (plain i))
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
open Paired
variable {j b c : ℕ} {A : Fin n → Finset (Core k)} {M : Fin n → ℚ}
    {g : Fin n → Status} {d : Fin n → ℤ} {z : Fin n}

def packetPrice (j : ℕ) (g : Fin n → Status) (d : Fin n → ℤ) :=
  GapReceipt.tagRate j (free g) (live g) (fun a => atTime (j+1) (g a)) d

theorem Packet.cost (p : Packet k A w (4*b+c) M g d z) (hc : c<4) (a : Fin n) :
    (A a).card*packetPrice (4*b+c) g d a  ≤  M a*tier b c (g a) := by
  have h := p.stage a
  have e := h.mass
  unfold packetPrice GapReceipt.tagRate
  simp only [free,live,mem_filter,mem_univ,true_and]
  split
  · rename_i t; rw [t,tier];push_cast;linarith
  split
  · rename_i t; rw [t,tier];push_cast;linarith
  have u := h.rate hc (p.tag a) (p.priced a) ⟨by assumption,by assumption⟩
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr u) (by positivity)) ?_
  rw [Nat.cast_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right h.size (by positivity)

theorem Packet.moment (p : Packet k A w (4*b+c) M g d z) (hc : c<4)
    {high mid recent : ℕ}
    (four : (univ.filter fun a => 4 < tier b c (g a)).card  ≤  high)
    (two : (univ.filter fun a => 2 < tier b c (g a)).card  ≤  high+mid)
    (one : (univ.filter fun a => 1 < tier b c (g a)).card  ≤  recent)
    (h : ℕ) (q : ℚ) (hq : 0 ≤ q) :
    probability (history (onCore k ∘ A)) *
      orderedCost univ (fun a => packetPrice (4*b+c) g d a*q) h  ≤ 
    (∏ a, M a/(Fintype.card (Core k):ℚ))*Envelope.coeff n
      (Envelope.rates high mid recent) h*q^h := by
  rw [historyProb]
  simp only [Function.comp_apply,countCore]
  refine massBound _ _ _ (fun a => (tier b c (g a):ℚ)) (fun _ => by positivity)
    (fun _ => le_trans zero_le_one (GapReceipt.tagPos ..)) ?_ ?_
    (fun _ => by positivity) (fun i => by exact_mod_cast (tierRange b c (g i)).2)
    ?_ ?_ ?_ h q hq
  · exact fun a => div_le_div_of_nonneg_right (p.stage a).mass (by positivity)
  · intro a
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (p.cost hc a) (by positivity)
  · simpa using four
  · simpa using two
  · simpa using one
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
