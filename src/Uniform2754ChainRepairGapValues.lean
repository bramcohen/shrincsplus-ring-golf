import Uniform2754ChainRepairGapPacket
import Uniform2754ChainRepairGapEnvelope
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
#print axioms Packet.moment
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

