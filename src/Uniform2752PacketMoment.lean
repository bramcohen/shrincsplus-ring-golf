import Uniform2752PacketKey
import Uniform2754ChainRepairGapSliceBill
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

set_option autoImplicit false

def packetRows (j : ℕ) (g : Fin n → Status) (d : Fin n → ℤ) :=
  fun a => packetKey j (d a) (g a)

theorem Packet.key_counts (p : Packet k A w (4*b+c) M g d inner) (hc : c < 4)
    (t : Change b c g₀ g T) :
    (univ.filter fun a => 4 < (packetRows (4*b+c) g d a).2).card ≤ high b c g₀ T.card ∧
    (univ.filter fun a => 2 < (packetRows (4*b+c) g d a).2).card ≤
      high b c g₀ T.card + mid b c g₀ T.card ∧
    (univ.filter fun a => 1 < (packetRows (4*b+c) g d a).2).card ≤ recent b c g₀ T.card := by
  have eq (a : Fin n) : (packetRows (4*b+c) g d a).2 = tier b c (g a) := (p.key hc a).2.symm
  simp only [eq]
  exact ⟨t.count.1, t.count.2, t.all⟩

theorem Packet.key_bound (p : Packet k A w (4*b+c) M g d inner) (hc : c < 4)
    {H L R : ℕ}
    (four : (univ.filter fun a => 4 < (packetRows (4*b+c) g d a).2).card ≤ H)
    (two : (univ.filter fun a => 2 < (packetRows (4*b+c) g d a).2).card ≤ H + L)
    (one : (univ.filter fun a => 1 < (packetRows (4*b+c) g d a).2).card ≤ R)
    (h : ℕ) (q : ℚ) (hq : 0 ≤ q) :
    probability (history (onCore k ∘ A)) *
      orderedCost univ (fun a => ((packetRows (4*b+c) g d a).1 : ℚ)*q) h ≤
    (∏ a, M a / (Fintype.card (Core k):ℚ)) * Envelope.coeff n
      (Envelope.rates H L R) h * q^h := by
  have eq (a : Fin n) : (packetRows (4*b+c) g d a).2 = tier b c (g a) := (p.key hc a).2.symm
  simp only [eq] at four two one
  have rate (a : Fin n) : ((packetRows (4*b+c) g d a).1 : ℚ) =
      packetPrice (4*b+c) g d a := (p.key hc a).1.symm
  simp only [rate]
  exact p.moment hc four two one h q hq

theorem Packet.key_moment (p : Packet k A w (4*b+c) M g d inner) (hc : c < 4)
    (t : Change b c g₀ g T) (h : ℕ) (q : ℚ) (hq : 0 ≤ q) :
    probability (history (onCore k ∘ A)) *
      orderedCost univ (fun a => ((packetRows (4*b+c) g d a).1 : ℚ)*q) h ≤
    (∏ a, M a / (Fintype.card (Core k):ℚ)) * Envelope.coeff n
      (Envelope.rates (high b c g₀ T.card) (mid b c g₀ T.card)
        (recent b c g₀ T.card)) h * q^h := by
  obtain ⟨four, two, one⟩ := p.key_counts hc t
  exact p.key_bound hc four two one h q hq

theorem singleRoll_key (p : Packet k A (routeOf k z) (4*b+c) M g d inner) (hj : 4*b+c<26)
    (w : WindowPlan (4*b+c) i) (hw : w.depth ≤ 11) (l : ℕ) (s : Ranks (Fin n))
    (hc : c<4) (t : Change b c g₀ g T) (h : ℕ) :
    let F := singleRoster p hj w hw l s
    RawGroups.rollup F.H (scaled F (singleRate p hj w hw l s)) (mass F) h  ≤
      partBase k M (4*b+c) l z s * partFee k g₀ b c T.card h := by
  let F := singleRoster p hj w hw l s
  let q := degreeScale k.val (4*b+c+1)/2048
  have q0 : 0 ≤ q := div_nonneg ((show (0:ℚ) ≤ 1 by norm_num).trans (le_max_left ..)) (by norm_num)
  have e := p.key_moment hc t h q q0
  have rate (a : Fin n) : ((packetRows (4*b+c) g d a).1 : ℚ) =
      packetPrice (4*b+c) g d a := (p.key hc a).1.symm
  simp only [rate] at e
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

#print axioms Packet.key_counts
#print axioms Packet.key_bound
#print axioms Packet.key_moment
#print axioms singleRoll_key
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
