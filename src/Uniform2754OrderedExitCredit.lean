import Uniform2754OrderedExitJoin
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

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies} {u : Archive n}
    {x : Fin n → Seed} {b : Bonus n}


namespace Offers

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Stopping
variable {G d : ℕ}



def creditOne (i : Fin n) (r : ℕ) (ρ : Fin n → Lane → ℚ) (j : Fin n) (l : Lane) :=
  ρ j l * if j = i then 2^r else 1

theorem creditNN {ρ : Fin n → Lane → ℚ} (i : Fin n) (r : ℕ)
    (nn : ∀ j l,0 ≤ ρ j l) : ∀ j l,0 ≤ creditOne i r ρ j l := by
  intro j l
  refine mul_nonneg (nn j l) ?_
  split <;> positivity

theorem creditProduct (i : Fin n) (r : ℕ) (ρ : Fin n → Lane → ℚ) (a : Lanes n) :
    (∏ j,creditOne i r ρ j (a j)) = (∏ j,ρ j (a j)) * 2^r := by
  simp only [creditOne,prod_mul_distrib]
  simp

def unitBill (ρ : Fin n → Lane → ℚ) (g : ℕ) (bs : List ℕ) (j : Tagged n) (E : ℚ) :=
  ((∏ i,ρ i (taggedStart g bs j i)) *
    (∏ i,traceRate g j.2.masks j.2.tracks (terminalLane j.1.all j.1.live) i bs j.2.rows)) * E

theorem creditBill (i : Fin n) (r : ℕ) (ρ : Fin n → Lane → ℚ) (j : Tagged n) (E : ℚ) :
    unitBill (creditOne i r ρ) g bs j E / 2^r = unitBill ρ g bs j E := by
  unfold unitBill
  rw [creditProduct]
  field_simp

theorem stopReceipt {ρ : Fin n → Lane → ℚ} {j : Tagged n} {P : ℕ}
    (h : B≤44) (nn : ∀ i l, 0 ≤ ρ i l)
    (i : Fin n) (hg : G ≤ 8) (hd : d ≤ G) (nn8 : 0 ≤ j.1.cost table8)
    (cross : P < G → P ≤ d → i ∈ j.1.live ∧
      ∀ x ∈ S i, trace (G-P) (d-P) (play x) (goal B t))
    (pay : ∀ k, due (creditOne i (min G (d+1)) ρ) g bs j (goal B t) S k) :
    avg (fun R => renewCount B S j.1.all j.1.live (switchRanks j.1.all v R) t) /
      2^min G (d+1) ≤ unitBill ρ g bs j (exitFee i G P d j) := by
  rw [←creditBill i (min G (d+1))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold exitFee
  split
  · exact receipt h (creditNN _ _ nn) le_rfl nn8 pay
  next late =>
    obtain ⟨on,tr⟩ := cross (by omega) (by omega)
    rw [min_eq_right (show P ≤ G by omega)]
    exact exitReceipt h (creditNN _ _ nn) i (by omega) (by omega) on tr pay
#print axioms stopReceipt
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
