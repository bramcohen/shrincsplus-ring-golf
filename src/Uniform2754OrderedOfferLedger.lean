import Uniform2754OrderedOfferCharge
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

def rowCost (ρ : Fin n → Lane → ℚ) (g : ℕ) (bs : List ℕ) (E : ℕ → ℕ → ℚ) (j : Tagged n) :=
  ((∏ i, ρ i (taggedStart g bs j i)) *
    (∏ i, traceRate g j.2.masks j.2.tracks (terminalLane j.1.all j.1.live) i bs j.2.rows)) *
      j.1.cost E

def due (ρ : Fin n → Lane → ℚ) (g : ℕ) (bs : List ℕ) (j : Tagged n)
    (w : Contacts.Path) (S : Fin n → Finset Seed) (i : Fin n) :=
  let X := j.2.tracks
  let Z := terminalLane j.1.all j.1.live
  let R := ρ i (taggedStart g bs j i)
  finish w (S i) (Z i) (R * traceRate g j.2.masks X Z i bs j.2.rows)

theorem receipt {ρ : Fin n → Lane → ℚ} {E : ℕ → ℕ → ℚ} {j : Tagged n}
    (h : B≤44) (nn : ∀ i l, 0 ≤ ρ i l)
    (m : table8 j.1.live.card (j.1.all.card-j.1.live.card) ≤ j.1.cost E)
    (pos : 0 ≤ j.1.cost E)
    (pay : ∀ i, due ρ g bs j (goal B t) S i) :
    avg (fun R => renewCount B S j.1.all j.1.live (switchRanks j.1.all v R) t) ≤
      rowCost ρ g bs E j := by
  unfold rowCost
  rw [←prod_mul_distrib]
  exact terminalCost h j.1.property _ (fun i => mul_nonneg (nn i _) traceNN) m pos pay

theorem traceDue {ρ : Fin n → Lane → ℚ} {j : Tagged n} {H : Fin n → Bool} {i : Fin n}
    (dates : calendar s bs) (ok : admittedForm bs g q f M H j)
    (p : pending w (S i) g j.2.masks j.2.tracks (terminalLane j.1.all j.1.live)
      i bs j.2.rows (ρ i (taggedStart g bs j i))) :
    due ρ g bs j w S i := by
  exact pending.finishAt dates ok.2.2.1 (by unfold terminalLane; split_ifs <;> decide)
    (by unfold terminalLane; split_ifs <;> decide) p

#print axioms receipt
#print axioms traceDue
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
