import Uniform2754OrderedExitTerminal
import Uniform2754OrderedOfferTogether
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


def rowShare (i : Fin n) (G : ℕ) (j : Tagged n) (d : ℕ) :=
  if h : i ∈ j.1.live then
    portion (⟨i,j.1.property h⟩ : ↥j.1.all) G d (orient j.1.all j.1.live)
  else if d = 0 then j.1.cost table8 else 0

theorem rowShareNN {j : Tagged n} (nn : 0 ≤ j.1.cost table8) (i : Fin n) :
    0 ≤ rowShare i G j d := by
  unfold rowShare
  split
  · exact portionNN ..
  split <;> first | exact nn | exact le_rfl

theorem rowShareTotal (i : Fin n) (G : ℕ) (j : Tagged n) :
    ∑ d ∈ range (G+1), rowShare i G j d = j.1.cost table8 := by
  by_cases h : i ∈ j.1.live
  · simp only [rowShare,dif_pos h]
    obtain ⟨a,b⟩ := supportSize (T:=j.1.all) (K:=j.1.live) j.1.property
    rw [portionTotal,a,b]
    rfl
  simp [rowShare,h]

theorem exitReceipt {ρ : Fin n → Lane → ℚ} {j : Tagged n}
    (h : B≤44) (nn : ∀ i l, 0 ≤ ρ i l)
    (i : Fin n) (hg : G ≤ 8) (hd : d ≤ G) (on : i ∈ j.1.live)
    (run : ∀ x ∈ S i, trace G d (play x) (goal B t))
    (pay : ∀ i, due ρ g bs j (goal B t) S i) :
    avg (fun R => renewCount B S j.1.all j.1.live (switchRanks j.1.all v R) t) ≤
      ((∏ i,ρ i (taggedStart g bs j i)) *
       (∏ i,traceRate g j.2.masks j.2.tracks (terminalLane j.1.all j.1.live) i bs j.2.rows)) *
        rowShare i G j d := by
  rw [rowShare,dif_pos on,←prod_mul_distrib]
  exact terminalByExit h j.1.property _ (fun i => mul_nonneg (nn i _) traceNN)
    ⟨i,j.1.property on⟩ hg hd on run pay
#print axioms rowShareTotal
#print axioms rowShareNN
#print axioms exitReceipt
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
