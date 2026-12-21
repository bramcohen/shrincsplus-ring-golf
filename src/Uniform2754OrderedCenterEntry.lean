import Uniform2754OrderedOfferLedger
import Uniform2754OrderedOfferFirst
import Uniform2754OrderedFixedWindow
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

variable {i : Fin n} {D : Finset Seed} {C : Account} {P : ℚ}
    {y : List (Record (Fin n))}


theorem bookCenter {r : ℕ} (early : s ≤ 44) (bound : r ≤ 46)
    (base : ∀ x∈D,(play x).site s = w.site s) :
    ready w s D (.ordinary (.center ((2:ℚ)^(46-r) * 2^r))) := by
  rw [←pow_add,Nat.sub_add_cancel bound]
  intro U sub
  exact ⟨freeSource early (fun a ha b hb => (base a (sub ha)).trans (base b (sub hb)).symm),
    fun a ha => base a (sub ha)⟩

theorem entryDue {ρ : Fin n → Lane → ℚ} {j : Tagged n} {H : Fin n → Bool}
    (dates : calendar s bs) (ok : admittedForm bs g q f M H j)
    (enter : enters w (S i) s g j.2.masks j.2.tracks (terminalLane j.1.all j.1.live)
      i bs j.2.rows C)
    (price : reserve (S i).card C s (taggedStart g bs j i) ≤ ρ i (taggedStart g bs j i)) :
    due ρ g bs j w S i := by
  refine resumed dates ok.2.2.1 (by unfold terminalLane; split_ifs <;> decide)
    (by unfold terminalLane; split_ifs <;> decide) ?_
  exact ⟨C,(S i).card,le_rfl,enter.1,enter.2.1,enter.2.2.1,enter.2.2.2,price⟩

theorem centerDue {ρ : Fin n → Lane → ℚ} {j : Tagged n} {H : Fin n → Bool}
    (dates : calendar s bs) (ok : admittedForm bs g q f M H j)
    (enter : enters w (S i) s g j.2.masks j.2.tracks (terminalLane j.1.all j.1.live)
      i bs j.2.rows (.ordinary (.center P)))
    (center : taggedStart g bs j i = .centered) (fee : P ≤ ρ i .centered) :
    due ρ g bs j w S i := by
  apply entryDue dates ok enter
  rw [center]
  rw [reserve,if_neg (by decide : Lane.centered ≠ .none),price]
  split
  next h => exact False.elim (Account.due h)
  exact fee
#print axioms bookCenter
#print axioms centerDue
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
