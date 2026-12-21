import Uniform2754OrderedOfferResume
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

/-- Spend only the observed row's factor. Once a first visit starts an ordinary
    account, the existing program prices the remaining rows. -/
def pending (w : Contacts.Path) (D : Finset Seed) (g : ℕ) (m : Masks)
    (X : Tracks n) (z : Lanes n) (i : Fin n) :
    List ℕ → Atlas (Fin n) → ℚ → Prop
  | [],[],R => finish w D (z i) R
  | b::ds,y::ys,R =>
      let L := backward g m X z ds ys i
      let C := R * oneRate b (X i b) (readRow g b i (m b) y) L
      ordinary w D (b+4) g m X z i ds ys C ∨ pending w D g m X z i ds ys C
  | _,_,_ => False

theorem pending.finishAt {i : Fin n} {D : Finset Seed} {R : ℚ}
    (dates : calendar s bs) (ok : compatible g m X z bs us)
    (last : z i ≠ .c) (last' : z i ≠ .d)
    (offer : pending w D g m X z i bs us R) :
    finish w D (z i) (R * traceRate g m X z i bs us) := by
  induction bs generalizing s us R with
  | nil =>
    cases us with
    | nil => simpa only [traceRate,mul_one] using (show finish w D (z i) R from offer)
    | cons => simp [compatible] at ok
  | cons b bs ih =>
    cases us with
    | nil => simp [compatible] at ok
    | cons y ys =>
      obtain ⟨rfl,_,tail⟩ := dates
      rw [compatible] at ok
      rw [traceRate,←mul_assoc]
      rw [pending] at offer
      rcases offer with beginHere|defer
      · exact resumed tail ok.2 last last' beginHere
      exact ih tail ok.2 defer
#print axioms pending.finishAt
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
