import Uniform2754OrderedOfferEvaluate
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
def ratePrice (ρ : Fin n → Lane → ℚ) (g : ℕ)
    (bs : List ℕ) (E : ℕ → ℕ → ℚ) (j : Tagged n) :=
  (j.2.rate bs * ((∏ i,ρ i (taggedStart g bs j i)) *
    (∏ i,traceRate g j.2.masks j.2.tracks (terminalLane j.1.all j.1.live) i bs j.2.rows) * j.1.cost E)) * markedRate bs j.2

theorem rateEqn {ρ : Fin n → Lane → ℚ} {E : ℕ → ℕ → ℚ} {H : Fin n → Bool} {j : Tagged n}
    (dates : calendar s bs) (ok : admittedForm bs g q f M H j) :
    ratePrice ρ g bs E j = quote ρ g bs E j := by
  unfold quote firstCost ratePrice Archive.rate taggedRoute Archive.route
  rw [routeCost ok.2.2.1 dates]
  have eq : markedRate bs j.2=rankPortion j.2.tracks j.2.masks bs := rfl
  rw [eq]
  ring

#print axioms rateEqn
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
