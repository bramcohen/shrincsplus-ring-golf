import Uniform2754OrderedOfferSweep
import Uniform2754OrderedOfferExit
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

theorem beforeCut {G P d : ℕ} {live : ℕ → Bool} (W : ℕ → ℚ)
    (run : matchesRun live G P d) (h : d < min G P) :
    shares live G P d W = ∑ e ∈ range (G-P+1), W e := by
  exact sum_congr rfl fun _ _ => if_pos ⟨run,fun le => (not_le.mpr h le).elim⟩

theorem atCut {G P d : ℕ} {live : ℕ → Bool} (W : ℕ → ℚ)
    (run : matchesRun live G P d) (h : min G P ≤ d) (lim : d ≤ G) :
    shares live G P d W = W (d-min G P) := by
  unfold shares
  rw [sum_eq_single_of_mem (d-min G P) (mem_range.mpr (by omega)),if_pos ⟨run,fun _ => by omega⟩]
  intro b _ ne
  exact if_neg fun yes => ne (by have := yes.2 h;omega)

def follows (X : Tracks n) (i : Fin n) (s u : ℕ) :=
  ((X i (s+4*(u/4))).atSlot (u%4)).live

theorem runMatch {carrier : Contacts.Path} {i : Fin n} {G P d : ℕ}
    (model : ∀ b, b < P → Models carrier w (s+4*(b/4)) (X i (s+4*(b/4))))
    (pattern : ∀ b < min P (min G (d+1)), (Reentry.slot carrier w s b).live=true ↔ b<d) :
    matchesRun (follows X i s) G P d := by
  intro b hb
  have eq := (model b (by omega)).2 (b%4) (by omega)
  unfold Reentry.slot at eq
  rw [show s+4*(b/4)+b%4=s+b by omega] at eq
  unfold follows
  rw [←eq]
  exact pattern b hb

#print axioms atCut
#print axioms runMatch
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
