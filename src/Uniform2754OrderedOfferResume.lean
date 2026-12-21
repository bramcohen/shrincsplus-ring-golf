import Uniform2754OrderedOfferFinish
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

variable {i : Fin n} {D : Finset Seed} {N : ℕ} {C : Account}

theorem resume (dates : calendar s bs) (ok : compatible g m X z bs us)
    (last : z i ≠ .c) (last' : z i ≠ .d)
    (sz : D.card ≤ N) (entry : ready w s D C)
    (exec : program s C (script g i m (X i) C bs us))
    (real : ∀ y ∈ D, reads (play y) w s (script g i m (X i) C bs us))
    (hot : (process s C (script g i m (X i) C bs us)).hot=true ↔ z i=.centered) :
    finish w D (z i) (reserve N C s (backward g m X z bs us i) * traceRate g m X z i bs us) := by
  have lim : s ≤ 36 := by cases bs <;> simp only [calendar] at dates <;> omega
  have endOK := execute entry exec real
  exact (finishReady endOK hot sz last last').mono
    (telescope (validSound (entry _ (Subset.refl _)) lim) dates ok exec)

def ordinary (w : Contacts.Path) (D : Finset Seed) (s g : ℕ) (m : Masks)
    (X : Tracks n) (z : Lanes n) (i : Fin n) (bs : List ℕ) (us : Atlas (Fin n)) (R : ℚ) :=
  ∃ (C : Account) (N : ℕ), D.card ≤ N ∧ ready w s D C ∧
    program s C (script g i m (X i) C bs us) ∧
    (∀ y ∈ D, reads (play y) w s (script g i m (X i) C bs us)) ∧
    ((process s C (script g i m (X i) C bs us)).hot=true ↔ z i=.centered) ∧
    reserve N C s (backward g m X z bs us i) ≤ R

theorem resumed {R : ℚ} (dates : calendar s bs) (ok : compatible g m X z bs us)
    (last : z i ≠ .c) (last' : z i ≠ .d)
    (offer : ordinary w D s g m X z i bs us R) :
    finish w D (z i) (R * traceRate g m X z i bs us) := by
  obtain ⟨C,N,sz,entry,exec,real,hot,le⟩ := offer
  exact (resume dates ok last last' sz entry exec real hot).mono
    (mul_le_mul_of_nonneg_right le traceNN)
#print axioms resumed
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
