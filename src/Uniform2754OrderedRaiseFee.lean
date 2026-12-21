import Uniform2754OrderedGroupedSupply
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
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies}
    {x : Fin n → Seed} {b : Bonus n}

namespace Offers
open Reentry.Partial.Ordered
variable {D E : Finset Seed} {P : ℚ} {start lag date rad time : ℕ}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Paired.Forest

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.Survival
variable {A : Finset (Core k)} {j i : ℕ}

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered (batchOf takeTicket)



variable {G d : ℕ} {accept : Bool → Prop} {charge : Lane → ℚ}


theorem allowance.raise {hot : Bool} {α β : Lane → ℚ}
    (h : allowance w D s hot α G d) (up : ∀ l,α l ≤ β l) :
    allowance w D s hot β G d := by
  cases h with
  | ordinary C entry initial high =>
    exact .ordinary C entry initial fun l => (high l).trans (up l)
  | recent lag date rad P entry first high =>
    exact .recent lag date rad P entry first fun l => (high l).trans (up l)
  | liveNow base center high => exact .liveNow base center (high.trans (up _))
  | free unused used => exact .free (unused.trans (up _)) fun l ne => (used l ne).trans (up l)
  | marked i j δ cut P cap site cold lo hi first lag exceptionDate mass high =>
    exact .marked i j δ cut P cap site cold lo hi first lag exceptionDate mass
      fun l => (high l).trans (up l)

theorem Supplied.raise {X : Type} {p : X → Contacts.Path} {T : Finset X}
    (h : Supplied w s G d p T accept charge) {β : Lane → ℚ}
    (up : ∀ l,charge l ≤ β l) : Supplied w s G d p T accept β := by
  obtain ⟨r,U,one,st,rel,flags,fee⟩ := h.realize
  exact ⟨⟨r,U,one,st,rel,flags,fun hot ok => (fee hot ok).raise fun l =>
    mul_le_mul_of_nonneg_right (up l) (Nat.cast_nonneg _)⟩⟩

theorem laneFee_mono {j' δ : ℕ} (le : j ≤ j') (l : Lane) :
    laneFee i s j δ l ≤ laneFee i s j' δ l := by
  unfold laneFee firstFee feeAt Reentry.Partial.Ordered.reuse
  split_ifs <;> try exact le_rfl
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega))) (by norm_num)
#print axioms Supplied.raise
#print axioms laneFee_mono
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
