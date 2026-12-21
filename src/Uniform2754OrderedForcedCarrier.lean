import Uniform2754OrderedSuppliedPrice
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

variable {G d : ℕ}

theorem forcedCarrier {X : Type} {p : X → Contacts.Path} {T : Finset X}
    (bits : ℕ → Bool) (bound : s+j ≤ 44)
    (long : min G (d+1) ≤ j)
    (exactLength : (d=G ∨ d<36-s) → j=min G (d+1))
    (route : ∀ b < min G (d+1), bits b=w.dir (s+b) ↔ b<d)
    (sp : Sparse p blank T (s+j) T.card)
    (base : ∀ x∈T,(p x).site s=w.site s)
    (known : ∀ x∈T,∀ b<j,(p x).dir (s+b)=bits b) :
    Carried w s G d p T := by
  let W := shiftGoal w
  let U := frozen (W.site s) s j bits
  have aligned : Aligned (w.site 0) 0 s w W := targetOrigin w (Nat.zero_le _) (by omega)
  have count : U.card=2^(46-j) := frozenCount (by omega)
  have follow (x) (hx : x∈U) : x∈carrierPool W s G d := by
    refine mem_filter.mpr ⟨?_,?_⟩
    · obtain ⟨v,_,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨v,mem_univ _,rfl⟩
    intro b hb
    rw [frozenBits (by omega) hx b (by omega),aligned.bits (s+b) (by omega) (by omega)]
    exact route b hb
  refine ⟨⟨s+j,U,card_pos.mp (by rw [count];positivity),frozenStable bound,?_,
    fun x hx => carrierRun (follow x hx),fun x hx => carrierStart (follow x hx),?_⟩⟩
  · refine releaseFrozen (i:=s) (j:=j) (Nat.zero_le _) le_rfl (by omega) bound sp ?_ known
    intro x hx
    rw [base x hx]
    exact aligned.site.symm
  intro standard
  rw [count,Nat.cast_pow,Nat.cast_ofNat,←exactLength standard,←pow_add,
    Nat.sub_add_cancel (show j ≤ 46 by omega)]
#print axioms forcedCarrier
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
