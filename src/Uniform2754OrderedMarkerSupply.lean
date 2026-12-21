import Uniform2754OrderedHelperSupply
import Uniform2754OrderedEdgeSeeds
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

variable {G d δ cut : ℕ} {ξ : ℤ} {X : Type} {p₀ : X → Contacts.Path} {T : Finset X}

def laneFee (i s j δ : ℕ) : Lane → ℚ := firstFee 1 (fun L => feeAt 1 δ L j) i s

theorem normalizedMarker (l : Lane) :
    firstFee P (fun L => feeAt P δ L j) i s l=laneFee i s j δ l * P := by
  unfold laneFee firstFee feeAt
  split_ifs <;> ring

structure FixedMarker (w : Contacts.Path) (i j : ℕ) (p : X → Contacts.Path)
    (T : Finset X) (site : Site) (bits : ℕ → Bool) : Prop where
  sparse : Sparse p blank T (i+1+j) T.card
  fixed : ∀ x∈T,AnyCut.normal (w.site 0) 0 (i+1) ((p x).site (i+1))=site
  known : ∀ x∈T,∀ b<j,(p x).dir (i+1+b)=bits b

variable {site : Site} {bits : ℕ → Bool}

theorem FixedMarker.provide (u : FixedMarker w i j p₀ T site bits)
    (lo : 26 ≤ i) (hi : i+1 ≤ 32) (first : i+1 ≤ s) (lag : s ≤ i+1+3)
    (short : j≤9)
    (visit : appointment (shiftGoal w) (frozen site (i+1) j bits) i j δ cut
      (2^(46-j)))
    (exceptionDate : cut=0 ∨ (cut=s+d ∧ d<G ∧ s+d<36)) :
    Supplied w s G d p₀ T (fun b => b=false) (laneFee i s j δ) := by
  let D := frozen site (i+1) j bits
  have bound : i+1+j ≤ 44 := by omega
  have count : D.card=2^(46-j) := frozenCount (by omega)
  have charge : (D.card:ℚ)=2^(46-j) := by rw [count,Nat.cast_pow,Nat.cast_ofNat]
  have dorm := visit.honor (Subset.refl _) lo hi
  refine ⟨⟨i+1+j,D,card_pos.mp (by rw [count];positivity),frozenStable bound,
    releaseFrozen (Nat.zero_le _) first (by omega) bound u.sparse u.fixed u.known,
    fun _ hx => dorm.cold first (by omega) hx,?_⟩⟩
  intro hot cold
  refine allowance.marked i j δ cut _ _ visit cold lo hi first lag exceptionDate le_rfl ?_
  intro l
  rw [charge,normalizedMarker]

theorem FixedMarker.touch (u : FixedMarker w i j p₀ T site bits) (hi : i+1+j ≤ 44)
    {x : X} (mem : x∈T) {y : Seed} (hy : y∈frozen site (i+1) j bits) :
    (play y).site (i+1+j)=AnyCut.normal (w.site 0) 0 (i+1+j) ((p₀ x).site (i+1+j)) := by
  have all (b : ℕ) (hb : b ≤ j) :
      (play y).site (i+1+b)=AnyCut.normal (w.site 0) 0 (i+1+b) ((p₀ x).site (i+1+b)) := by
    induction b with
    | zero => exact (frozenStart hy).trans (u.fixed x mem).symm
    | succ b ih =>
      rw [←Nat.add_assoc,Path.follows,Path.follows,ih (by omega),frozenBits (by omega) hy b hb,
        u.known x mem b hb,normalStep _ (Nat.zero_le _)]
  exact all j le_rfl

theorem shiftCopies (w : Contacts.Path) (hi : i < 44) :
    copies w (shiftGoal w) (w.site 0) 0 i := by
  have eq := targetOrigin w (Nat.zero_le i) hi.le
  exact ⟨eq.site,eq.bits i le_rfl hi⟩

theorem FixedMarker.mark (u : FixedMarker w i j p₀ T site bits)
    (hi : i+1+j ≤ 44) {x : X} (mem : x∈T) (hit : markAt (p₀ x) w i j ξ)
    {y : Seed} (hy : y∈frozen site (i+1) j bits) :
    markAt (play y) (shiftGoal w) i j ξ := by
  exact ⟨hit.1,hit.2.1,((shiftCopies w (i:=i) (by omega)).siteRelative
    (a:=p₀ x) (a':=play y) (j:=j) (Nat.zero_le _) (u.touch hi mem hy) _).mpr hit.2.2⟩
#print axioms FixedMarker.provide
#print axioms FixedMarker.mark
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
