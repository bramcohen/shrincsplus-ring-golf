import Uniform2754OrderedPlainSweep
import Uniform2754OrderedMarkerRoles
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

variable {X : Type} {p₀ : X → Contacts.Path} {T : Finset X}
    {site : Site} {bits : ℕ → Bool}

structure PlainSource (w : Contacts.Path) (s : ℕ) (p : X → Contacts.Path)
    (T : Finset X) (accept : Bool → Prop) (charge : Lane → ℚ) : Prop where
  realize : ∃ (date : ℕ) (U : Finset Seed), U.Nonempty ∧ stable U ∧
    Release (w.site 0) 0 s date p T U ∧
    (∀ x∈U,accept (live (play x) (shiftGoal w) s)) ∧
    ∀ hot,accept hot → PlainBill (shiftGoal w) U s hot (fun l => charge l * U.card)

theorem Supplied.plain {accept : Bool → Prop} {charge : Lane → ℚ}
    (h : Supplied w s 0 0 p₀ T accept charge) : PlainSource w s p₀ T accept charge := by
  obtain ⟨r,U,one,st,rel,valid,fee⟩ := h.realize
  exact ⟨⟨r,U,one,st,rel,valid,fun b hb => .regular (fee b hb)⟩⟩

theorem FixedMarker.retired (u : FixedMarker w i j p₀ T site bits)
    (lo : 26 ≤ i) (hi : i+1 ≤ 32) (first : i+1 ≤ s) (lag : s ≤ i+1+3)
    (small : j ≤ 8) {e : ℕ} (before : e<j) (off : leaves w i e)
    (gone : i+1+e < s) {x : X} (mem : x∈T) (hit : markAt (p₀ x) w i j (size j)) :
    PlainSource w s p₀ T (fun b => b=false) (laneFee i s j 10) := by
  let D := frozen site (i+1) j bits
  have bound : i+1+j ≤ 44 := by omega
  have count : D.card=2^(46-j) := frozenCount (by omega)
  have visit : appointment (shiftGoal w) D i j 10 (i+1+e) D.card :=
    Or.inr ⟨rfl,nearEdge (turned (by omega) off) (by omega) before small
      (fun _ hy => u.mark bound mem hit hy) (frozenSparse bound)⟩
  have dorm := visit.honor (Subset.refl _) lo hi
  refine ⟨⟨i+1+j,D,card_pos.mp (by rw [count];positivity),frozenStable bound,
    releaseFrozen (Nat.zero_le _) first (by omega) bound u.sparse u.fixed u.known,
    fun _ hx => dorm.cold first (by omega) hx,?_⟩⟩
  exact fun _ cold => .past i j 10 (i+1+e) D.card visit cold lo hi first lag gone
    (fun _ => le_of_eq (normalizedMarker _))

theorem plainSources (hi : s ≤ 44) (A : Fin n → X → Contacts.Path)
    (T : Fin n → Finset X) (source : (Fintype.piFinset T).Nonempty)
    (accept : Fin n → Bool → Prop) (ρ : Fin n → Lane → ℚ)
    (helpers : ∀ k,PlainSource w s (A k) (T k) (accept k) (ρ k)) :
    ∃ U,(∀ k,stable (U k)) ∧
      (∀ x∈Fintype.piFinset U,flagAt (shiftGoal w) s x∈selectedFlags accept) ∧
      (∀ H∈selectedFlags accept,∀ k,PlainBill (shiftGoal w) (U k) s (H k) (fun l => ρ k l * (U k).card)) ∧
      physicalAverage s w A T ≤ seedAverage s (shiftGoal w) U := by
  choose r U one st rel flags fee using fun k => (helpers k).realize
  have dest : (Fintype.piFinset U).Nonempty := by
    choose x hx using one
    exact ⟨x,Fintype.mem_piFinset.mpr hx⟩
  refine ⟨U,st,?_,?_,?_⟩
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,fun k => flags k (x k) (Fintype.mem_piFinset.mp hx k)⟩
  · intro H hH k
    exact fee k (H k) ((mem_filter.mp hH).2 k)
  exact releasedPrice (Nat.zero_le _) hi (targetOrigin w (Nat.zero_le _) hi) rel source dest
#print axioms FixedMarker.retired
#print axioms plainSources
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
