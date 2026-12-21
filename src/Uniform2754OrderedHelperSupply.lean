import Uniform2754OrderedHelperPhase
import Uniform2754OrderedCarrierFees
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

structure Supplied (w : Contacts.Path) (s G d : ℕ) {X : Type} (p : X → Contacts.Path)
    (T : Finset X) (accept : Bool → Prop) (charge : Lane → ℚ) : Prop where
  realize : ∃ date U, (U : Finset Seed).Nonempty ∧ stable U ∧ Release (w.site 0) 0 s date p T U ∧
    (∀ x∈U,accept (live (play x) (shiftGoal w) s)) ∧
    ∀ hot,accept hot → allowance (shiftGoal w) U s hot (fun l => charge l * U.card) G d

def usedRate (r : ℚ) (l : Lane) : ℚ := if l=.none then 1 else r

theorem HelperSource.provide (h : HelperSource w s lag date rad k A) (one : A.Nonempty)
    (first : 1 ≤ s) (accept : Bool → Prop)
    (permit : ∀ U, Recent (shiftGoal w) U s lag date rad U.card →
      ∀ x∈U,accept (live (play x) (shiftGoal w) s)) :
    Supplied w s G d (routeOf k) A accept (usedRate (releaseRate lag s date rad)) := by
  obtain ⟨U,st,r,e,nonempty⟩ := h.populate one
  refine ⟨⟨date,U,nonempty,st,r,permit U e,?_⟩⟩
  intro hot _
  refine allowance.recent lag date rad U.card e first ?_
  intro l
  unfold usedRate
  split <;> simp [mul_comm]

theorem providePending (e : Slice k A w j P .pending)
    (lo : 27 ≤ j+1) (hi : j+1+lag ≤ 32) (y : Site)
    (one : (fromSite k A y).Nonempty) :
    Supplied w (j+1+lag) G d (routeOf k) (fromSite k A y) (fun _ => True) (usedRate (1/2048)) := by
  have eq : releaseRate lag (j+1+lag) 0 1=1/2048 := (pendingRate lo).symm
  rw [←eq]
  exact (pendingHelper e lo hi y).provide one (by omega) _ (fun _ _ _ _ => trivial)

theorem provideReleased {a₀ l : ℕ} {paid : Bool}
    (e : Slice k A w j P (.released a₀ l rad paid)) (one : A.Nonempty) (hi : j+1+lag ≤ 32) :
    Supplied w (j+1+lag) G d (routeOf k) A (fun _ => True)
      (usedRate (releaseRate lag (j+1+lag) (4*a₀+l+1) rad)) :=
  (releasedHelper e hi).provide one (by omega) _ (fun _ _ _ _ => trivial)

theorem provideLeft (e : Slice k A w j P .centered) (early : i < lag)
    (short : lag ≤ 3) (hi : j+1+lag ≤ 32)
    (one : (phase k A w (j+1) lag i).Nonempty) :
    Supplied w (j+1+lag) G d (routeOf k) (phase k A w (j+1) lag i)
      (fun b => b=false) (usedRate (2/2048)) := by
  rw [←phaseRate (i:=i) (j:=j) short]
  refine (phaseLeft e early hi).provide one (by omega) _ ?_
  intro U recent x hx
  apply Bool.eq_false_iff.mpr
  intro on
  have eq := (Reentry.sameCenter _ _ _ 0).mp on
  have delay := recent.returnAge hx eq
  change 10 ≤ _ + 0 at delay
  omega

theorem provideStayed (e : Slice k A w j P .centered) (hi : j+1+lag ≤ 32)
    (charge : Lane → ℚ) (on : 1 ≤ charge .centered) :
    Supplied w (j+1+lag) G d (routeOf k) (phase k A w (j+1) lag lag)
      (fun b => b=true) charge := by
  obtain ⟨U,st,r,base,count⟩ := phaseStayed e hi
  have nonempty : U.Nonempty := card_pos.mp (by
    have pos : (0:ℚ)<U.card := by rw [count];positivity
    exact_mod_cast pos)
  refine ⟨⟨_,U,nonempty,st,r,fun x hx => (Reentry.sameCenter _ _ _ 0).mpr (base x hx),?_⟩⟩
  intro hot accept
  refine allowance.liveNow base accept ?_
  rw [count]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right on (show (0:ℚ) ≤ 2^46 by positivity)
#print axioms providePending
#print axioms provideReleased
#print axioms provideLeft
#print axioms provideStayed
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
