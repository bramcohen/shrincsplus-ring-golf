import Uniform2754OrderedRecentDue
import Uniform2754OrderedCenterSeed
import Uniform2754OrderedOrdinarySeed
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

theorem Recent.returnAge {x : Seed} (o : Recent w D start lag date rad P)
    (hx : x∈D) (eq : (play x).site start=w.site start) :
    10 ≤ start-date + Reentry.Partial.Ordered.tag rad := by
  have de := o.fromDate
  have sm := o.small
  by_cases young : start < date+10
  case neg => omega
  obtain ⟨d,e,ne,a,b⟩ := o.away x hx young
  have z := physicalGap (unitTape (play x)) w date (start-date) () e
  change Geometry.gap d (start-date) (((play x).site (date+(start-date))).val -
      (w.site (date+(start-date))).val : ℤ) at z
  rw [Nat.add_sub_of_le de,eq,sub_self] at z
  have impossible (m : ℤ) (l : -m ≤ d) (r : d ≤ m)
      (bound : (m+1)*Geometry.size (start-date) ≤ 2049) : False := by
    obtain ⟨y,f,j,k,g,h⟩ := gapBound z l r
    rw [neg_mul] at j
    unfold Geometry.same at f
    rcases lt_or_gt_of_ne ne with v|v
    · have := h v
      omega
    have := g v
    omega
  by_contra! bad
  unfold Reentry.Partial.Ordered.tag at bad
  by_cases one : rad≤1
  · have up := size_mono (show start-date ≤ 9 by omega)
    change _ ≤ 512 at up
    exact impossible 1 (by omega) (by omega) (by omega)
  by_cases two : rad≤2
  · have up := size_mono (show start-date ≤ 8 by omega)
    change _ ≤ 256 at up
    exact impossible 2 (by omega) (by omega) (by omega)
  have up := size_mono (show start-date ≤ 7 by omega)
  change _ ≤ 128 at up
  exact impossible 4 (by omega) (by omega) (by omega)

variable {ρ : Fin n → Lane → ℚ} {H : Fin n → Bool} {j : Tagged n} {i : Fin n}

theorem activeSeed (dates : calendar s bs) (before : s<36)
    (ok : admittedForm bs g q f M H j) (hot : H i=true)
    {a : Seed} (hx : a ∈ restricted B g bs S j t i) :
    (play a).site s = (goal B t).site s :=
  (Reentry.sameCenter _ _ _ 0).mp (((inRows hx).2.1.initial dates before).mp ((ok.2.2.2 i).mpr hot))

theorem Recent.pay (o : Recent (goal B t) (S i) s lag date rad P)
    (first : 1 ≤ s) (dates : calendar s bs) (before : s<36)
    (ok : admittedForm bs g q f M H j)
    (one : (restricted B g bs S j t i).Nonempty)
    (high : ∀ l,(if l=.none then ((S i).card:ℚ) else P*releaseRate lag s date rad) ≤ ρ i l) :
    due ρ g bs j (goal B t) (restricted B g bs S j t) i := by
  cases hot : H i with
  | false => exact o.dueAt first dates ok one hot high
  | true =>
    have fix (x) (hx : x∈restricted B g bs S j t i) := activeSeed dates before ok hot hx
    have entry : ready (goal B t) s (restricted B g bs S j t i)
        (.ordinary (.center (P*releaseRate lag s date rad))) := by
      intro U sub
      have small : U ⊆ S i := sub.trans (filter_subset _ _)
      refine ⟨o.atUse small le_rfl (by omega) ?_ ?_,fun x hx => fix x (sub hx)⟩
      · exact fun x hx => o.returnAge (small hx) (fix x (sub hx))
      exact fun x hx y hy => (fix x (sub hx)).trans (fix y (sub hy)).symm
    exact centerDue dates ok (entered dates before ok one entry hot.symm)
      ((ok.2.2.2 i).mpr hot) (by simpa using high .centered)

theorem unpinned (dates : calendar s bs) (before : s<36) (ok : admittedForm bs g q f M H j)
    (one : (restricted B g bs S j t i).Nonempty)
    (unused : ((S i).card:ℚ) ≤ ρ i .none) (used : ∀ l,l≠.none → 2^46 ≤ ρ i l) :
    due ρ g bs j (goal B t) (restricted B g bs S j t) i := by
  cases hot : H i with
  | false => exact freshSeed dates before ok one hot unused used
  | true =>
    have fix (x) (hx : x∈restricted B g bs S j t i) := activeSeed dates before ok hot hx
    have entry : ready (goal B t) s (restricted B g bs S j t i) (.ordinary (.center (2^46))) := by
      simpa using bookCenter (r:=0) (show s≤44 by omega) (by decide) fix
    exact centerDue dates ok (entered dates before ok one entry hot.symm)
      ((ok.2.2.2 i).mpr hot) (used _ (by decide))
#print axioms Recent.pay
#print axioms unpinned
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
