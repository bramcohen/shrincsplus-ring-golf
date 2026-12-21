import Uniform2754OrderedDormant
import Uniform2754OrderedMarkerPoint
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

section
open Reentry.Partial.Ordered
variable {D E : Finset Seed} {P : ℚ} {start lag date rad time : ℕ}

def releaseRate (lag start date rad : ℕ) : ℚ := (units lag start date rad : ℚ)/2048

theorem rateAtUse (past : start ≤ time) (old : 10 ≤ time-date + Reentry.Partial.Ordered.tag rad) :
    siteRate (time-date) ≤ releaseRate lag start date rad := by
  have small : Reentry.Partial.Ordered.tag rad ≤ 2 := min_le_right _ _
  have d : minimumAge 4 ≤ time-date := by change 8 ≤ _;omega
  refine (firstBound d le_rfl le_rfl).trans ?_
  rw [Reentry.Partial.firstCharge,if_neg (not_lt.mpr d),max_eq_left d,releaseRate]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Nat.cast_le.mpr
  unfold Reentry.Partial.Ordered.units
  split
  · rw [mul_comm,←pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [show 11-(time-date)=0 by omega,pow_zero]
  split
  · split <;> decide
  · decide

structure Recent (w : Contacts.Path) (D : Finset Seed) (start lag date rad : ℕ) (P : ℚ) : Prop where
  fromDate : date ≤ start
  before : start ≤ 32
  small : rad ≤ 4
  sparse : Sparse play blank D date P
  same : ∀ x∈D,∀ y∈D,(play x).site date=(play y).site date
  away : ∀ x∈D,start < date+10 → Released (play x) w date rad

namespace Recent
variable (u : Recent w D start lag date rad P)
include u

theorem shrink (sub : E ⊆ D) : Recent w E start lag date rad P :=
  ⟨u.fromDate,u.before,u.small,sparseMono _ u.sparse sub le_rfl,
    fun x hx y hy => u.same x (sub hx) y (sub hy),fun x hx => u.away x (sub hx)⟩

theorem low : 0 ≤ P * releaseRate lag start date rad :=
  mul_nonneg (sparseNonneg _ u.sparse) (by unfold releaseRate;positivity)

theorem demandAge {x : Seed} (hx : x∈D) (past : start ≤ time)
    (h : Reentry.Demand (play x) w time) : 10 ≤ time-date + Reentry.Partial.Ordered.tag rad := by
  have := u.fromDate
  rw [show time=date+(time-date) by omega] at h
  by_cases young : start < date+10
  case neg => omega
  have rel := u.away x hx young
  have b := u.small
  have far := ageDemand rel h
  have near := fun (l : rad ≤ 2) => ageNarrow rel l h
  unfold Reentry.Partial.Ordered.tag
  by_cases l : rad ≤ 2
  · obtain ⟨a,b⟩ := near l
    omega
  omega

theorem atUse (sub : E ⊆ D) (past : start ≤ time) (hi : time ≤ 44)
    (old : ∀ x∈E,10 ≤ time-date + Reentry.Partial.Ordered.tag rad)
    (eq : ∀ x∈E,∀ y∈E,(play x).site time=(play y).site time) :
    Sparse play blank E time (P * releaseRate lag start date rad) := by
  rcases E.eq_empty_or_nonempty with e|⟨x,m⟩
  · intro U q _
    have k : U=∅ := eq_empty_of_forall_notMem fun y j => notMem_empty _ (e ▸ q j)
    rw [k,card_empty,Nat.cast_zero,zero_mul]
    exact u.low
  have h := Reentry.Partial.pin u.sparse sub (u.fromDate.trans past) hi
    (fun y j => u.same y (sub j) x (sub m)) (fun y j => eq y j x m)
  apply sparseMono _ h (Subset.refl _)
  exact mul_le_mul_of_nonneg_left (rateAtUse past (old x m)) (sparseNonneg _ u.sparse)
#print axioms atUse
end Recent
end

section
open Reentry.Partial.Ordered
variable {D E : Finset Seed} {P : ℚ} {start lag date rad time : ℕ}

namespace Recent
variable (u : Recent w D start lag date rad P)
include u

theorem direct {r : Run} (past : start ≤ s) (stop : s+4 ≤ 36)
    (ok : r.valid) (use : r.toll=1)
    (real : ∀ x∈D, Models (play x) w s r) :
    ready w (s+4) D (.ordinary (Credit.done s r (P * releaseRate lag start date rad))) := by
  have act : r≠.dark := by rintro rfl;contradiction
  obtain ⟨_,_,_⟩ := Run.span ok act
  apply directReady ok act stop real
  refine u.atUse (Subset.refl _) (by omega) (by omega) ?_ ?_
  · exact fun x hx => u.demandAge hx (by omega) (Or.inl (Reentry.contact (real x hx) use).1)
  exact fun x hx y hy => (Reentry.contact (real x hx) use).2.trans
    (Reentry.contact (real y hy) use).2.symm

theorem ticket {v : Visit} (past : start ≤ s) (block : v.block=s)
    (real : ∀ x∈D,v.holds (play x) w) :
    ready w (s+4) D (.marked v (P * releaseRate lag start date rad)) := by
  refine ticketReady u.low block real ?_
  intro V r k lo hi sub group U inc same
  have early : v.date < 36 := v.early
  have atDate : start ≤ v.date := by unfold Visit.date;omega
  refine u.atUse (inc.trans sub) (by omega) (by omega) ?_ same
  intro x hx
  obtain ⟨z,a,b,c⟩ := (group x (inc hx)).hit
  have p := size_pos r
  by_cases young : start < date+10
  case neg => omega
  have rel := u.away x (sub (inc hx)) young
  have first := u.fromDate.trans atDate
  have mark : markAt (play x) w v.date r z := ⟨a,by omega,c⟩
  have lim := Reentry.Partial.Ordered.age mark hi rel (by omega) u.small
  omega
#print axioms direct
#print axioms ticket
end Recent
end

section
open Reentry.Partial.Ordered
variable {D E : Finset Seed} {P : ℚ} {start lag date rad time : ℕ}

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered (Demand8 Cold8)
namespace Recent
variable (u : Recent w D start lag date rad P)
include u

theorem aliasAge {x : Seed} (hx : x∈D) (past : start ≤ time)
    (h : AliasSite ((play x).site time) (w.site time)) : 10 ≤ time-date + Reentry.Partial.Ordered.tag rad := by
  have de := u.fromDate
  have sm := u.small
  by_cases young : start < date+10
  case neg => omega
  obtain ⟨d,e,_,a,b⟩ := u.away x hx young
  have z := physicalGap (unitTape (play x)) w date (time-date) () e
  rw [show time=date+(time-date) by omega] at h
  by_contra! bad
  unfold Reentry.Partial.Ordered.tag at bad
  by_cases one : rad≤1
  · obtain ⟨y,f,l,r,_⟩ := gapBound (m:=1) z (by omega) (by omega)
    have up := size_mono (show time-date ≤ 9 by omega)
    change _ ≤ 512 at up
    exact aliasSeparated h f (by omega) (by omega)
  by_cases two : rad≤2
  · obtain ⟨y,f,l,r,_⟩ := gapBound (m:=2) z (by omega) (by omega)
    have up := size_mono (show time-date ≤ 8 by omega)
    change _ ≤ 256 at up
    exact aliasSeparated h f (by omega) (by omega)
  obtain ⟨y,f,l,r,_⟩ := gapBound (m:=4) z (by omega) (by omega)
  have up := size_mono (show time-date ≤ 7 by omega)
  change _ ≤ 128 at up
  exact aliasSeparated h f (by omega) (by omega)

theorem terminalAge {a : Seed} (mem : a ∈ D)
    (hit : Demand8 w time ((play a).site time)) :
    start ≤ time ∧ time ≤ 44 ∧ 10 ≤ time-date + Reentry.Partial.Ordered.tag rad := by
  have de := u.fromDate
  have sm := u.before
  rcases hit with e|⟨lo,top,b,q⟩|⟨top,d,k,_,y,lo,up,q⟩
  · omega
  · refine ⟨by omega,top.le,u.aliasAge mem (by omega) ?_⟩
    rw [q]
    cases b <;> simp [AliasSite,Reentry.source,Geometry.same]
    omega
  simp only [Reentry.Partial.letter,Prod.mk.injEq] at q
  obtain ⟨rfl,h⟩ := q
  have := size_pos k
  have v : markAt (play a) w (36+d.val) k y := by
    refine ⟨lo,by omega,?_⟩
    change (Reentry.Partial.frame w (36+d.val)).atSite k
      ((play a).site (36+d.val+1+k)) (1024+y)
    rw [h]
    exact atTarget ..
  by_cases young : start < date+10
  case neg => omega
  have lim := Reentry.Partial.Ordered.age v (by omega) (u.away a mem young) (by omega) u.small
  omega

theorem terminal : finish w D .b (P * releaseRate lag start date rad) := by
  refine ⟨by intro h;contradiction,?_⟩
  intro h plain _ ok
  rcases plain with rfl|rfl
  · let U := D.filter fun r => ((play r).site 36=w.site 36 ↔ Status.pending.live=true)
    have sub : U ⊆ D := filter_subset _ _
    have cold : Cold8 play w U (P * releaseRate lag start date rad) := by
      refine ⟨u.low,fun a ha eq => Bool.false_ne_true ((mem_filter.mp ha).2.mp eq),?_⟩
      intro b y req V inc same
      rcases V.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
      · intro W hw _
        rw [subset_empty.mp hw,card_empty,Nat.cast_zero,zero_mul]
        exact u.low
      have e := u.terminalAge (sub (inc hx)) (by rw [same x hx];exact req)
      exact u.atUse (inc.trans sub) e.1 e.2.1 (fun _ _ => e.2.2)
        (fun a ha b hb => (same a ha).trans (same b hb).symm)
    exact ⟨_,cold.input le_rfl,le_rfl⟩
  exact False.elim (by have := ok.mp rfl;contradiction)
#print axioms terminal
end Recent
end

end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
