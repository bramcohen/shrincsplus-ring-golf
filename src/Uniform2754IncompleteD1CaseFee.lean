import Uniform2754IncompleteD1RouteBound
import Uniform2754IncompleteD1Rebate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

open LateCount.Full.Alive LateCount.Full.Alive.Prefix Layout
variable {q : ℕ} {j : Fin 44}

def lastDates (k : Fin 3) (a : RouteCase q j) :=
  LateCount.Full.Alive.Prefix.observed k (dummy a.1) (fun i => dummy (a.2.1 i)) a.2.2 (j.val+1)

def releasedMass (k : Fin 3) (a : RouteCase q j) (paid : Fin q → Bool) :=
  caseMass k j a * ∏ i, extras k j.val (dummy a.1) (fun z => dummy (a.2.1 z))
    (lastDates k a) paid i

def releasedCounts (k : Fin 3) (a : RouteCase q j) (paid : Fin q → Bool) :=
  Layout.counts univ (fun i => baseLane j.val (lastDates k a i) (paid i))

theorem releasedSize (k : Fin 3) (a : RouteCase q j) (paid : Fin q → Bool) :
    countSize (releasedCounts k a paid) = q := by
  rw [releasedCounts,tierSize _ _ (fun _ => baseLaneTier _ _ _),card_univ,Fintype.card_fin]

theorem releasedNN (k : Fin 3) (a : RouteCase q j) (paid : Fin q → Bool) :
    0 ≤ releasedMass k a paid := by
  apply mul_nonneg (caseNonneg _ _ _)
  exact prod_nonneg fun i _ => zero_le_one.trans (releaseLarge _ _ _ _ _)

theorem caseFee (k : Fin 3) (a : RouteCase q j) (paid : Fin q → Bool) (d : ℕ) :
    caseMass k j a * (caseProfile k j a).vector d ≤
      releasedMass k a paid * (releasedCounts k a paid).vector d := by
  unfold caseProfile routeProfile releasedMass
  rw [←vectorEq _ (routeTier k j a.2.2 a.1 a.2.1),mul_assoc (caseMass k j a)]
  exact mul_le_mul_of_nonneg_left (decodedRelease k j.val (dummy a.1)
    (fun i => dummy (a.2.1 i)) (lastDates k a) paid d) (caseNonneg _ _ _)

def recent (k : Fin 3) (a : RouteCase q j) := recentSet j.val (lastDates k a)

theorem caseSummary (k : Fin 3) (a : RouteCase q j) (paid : Finset (Fin q))
    (sub : paid ⊆ recent k a) (d : ℕ) :
    caseMass k j a * (caseProfile k j a).vector d ≤
      releasedMass k a (fun i => decide (i ∈ paid)) *
        (summary q (recent k a).card paid.card).vector d := by
  have h := caseFee k a (fun i => decide (i ∈ paid)) d
  rw [releasedCounts,baseSummary _ _ _ sub] at h
  exact h

#print axioms caseSummary
#print axioms releasedSize
#print axioms caseFee
section

variable {i : Fin 28} {k : Fin 3} {n : ℕ}

theorem summarySize (q c h : ℕ) (hc : c ≤ q) (hh : h ≤ c) :
    countSize (summary q c h) = q := by
  simp only [countSize,summary]
  omega

/-- Grouping by two counts leaves a single mass inequality per group. -/
structure ReleaseTable (i : Fin 28) (j : Fin 44) (k : Fin 3) (n : ℕ) where
  width : ℕ
  scale : ℚ
  positive : 0 < scale
  weight : Fin n → ℕ
  count : Fin n → ℕ
  high : Fin n → ℕ
  countBound : ∀ b, count b ≤ i.val+1
  highBound : ∀ b, high b ≤ count b
  group : RouteCase (i.val+1) j → Fin n
  rebate : RouteCase (i.val+1) j → Finset (Fin (i.val+1))
  sub : ∀ a, rebate a ⊆ recent k a
  counted : ∀ a, (recent k a).card = count (group a)
  rebated : ∀ a, (rebate a).card = high (group a)
  room : (1 + ∑ b, weight b) * 9^(i.val+1) < 2^width
  mass : ∀ b, (∑ a ∈ univ.filter (fun a => group a = b),
    releasedMass k a (fun z => decide (z ∈ rebate a))) * scale ≤ (weight b : ℚ)

def ReleaseTable.table (T : ReleaseTable i j k n) : RouteTable i j k n where
  width := T.width
  scale := T.scale
  positive := T.positive
  weight := T.weight
  profile b := summary (i.val+1) (T.count b) (T.high b)
  group := T.group
  charge a := releasedMass k a (fun z => decide (z ∈ T.rebate a))
  nonneg a := releasedNN _ _ _
  size b := (summarySize _ _ _ (T.countBound b) (T.highBound b)).le
  room := T.room
  mass := T.mass
  fees := by
    intro d _ a
    have h := caseSummary k a (T.rebate a) (T.sub a) d
    rw [T.counted a,T.rebated a] at h
    exact h

#print axioms ReleaseTable.table
end
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
