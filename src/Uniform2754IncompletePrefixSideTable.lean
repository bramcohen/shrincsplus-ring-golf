import Uniform2754IncompletePrefixSideChoice
import Uniform2754IncompletePrefixAreaSideTable
import Uniform2754IncompletePrefixPaidReduced
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem

def SideForest (A : Row t) (q L c : ℕ) (m : ℕ) :=
  ((∃ b, (Forest.group q t L c b).Nonempty) →
    Layout.SideChoice m q L (Secondary.height t L) c (A.primary L c)) ∧
  ∃ level : Fin (A.forest L c).length → ℕ,
    (∀ b, 1 ≤ b → b ≤ Secondary.height t L →
      (Forest.group q t L c b).Nonempty → ∃ i, level i = b) ∧
    ∀ i, let v := (A.forest L c).get i;
      ∀ r ≤ q, Required v r →
        (0 < r → labelPrice A.roots r 0 = 0) ∧
        markerBill A.roots q t L c (level i) r ≤ (v.marks r : ℚ)

def SideArea (A : Row t) (m q L h : ℕ) :=
  (t+11+h < 46 → ResidualCheck q (t+11) h ((L:ℤ)*size h).toNat) ∧
    ∃ v : Tilt q t h L, ∀ r ≤ q, Required (A.tilt L) r →
      (0 < r → labelPrice A.roots r 0 = 0) ∧
      ∃ x : ℚ, 0 < x ∧
        Layout.areaScale (L:=L) v A.roots r (A.tiltPrice L) x *
          Layout.unitTotal m q L (A.tiltPrice L)
            (Layout.areaBonus (L:=L) v A.roots r (A.tiltPrice L) x) ≤
          (A.area L : ℚ) * ((A.tilt L).marks r : ℚ) * x^r

structure SideTable (A : Row t) (m q L : ℕ) : Prop where
  explicit : A.explicitForest L = true → ∀ c, 2 ≤ c → c ≤ q → SideForest A q L c m
  area : A.explicitForest L = false → SideArea A m q L (Secondary.height t L)

theorem SideTable.cover {A : Row (j.val+1)} {m : ℕ} (fee : SideTable A m q L)
    (small : m ≤ Layout.minAge k (j.val+1)) :
    ∃ S, Layout.Covers j k L q S ∧ PriceTable A q L S := by
  cases branch : A.explicitForest L with
  | true =>
    refine ⟨_,Layout.pairedCover j k L q small,⟨?_,fun e => by simp [branch] at e⟩⟩
    intro e c lo hi
    obtain ⟨choice,markers⟩ := fee.explicit e c lo hi
    exact ⟨fun nonempty => (choice nonempty).invoice,markers⟩
  | false =>
    refine ⟨_,Layout.reducedCover j k L q small,⟨fun e => by simp [branch] at e,?_⟩⟩
    intro e
    obtain ⟨check,v,terms⟩ := fee.area e
    exact areaSideTable m q L _ A check v terms

#print axioms SideTable.cover

theorem paidOfSides {D : GapData}
    (data : ∀ j : Fin 44, inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
      SuffixChecks (D j k i) (i.val+1))
    (stored : ∀ j : Fin 44, inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
      Layout.Stored j k (Nat.succ_pos i.val) (D j k i).moment)
    (fees : ∀ j : Fin 44, inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
      ∀ s ∈ range (gapLimit (i.val+1) (j.val+1+11)),
        ∃ m ≤ Layout.minAge k (j.val+1), SideTable (D j k i) m (i.val+1) (s+1)) : Paid D := by
  apply paidOfTables data stored
  intro j hj k i lo s hs
  obtain ⟨m,hm,tab⟩ := fees j hj k i lo s hs
  exact tab.cover hm

#print axioms paidOfSides
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
