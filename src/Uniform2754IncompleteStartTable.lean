import Uniform2754IncompleteStartChoice
import Uniform2754IncompleteForestChecked
import Uniform2754IncompleteSuffixCertified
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

structure StartTable (A : Row t) (m q L : ℕ) : Prop where
  explicit : A.explicitForest L = true → ∀ c, 2 ≤ c → c ≤ q →
    ((∃ b, (Forest.group q t L c b).Nonempty) →
      Layout.StartChoice m q L (Secondary.height t L) c (A.primary L c)) ∧
    (A.forest L c).length = Secondary.height t L ∧
    ∀ i : Fin (A.forest L c).length, MarkerChecks q t L c (i.val+1) ((A.forest L c).get i)
  area : A.explicitForest L = false → ExactArea A m q L (Secondary.height t L)

theorem StartTable.invoices {A : Row (j.val+1)} {m : ℕ} (tab : StartTable A m q L)
    (roots : A.roots = Terminal.grid) (hq : q ≤ 28) (small : m ≤ Layout.minAge k (j.val+1)) :
    InvoiceChecks (j:=j) A k q L where
  explicit e c lo hi := by
    obtain ⟨choice,len,checks⟩ := tab.explicit e c lo hi
    have forest : ForestTable A q L c (Layout.pairedCoverSet m q L) := by
      refine ⟨fun nonempty => (choice nonempty).invoice,fun i => i.val+1,?_,?_⟩
      · intro b low high _
        exact ⟨⟨b-1,by omega⟩,by simp [Nat.sub_add_cancel low]⟩
      intro i v r bound req
      have top : Secondary.height (j.val+1) L ≤ 10 :=
        (min_le_right _ _).trans (Nat.sub_le _ _)
      have hb : i.val+1 ≤ 10 := (Nat.succ_le_of_lt i.isLt).trans (len.le.trans top)
      rw [roots]
      exact ⟨requiredZero req,markerPrice hb hq (checks i) bound req⟩
    exact forest.invoice (Layout.pairedCover j k _ _ small)
  area e := (tab.area e).invoice small

theorem paidOfStarts {D : GapData}
    (grid : ∀ j : Fin 44, inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
      (D j k i).roots = Terminal.grid ∧ (D j k i).rho = Terminal.repairPrice)
    (stored : ∀ j : Fin 44, inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
      Layout.Stored j k (Nat.succ_pos i.val) (D j k i).moment)
    (fees : ∀ j : Fin 44, inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
      ∀ s ∈ range (gapLimit (i.val+1) (j.val+1+11)),
        ∃ m ≤ Layout.minAge k (j.val+1), StartTable (D j k i) m (i.val+1) (s+1)) : Paid D := by
  refine paidOfInvoices ?_ stored ?_
  · intro j hj k i lo
    obtain ⟨roots,rho⟩ := grid j hj k i lo
    exact referenceSuffix _ roots rho lo i.isLt
  intro j hj k i lo s hs
  obtain ⟨m,hm,tab⟩ := fees j hj k i lo s hs
  exact tab.invoices (grid j hj k i lo).1 i.isLt hm

#print axioms paidOfStarts
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
