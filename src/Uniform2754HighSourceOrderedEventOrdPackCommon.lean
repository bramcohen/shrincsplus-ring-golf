import Uniform2754HighSourceOrderedEventOrdPackPooled

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed
variable (k : Fin 3) (b : Fin 11) (p : Phase) (S : Res) (m n : ℕ)

def den (b : Fin 11) := Fintype.card (WordIndex b) * 2048^4
def poolBase (b : Fin 11) (m n : ℕ) := Fintype.card (WordIndex b) * (den b)^(m+n)+1

theorem common :
    Uniform (rowData k b p S m n) m n (den b) (poolBase b m n) := by
  refine ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,?_⟩
  apply merged_cap _ _ _ (D := den b) (Nat.lt_succ_self _)
  · intro i
    simp only [Function.comp_apply,key,rowData,data,Nat.add_sub_of_le (rates_mono _ _ _ _ _ _ _ _)]
    exact rates_le k _ p S _ (weights_le b i) 4 ∅ true
  intro i
  simp only [Function.comp_apply,key,rowData,data,Nat.add_sub_of_le (rates_mono _ _ _ _ _ _ _ _)]
  exact rates_le k _ p S _ (weights_le b i) 4 ∅ false

def bulk (fee : Fin 4 → ℚ) (j : ℕ) :=
  pooled (rowData k b p (forcedMask p S) m n) m n (den b) (poolBase b m n)
    (Marker.single j) * multiplier p (fun _ => false) fee S / Fintype.card (WordIndex b)

theorem bulk_eq (h : 15 ≤ m+n) (fee : Fin 4 → ℚ) (j : ℕ) :
    bulk k b p S m n fee j = Marker.free k b p m n fee S j := by
  rw [←table_eq_free _ _ _ _ _ _ h]
  unfold table avg bulk
  rw [←sum_mul,sum_pooled _ _ _ _ _ (common k b p _ m n) h]

#print axioms bulk_eq
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
