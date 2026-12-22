import Uniform2754LateWeightedReceipts

/-! The marker review uses the actual census moments. A chosen cell
needs its exact booked tick count in the checked endpoint list. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

open OrbitLimits.Suffix.AnyCut.Forest.Physical
open Link
namespace Billing
set_option maxHeartbeats 3000000

def target (k : Fin 3) (n j : ℕ) := cellWeight k (n-1) j

noncomputable def moments (k : Fin 3) (n j d : ℕ) :=
  if h : 0 < n ∧ j < 44 then total (grid n) (census k h.1 h.2) k n j d / 2 else 0

theorem Checked.booked {l : List High} (h : Checked High.valid l)
    (proj : Fin 3 → ℕ → ℕ → Fin 9 → Prop)
    (O : Fin 3 → ℕ → ℕ → Fin 9 → ℚ)
    (selected : ∀ k e j m, Link.Cell k e j m → proj k (e+1) j m →
      (⟨k,e+1,j,m.val+3,EndTable.endTicks k.val (e+1) j m.val⟩ : High) ∈ l)
    (ordered : ∀ k e j m, Link.Cell k e j m → ¬ proj k (e+1) j m →
      O k (e+1) j m ≤ (EndTable.endTicks k.val (e+1) j m.val : ℚ) / 2^20) :
    BookedCovers proj target moments O := by
  intro k e j m hc
  split
  · rename_i hp
    have hj : j < 44 := by unfold Link.Cell at hc; omega
    have hn := Nat.succ_pos e
    have eq : moments k (e+1) j = fun d =>
        total (grid (e+1)) (census k hn hj) k (e+1) j d / 2 := by
      funext d
      rw [moments,dif_pos ⟨hn,hj⟩]
    rw [eq]
    exact h.high_cell (selected k e j m hc hp) hn hj
  · exact ordered k e j m hc (by assumption)

#print axioms Checked.booked
end Billing
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
