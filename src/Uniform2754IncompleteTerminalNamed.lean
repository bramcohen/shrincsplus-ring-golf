import Uniform2754IncompleteTerminalOrder
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
variable {m B j : ℕ} {u s : Finset (Fin n)}

abbrev Layout (s u : Finset (Fin n)) (m : ℕ) :=
  Σ J : Finset (Fin m), Orders s u J × (Σ _ : List Cover.Tile, Fin m → Role)

def layouts (B : ℕ) (bs : List Bool) (j m : ℕ) (s u : Finset (Fin n)) :
    Finset (Layout s u m) :=
  (univ.powersetCard (s ∩ u).card).sigma fun J =>
    (univ : Finset (Orders s u J)) ×ˢ
      (plans B j m).sigma (fun L => variants B bs j m L)

def Layout.bill (p : ℕ → ℚ≥0 × ℚ≥0) (z : Layout s u m) :=
  ∏ i, unitFee p (GuardTile.flags z.1 i) (z.2.2.2 i)

def factor (m r : ℕ) : ℚ := (r.factorial : ℚ) * (m-r).factorial

theorem layoutSum (p : ℕ → ℚ≥0 × ℚ≥0) (B : ℕ) (bs : List Bool) (j : ℕ)
    (s u : Finset (Fin n)) (eq : m = s.card) :
    ∑ z ∈ layouts B bs j m s u, Layout.bill p z =
      factor m (s ∩ u).card * repairSum p B bs j m (s ∩ u).card := by
  rw [layouts,sum_sigma,repairSum,mul_sum]
  apply sum_congr rfl
  intro J hJ
  rw [sum_product]
  simp only [Layout.bill,sum_sigma,sum_const,card_univ,nsmul_eq_mul,
    ordersCard eq (mem_powersetCard.mp hJ).2,Nat.cast_mul]
  unfold factor
  rw [←eq]

theorem layoutNN (p : ℕ → ℚ≥0 × ℚ≥0) (z : Layout s u m) : 0 ≤ Layout.bill p z := by
  unfold Layout.bill
  apply prod_nonneg
  intro i _
  unfold unitFee
  split <;> positivity

#print axioms layoutSum
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
