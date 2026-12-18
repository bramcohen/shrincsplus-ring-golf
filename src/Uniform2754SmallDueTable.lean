import Uniform2754SmallDueTerminal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty
open Finset Contacts Paths History2754Arrival
open Partial.Flex.Wide.History2754 Partial.Flex.Wide.History2754.Witness
open Partial.Flex.Wide.History2754.Witness.Discount
open Ordinary2754.Triple.Seam.PhysicalSum.Bands
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] [DecidableEq H]
variable {q u k : ℕ} {d : Fin 4} {C : RowCost (Fin q)} {g : Fin q → Status} {w : Window}

abbrev Menu := Bool → Bool → Window → ℕ → ℕ → ℚ

def quote (u q : ℕ) (D : Menu) (i first : Bool) (w : Window) (e l : ℕ) :=
  if w.k+w.x+e+l ≤ q then max 0 (D i first w e l) else 0

def table (u q : ℕ) (D : Menu) (i first : Bool) (w : Window) :=
  row q (capBase w u 7 q) (capCode w u 7 q) (den u 7) (quote u q D i first w)

def Supports (u k : ℕ) (d : Fin 4) (C : RowCost (Fin q)) (i first : Bool)
    (g : Fin q → Status) (w : Window) (D : Menu) :=
  ∀ p, weight g u 7 p ≠ 0 → terminalPanel u k d C i first g p ≤
    D i first w (load p false) (load p true)

theorem viaTable (hu : Width u) (fit : FullFits 7 g w) {i first : Bool} {D : Menu}
    (h : Supports u k d C i first g w D) :
    ask u k d C i first g ≤ table u q D i first w := by
  have c := capacity fit hu (by decide)
  simp only [Fintype.card_fin] at c
  obtain ⟨a,m,ρ,v,s,z⟩ := c
  refine (splitPanel ..).trans ?_
  unfold table
  rw [←z,rowEq q _ _ _ ρ m s]
  apply sum_le_sum
  intro p _
  have y := priceTicks ρ _ a g u 7 v p
  have nn : 0 ≤ weight g u 7 p := prod_nonneg fun _ _ => rateNonneg ..
  have pos : 0 ≤ quote u q D i first w (load p false) (load p true) := by
    unfold quote;split
    · exact le_max_left ..
    exact le_rfl
  by_cases r : weight g u 7 p=0
  · rw [r,zero_mul];exact mul_nonneg (nn.trans y) pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_right y pos)
  apply mul_le_mul_of_nonneg_left _ nn
  rw [quote,if_pos (liveLoad fit r)]
  exact (h p r).trans (le_max_right ..)
#print axioms viaTable
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty
