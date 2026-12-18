import Alias29PartialCell
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
open Contacts Finset Paired Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
variable {H : Type} [Fintype H] [DecidableEq H]

/-- Exit at the true partial word. Only the four local changes are needed. -/
def exitAt (u : ℕ) (b : Fin 11) (d : Fin 4) (V : Amount H)
    (x : Bits 4) : Cut.Bill H := fun i g =>
  max 0 (∑ m ∈ Partial.missing d,
    jointSum g u b.val (stencil b.val x) (due i d m) defer
      (afterCost b m V g) / (radix b.val:ℚ)^Fintype.card H)

def roll (u : ℕ) (b : Fin 11) (Y : Bits 4 → Cut.Bill H) : ℕ → Paired.Local H
  | 0 => fun i _ g => avg fun f => Y f i g
  | a+1 => fun i j g => avg fun f =>
      Paired.linear u (b.val-(a+1)) f defer (roll u b Y a) i j g

def earlyRows (u : ℕ) (b : Fin 11) (Y : Bits 4 → Cut.Bill H) : Quotes H :=
  fun c => roll u b Y (b.val-c)

theorem table (u : ℕ) (b : Fin 11) (Y : Bits 4 → Cut.Bill H) :
    Cut.Table u b.val (fun x => Y (x.1 b)) (earlyRows u b Y) where
  fresh := by
    intro i l x f
    have ne : b ≠ i := fun h => by subst i; omega
    simp only [Function.update_of_ne ne]
  exit := by
    intro i j g _
    rw [swapMean b,earlyRows,Nat.sub_self,roll]
    simp only [Function.update_self,avgConst,le_refl]
  step := by
    intro c h i j g _
    rw [earlyRows,earlyRows,show b.val-c=b.val-(c+1)+1 by omega,roll,
      show b.val-(b.val-(c+1)+1)=c by omega]

def raw (u : ℕ) (b : Fin 11) (d : Fin 4) (V : Amount H) :=
  Paired.normalized u false (earlyRows u b (exitAt u b d V))

theorem replay (k : Fin 3) (n : ℕ) (b : Fin 11) (d : Fin 4)
    (V : Amount (Fin n)) (nn : ∀ g r,0 ≤ V g r)
    (next : ∀ z : Core k, Bridge (routeOf k) Prod.fst (routeOf k z) b defer
      (suffixMean n b d (routeOf k z)) V) :
    occurrenceCost (deepAt (4*b.val+d.val)) k n ≤ Load.unitCap k * raw (Event.width k) b d V := by
  refine cell k n b d (V:=fun _ => V) (fun _ => nn) next ?_
    (table (Event.width k) b (exitAt (Event.width k) b d V))
  intro z bit i g _
  simp only [offerBill,partialCost,exitAt,corrected,le_refl]

#print axioms replay
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
