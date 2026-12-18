import Uniform2754OrdinaryHistoryProbeRow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


variable (k : Fin 3) (r : Ticket) (D : Finset Atom)
def noRankHit (p : Path) (b : Fin 11) (z : Fin (radix b.val)) :=
  ∀ i : Fin 4, let t := 4*b.val+i.val
    safeTurn k r D t (p.site t) (p.dir t) (digitAt _ z t)

def clearPath (p : Path) (u : Vector11) :=
  ∀ t < 44,safeTurn k r D t (p.site t) (p.dir t) (Paths.ordinary u t)

theorem wordSlots (p : Path) (u : Vector11) :
    clearPath k r D p u ↔ ∀ b,noRankHit k r D p b (u b) := by
  constructor
  · intro h b i
    have f := h (4*b.val+i.val) (by omega)
    rw [ordinaryAt u _ b (by omega)] at f
    exact f
  intro h t ht
  let b : Fin 11 := ⟨t/4,by omega⟩
  let i : Fin 4 := ⟨t%4,by omega⟩
  have e := h b i
  dsimp only at e
  rw [show 4*b.val+i.val=t by dsimp [b,i];omega] at e
  rw [ordinaryAt u t b rfl]
  exact e

def clearRate (p : Path) (b : Fin 11) :=
  avg fun z => Masks.ind (noRankHit k r D p b z)

theorem clearProduct (p : Path) :
    avg (fun u => Masks.ind (clearPath k r D p u)) =
    ∏ b,clearRate k r D p b := by
  simp_rw [wordSlots,Masks.allProduct]
  unfold clearRate avg
  rw [prod_div_distrib,Fintype.prod_sum (fun b z => Masks.ind (noRankHit k r D p b z))]
  simp only [Vector11,Fintype.card_pi,Nat.cast_prod]

#print axioms clearProduct
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
