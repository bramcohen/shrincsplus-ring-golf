import Uniform2754HighSourceOrderedEventOrdIntegerVector
import Uniform2754HighSourceOrderedEventOrdIntegerMultiplier
import Uniform2754HighSourceOrderedEventOrdPackWindow

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers
open Marker
variable {D E : ℕ} (a : Miss D) (rs : List (Days4 D)) (p : Phase)
  (t R : ℕ) (words : Raw.Words) (c : ℕ) (s : Res → Sides E) (z : ℕ → ℕ) (Z B : ℕ)

def input (S : Res) : Input where
  base := B
  x := scaled a rs (filterDays S p)
  plus := fun j => (s S).upper (words c S / R^j % R)
  minus := fun j => (s S).lower (words c S / R^j % R)
  tail := z
  dx := denom D rs.length
  dy := t*E
  dz := Z

theorem input_exact (h : 0 < D) (fee : Fin 4 → ℚ) (q m : ℕ)
    (hs : ∀ S, (s S).value = factor p fee q m c S)
    (hp : ∀ S, let A := input a rs p t R words c s z Z B S; A.cap rs.length 16 A.plus)
    (hn : ∀ S, let A := input a rs p t R words c s z Z B S; A.cap rs.length 16 A.minus) :
    Exact (block a rs h) p (Raw.rounded p fee q m t R words)
      (fun i => (z i : ℚ) / Z) (input a rs p t R words c s z Z B) c := by
  refine ⟨?_,?_,?_,?_,fun _ _ _ => rfl⟩
  · simpa only [block,List.length_map] using hp
  · simpa only [block,List.length_map] using hn
  · intro S i _
    exact (scaled_eq a rs h _ i).symm
  intro S j _
  rw [rounded_eq,←hs,Sides.envelope,Input.b,input]
  simp only [Nat.cast_mul]

#print axioms input_exact
end Packed.Markers
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
