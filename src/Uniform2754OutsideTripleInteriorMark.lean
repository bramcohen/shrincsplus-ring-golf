import Uniform2754OutsideTripleInteriorPair
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
open Finset Contacts Batch Tensor
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

structure Mark (n : ℕ) where
  u : ℕ
  i : Fin n
  c : ℕ
  y : ℕ

variable {n : ℕ}

def valid (m : Mark n) := m.c ≤ 1 ∧ m.y ≤ 2^m.c ∧ m.u ≤ 27

def holds (k : Fin 3) (r : Ticket) (L : List (Mark n)) (a : Bucket n) :=
  ∀ m ∈ L, At k m.u r (m.c,m.y) (a m.i)

def cost (k : Fin 3) (r : Ticket) (L : List (Mark n)) (a : Bucket n) :=
  Masks.ind (serves k r (tag k ∘ a) ∧ holds k r L a)

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
