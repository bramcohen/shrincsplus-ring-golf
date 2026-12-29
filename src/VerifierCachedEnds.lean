import VerifierReference2752

/-! Save each computed endpoint before evaluating the next absorbing
digit. The table is local to one layer. -/
namespace Alias29.U2752.Verifier.Reference.Cached
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.Digest (Accepted good)
open Uniform2752.CountScreen hiding row
open Descriptors (profileIndex)
open Keygen.RootPackets (Pair)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1400000

open PairWrite (Node Ends)
abbrev Entries := List (Nat × Node)

/-- Consecutive inserts override earlier entries. Keep the original
function outside the stored indices as well. -/
def view (f : Ends) : Entries → Ends
  | [] => f
  | (j,x) :: xs => Absorb.put (view f xs) j x

theorem tabulate (f : Ends) (is : List Nat) : view f (is.map fun i => (i, f i)) = f := by
  induction is with
  | nil => rfl
  | cons j js ih =>
    rw [List.map_cons, view, ih]
    funext i
    by_cases e : i = j <;> simp [Absorb.put, e]

variable {k : Fin 4}

def save (h : Hash) (a : Accepted) (w : Wire.Sig2752 k)
    (l : Fin 4) (v : Draw.Entry l.val) (f : Ends) (xs : Entries) (i : Fin 9) : Entries :=
  let j := Absorb.index l i.val
  (j,PairsEnd.append h a w l v i (view f xs) j) :: xs

theorem save_eq (h : Hash) (a : Accepted) (w : Wire.Sig2752 k)
    (l : Fin 4) (v : Draw.Entry l.val) (f : Ends) (xs : Entries) (is : List (Fin 9)) :
    view f (is.foldl (save h a w l v f) xs) =
      is.foldl (fun ys i => PairsEnd.append h a w l v i ys) (view f xs) := by
  induction is generalizing xs with
  | nil => rfl
  | cons i is ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    have e : view f (save h a w l v f xs i) = PairsEnd.append h a w l v i (view f xs) := by
      simp only [save, view, PairsEnd.append, Absorb.put, if_true]
    rw [e]

def table (h : Hash) (a : Accepted) (w : Wire.Sig2752 k)
    (l : Fin 4) (v : Draw.Entry l.val) : Entries :=
  let f := FirstPlain.endpoints h a w l v
  let base := (List.range (layer l.val).plain).map fun i => (i, f i)
  (List.finRange 9).foldl (save h a w l v f) base

theorem table_eq (h : Hash) (a : Accepted) (w : Wire.Sig2752 k)
    (l : Fin 4) (v : Draw.Entry l.val) :
    view (FirstPlain.endpoints h a w l v) (table h a w l v) = PairsEnd.endpoints h a w l v := by
  simp only [table, save_eq, tabulate]
  rfl

def packet (h : Hash) (a : Accepted) (w : Wire.Sig2752 (profileIndex a))
    (l : Fin 4) (v : Draw.Entry l.val) : Leaf.Packet :=
  let xs := table h a w l v
  let ys := view (FirstPlain.endpoints h a w l v) xs
  ⟨l,DrawEntry.tree a l,DrawEntry.leaf a l,w.leafNonce l,
    ys (Leaf.first l),ys (Leaf.first l+1),ys (Leaf.first l+2)⟩

theorem packet_eq (h : Hash) (a : Accepted) (w : Wire.Sig2752 (profileIndex a))
    (l : Fin 4) (v : Draw.Entry l.val) :
    packet h a w l v = LayerBudget.packet h a w l v := by
  simp only [packet, table_eq]
  rfl

end Alias29.U2752.Verifier.Reference.Cached
