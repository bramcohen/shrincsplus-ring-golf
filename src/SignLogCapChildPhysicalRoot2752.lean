import SignLogCapChildPhysicalRows2752

/-! See docs/reduction/SignLogCapChildPhysicalTree2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Wire (mkQuery query_word unpackWord)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
  (joinHeader joinWords joinValue tipWords tipValue halfValue payloadNat)
open Uniform2752.GiveUp.LogRows.Orders (TreeModel RootModel lowBits lowBits_val wire wire_injective width oldWidth)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.Shortage (Ans)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
variable {h : Height} {g : Hash} {t : MachineState} {i j k : Nat}

open Uniform2752.CapRowBounds (rowMod label120)

variable (a : Data h g t)

theorem Data.scoped (lo : 2 ≤ i) (hi : i < 2*h.count) :
    Scoped h g t i (a.rows i).region := by
  rw [a.rows_eq lo hi]
  exact (a.node i lo hi).inside

theorem Data.childSpecs (lo : 2 ≤ i) (near : i < 4) :
    (a.rows i).oldCap = oldWidth 0 ∧ (a.rows i).newCap = width 0 ∧
      (a.rows i).outDec = decodeLabel := by
  have := minLeaves h
  have inside : i < h.count := by omega
  rw [a.rows_eq lo (by omega),Data.node.eq_def a i lo (by omega),dif_pos inside]
  change a.old i = oldWidth 0 ∧ (childLayout h).cap i = width 0 ∧ decodeLabel = decodeLabel
  rw [Data.old,if_pos near,(childCaps (h := h) lo near).1]
  exact ⟨rfl,rfl,rfl⟩

theorem Data.rootDisjoint : Disjoint (a.rows 2).region (a.rows 3).region := by
  have := minLeaves h
  exact siblings (i := 1) a.pos (by decide)
    (a.scoped (i := 2) (by decide) (by omega)) (a.scoped (i := 3) (by decide) (by omega))

theorem Data.residue (lo : 2 ≤ i) (near : i < 4) (z : Ans) :
    ((a.rows i).outDec z).val % 2^120 % rowMod 0 = label120 (rowMod 0) z := by
  rw [(a.childSpecs lo near).2.2,decode_mod]
  rfl

def Data.root : RootModel Query RowLabel 0 where
  left := a.rows 2
  right := a.rows 3
  disjoint := a.rootDisjoint
  left_old := (a.childSpecs (i := 2) (by decide) (by decide)).1
  right_old := (a.childSpecs (i := 3) (by decide) (by decide)).1
  left_new := (a.childSpecs (i := 2) (by decide) (by decide)).2.1
  right_new := (a.childSpecs (i := 3) (by decide) (by decide)).2.1
  toLabel := Function.Embedding.refl _
  label_mod_left := a.residue (i := 2) (by decide) (by decide)
  label_mod_right := a.residue (i := 3) (by decide) (by decide)

theorem keepLabels (xs : Option (List RowLabel)) :
    xs = xs.map (List.map (Function.Embedding.refl RowLabel)) := by
  change xs = xs.map (List.map id)
  cases xs <;> simp

theorem Data.left :
    (a.rows 2).evalPhys g = (a.root.left.evalPhys g).map (List.map a.root.toLabel) :=
  keepLabels _

theorem Data.right :
    (a.rows 3).evalPhys g = (a.root.right.evalPhys g).map (List.map a.root.toLabel) :=
  keepLabels _

end
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
