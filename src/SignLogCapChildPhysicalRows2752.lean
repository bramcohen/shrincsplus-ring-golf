import SignLogCapChildPhysicalBuild2752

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

variable (a : Data h g t)

theorem Data.atJoin (lo : 2 ≤ i) (hi : i < h.count) :
    JoinAt h g (t.getMem 4320) a.rows g i := by
  unfold JoinAt
  rw [a.rows_eq lo (by omega),a.rows_eq (i := 2*i) (by omega) (by omega),
    a.rows_eq (i := 2*i+1) (by omega) (by omega)]
  rw [Data.node.eq_def a i lo (by omega), dif_pos hi]
  let l := a.node (2*i) (by omega) (by omega)
  let r := a.node (2*i+1) (by omega) (by omega)
  exact ⟨_,a.fits i,siblings a.pos (by omega) l.inside r.inside,joinEmbed h t i,
    skipParent a.pos lo hi l.inside r.inside,decodeLabel,decode_low,rfl,fun _ => rfl⟩

theorem Data.atLeaf (lo : h.count ≤ i) (hi : i < 2*h.count) :
    a.rows i = TreeModel.singleTip ((childLayout h).cap i) (tipEmbed a.tips lo hi)
      decodeLabel decode_low := by
  have := minLeaves h
  rw [a.rows_eq (by omega) hi,Data.node.eq_def a i (by omega) hi,dif_neg (Nat.not_lt.mpr lo)]
  rfl

theorem Data.rowModel : RowModel h g t (t.getMem 4320) a.rows g := by
  refine ⟨fun _ lo hi => a.atJoin lo hi,?_,?_⟩
  · intro i lo hi
    rw [a.atLeaf lo hi]
    exact le_rfl
  · intro i lo hi xs eq n live
    rw [a.atLeaf lo hi] at eq
    let values := fun k : Fin ((childLayout h).cap i) => decodeLabel (g (tipEmbed a.tips lo hi k))
    change (if (List.ofFn values).Nodup then some (List.ofFn values) else none) = some xs at eq
    split at eq
    · have e := Option.some.inj eq
      subst xs
      rw [List.getElem_ofFn]
      rfl
    · contradiction

end
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
