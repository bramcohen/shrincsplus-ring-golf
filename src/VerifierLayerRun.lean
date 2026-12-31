import VerifierBudget2752
import VerifierPlainContinuation
import VerifierLoadedPath2752
import VerifierPairsEnd2752
import VerifierLeaf2752
import VerifierPathLink
import VerifierPairSelectors
namespace Alias29.U2752.Verifier.LayerBudget
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Accepted)
open Descriptors (profileIndex)
open PairWrite (Ends)
open VerifyPlan (candidate)
set_option autoImplicit false
variable {z s y : MachineState} {a : Accepted} {w : Wire.Sig2752 (profileIndex a)}
 {pk : PublicKey} {l : Fin 4}
theorem Before.entry {kg sg : Image} {input : ShrincsGolf.Input size .verify}
  (hz : z = initialState (submission kg sg image) .verify input)
  (d : Before z pk a w l s) : ∃ p, DrawEntry.Entry s a l p := by
 subst hz
 obtain ⟨_, t, x, c, hh, o⟩ := d.draw
 obtain ⟨u, m, dig, keep⟩ := d.metadata
 have D : DrawEntry.Data s a := DrawEntry.Data.of_loader (kg := kg) (sg := sg)
  (input := input) dig (fun q lo hi => keep q lo (by omega))
  (fun q lo => d.data q (Nat.le_trans (Nat.le_add_right base 0x2700) lo))
 exact ⟨_, DrawEntry.enter o
  (D.keep (fun q _ _ => (o.mem q).symm) (fun q _ => (o.mem q).symm))⟩
theorem Before.selectors {kg sg : Image} {input : ShrincsGolf.Input size .verify}
  (hz : z = initialState (submission kg sg image) .verify input)
  (d : Before z pk a w l s) : Pairs.Selectors s := by
 subst hz
 exact (Pairs.initial kg sg input).keep fun q _ lo _ =>
  d.data q (by unfold Pairs.selectorBase at lo; omega)
theorem atLeaf_entry {v : Uniform2752.CountScreen.Draw.Entry l.val} {ys : Ends}
  (e : Absorb.AtLeaf s y l v ys) : Leaf.Entry s y l ys := by
 exact ⟨e.entry.1, e.entry.2.2.1, e.entry.2.1, e.bank, e.entry.2.2.2,
  e.layerWord, e.ptr, e.leaf, e.tree, e.bound, e.data⟩
theorem Saved.pairsEnd {u : MachineState} {h : Hash} {v : Uniform2752.CountScreen.Draw.Entry l.val}
  (d : Saved z pk a w s) (pe : PairsEnd.Done s u y h a w l v) : Saved z pk a w y := by
 obtain ⟨m, n, dig, keep⟩ := d.metadata
 exact ⟨pe.records, d.key.keep (pe.low _ (by decide) (by decide))
  (pe.low _ (by decide) (by decide)), pe.tables,
  fun q lo => (pe.high q lo).trans (d.data q lo),
  ⟨m, n, dig, fun q lo hi => (pe.mid q lo hi).trans (keep q lo hi)⟩⟩
theorem tree_of_leaf {kg sg : Image} {input : ShrincsGolf.Input size .verify}
  (hz : z = initialState (submission kg sg image) .verify input)
  {u v : MachineState} {h : Hash} {p : Keygen.RootPackets.Pair}
  {vd : Uniform2752.CountScreen.Draw.Entry l.val} {ans : LeafDispatch.Answer}
  (d : Before z pk a w l s) (fp : FirstPlain.Done s u h a w l p vd)
  (pe : PairsEnd.Done s u y h a w l vd) (ld : Leaf.Done s y v l ans) :
  PathBudget.Tree v w l := by
 subst hz
 obtain ⟨t, dr⟩ := d.draw
 have fr := Parent.Drawn.frame dr
 obtain ⟨u', _, save⟩ := PathBudget.Draw.save dr
 obtain ⟨u0, m, dig, keep⟩ := d.metadata
 refine PathBudget.at_tree (a := a) (sig := w) dr save dig ld.pc ?_ ?_ ?_ ?_ ?_ ?_
 · exact ld.ptr.trans fr.2.2.1.symm
 · rw [ld.index, ← fr.2.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
 · refine ld.leaf.trans (keep (BitVec.ofNat 64 (4328 + 8*l.val)) ?_ ?_) <;>
    rw [BitVec.toNat_ofNat] <;> omega
 · exact ld.saved.1.trans (pe.saved.trans (dr.cursor_eq.1.trans save.ptr.symm))
 · intro q lo hi
   rw [save.mem q (by rintro rfl; exact absurd lo (by decide))]
   have := Absorb.index_le (k := 9) l (by decide)
   exact (ld.mem q (.inr (by omega))).trans
    ((pe.frame q (by omega) (.inr (by omega)) (by omega)).trans
      (fp.toFrame.high q (.inr (by omega))))
 · exact PathBudget.Row.keep (PathBudget.initial kg sg input l) fun q lo _ =>
    (ld.mem q (.inr ((by decide : 4160 ≤ rows).trans lo))).trans
     ((pe.high q (Nat.le_trans (Nat.le_add_right base 0x2700) lo)).trans
       (d.data q (Nat.le_trans (Nat.le_add_right base 0x2700) lo)))
theorem fits (l : Fin 4) :
  Pairs.cost l + 1 + 546 + Leaf.residual l ≤ 9*55 + writer l + 128 := by
 revert l; decide +kernel
theorem layer {kg sg : Image} {input : ShrincsGolf.Input size .verify} {h : Hash}
  (hz : z = initialState (submission kg sg image) .verify input) (l : Fin 4)
  (d : Before z pk a w l s) :
  FixedSegment image h (After z pk a w l) s (blocks l) (ordinary l) := by
 obtain ⟨p, e⟩ := d.entry hz
 refine (FirstPlain.with_remaining (B := candidate.leaf l)
  (O := 2*Uniform2752.CountScreen.newV l.val + 9*55 + writer l + 128) e d.records ?_).weaken
  (by unfold blocks; omega) (by unfold FirstPlain.budget ordinary; omega)
 intro u v fp
 obtain ⟨y, pe, seg⟩ := PairsEnd.advance fp e d.records (d.selectors hz)
 have total := fp.pass.total
 have room := fits l
 refine (seg.bind (b' := candidate.leaf l) (o' := Leaf.residual l) ?_).weaken
  le_rfl (by omega)
 rintro _ rfl
 refine (((Leaf.Entry.segment (atLeaf_entry pe.atLeaf) pe.records.fixed).fixed h).bind
  (b' := 0) (o' := 0) ?_).weaken (by omega) (by omega)
 rintro t ⟨ans, ld⟩
 exact .next ⟨(d.toSaved.pairsEnd pe).keep fun q hq =>
  ld.mem q (hq.imp_right (le_trans (by decide))), tree_of_leaf hz d fp pe ld⟩
theorem remaining_proved (kg sg : Image) : Remaining kg sg := by
 intro h input g a z w _ l s d
 exact layer rfl l d
end Alias29.U2752.Verifier.LayerBudget
