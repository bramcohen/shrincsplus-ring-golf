import VerifierBudgetFrames
import VerifierPlainLoader
import VerifierPairsEnd2752
import VerifierLeaf2752
import VerifierPathLink
import VerifierPairSelectors
namespace Alias29.U2752.Verifier.LayerBudget
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.Digest (Accepted good)
open Descriptors (profileIndex)
open PathBudget (treeBlocks treeOrdinary)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000

/-- The remaining machine obligation. Each run starts at PC 8188
and may terminate early. Only a continuing run must establish
the entry to the tree at PC 11008. -/
def Layers (z : MachineState) (pk : PublicKey) (a : Accepted)
    (w : Wire.Sig2752 (profileIndex a)) (h : Hash) :=
  ∀ (l : Fin 4) (s : MachineState), Before z pk a w l s →
    FixedSegment image h (After z pk a w l) s (blocks l) (ordinary l)

variable {z s : MachineState} {a : Accepted} {w : Wire.Sig2752 (profileIndex a)}
  {pk : PublicKey} {h : Hash}

theorem Layers.next (run : Layers z pk a w h) (l : Fin 3)
    (d : Before z pk a w l.castSucc s) :
    FixedSegment image h (Before z pk a w l.succ) s
      (charges (profileIndex a) l.castSucc) (costs (profileIndex a) l.castSucc) :=
  (run _ _ d).bind (fun _ p => (lower l p).fixed h)

theorem Layers.finish (run : Layers z pk a w h) (d : Before z pk a w 3 s) :
    FixedSegment image h (fun _ => False) s
      (charges (profileIndex a) 3) (costs (profileIndex a) 3) :=
  (run _ _ d).bind (fun _ p => (last p).fixed h)

theorem Layers.tail (run : Layers z pk a w h) (d : Before z pk a w 0 s) :
    FixedSegment image h (fun _ => False) s
      (four (charges (profileIndex a))) (four (costs (profileIndex a))) :=
  (run.next 0 d).bind fun _ e =>
    (run.next 1 e).bind fun _ f =>
      (run.next 2 f).bind fun _ g => run.finish g

/-- Index the obligations by the parsed signature. Rejected digests
and noncanonical inputs require no layer proof. -/
def Remaining (kg sg : Image) :=
  ∀ (h : Hash) (input : ShrincsGolf.Input size .verify) (g : good (Locate.answer h input)),
    let a : Accepted := ⟨Locate.answer h input,g⟩
    let z := initialState (submission kg sg image) .verify input
    ∀ w : Wire.Sig2752 (profileIndex a), Wire.unpack _ input.2.2 = some w →
      Layers z input.2.1 a w h

variable {kg sg : Image}

theorem close (run : Remaining kg sg) (h : Hash) (input : ShrincsGolf.Input size .verify) :
    let z := initialState (submission kg sg image) .verify input
    FixedSegment image h (fun _ => False) z 2257 208619 := by
  intro z
  by_cases bad : ∀ g : good (Locate.answer h input),
      Wire.unpack (profileIndex ⟨Locate.answer h input,g⟩) input.2.2 = none
  · have first := LoadedPath.all_inputs kg sg input h
    refine (first.bind (b' := 0) (o' := 0) ?_).weaken (by decide) (by decide)
    rintro _ ⟨g,w,e,_⟩
    rw [bad g] at e
    contradiction
  · obtain ⟨g,parsed⟩ := not_forall.mp bad
    obtain ⟨w,ok⟩ := Option.ne_none_iff_exists'.mp parsed
    obtain ⟨t,i,c,d,_,hc,pre⟩ := LoadedPath.from_loader kg sg input h g w ok
    have post := (run h input g w ok).tail (start d)
    let k := profileIndex ⟨Locate.answer h input,g⟩
    refine (pre.segment.bind (b' := four (charges k)) (o' := four (costs k)) ?_).weaken
      (profiles k).1.le ((Nat.add_le_add_right hc _).trans (profiles k).2.2)
    rintro _ rfl
    exact post

theorem limits (run : Remaining kg sg) :
    let s := submission kg sg image
    s.VerificationCycles 502029 ∧
    502029 ≤ s.sizes.signature * VERIFICATION_CYCLES_PER_BYTE ∧
    s.VerificationCompressionLimit ∧
    ∀ (h : Hash) (input : ShrincsGolf.Input s.sizes .verify),
      (evalWithAnswerFn h (s.run .verify input)).cycles < CYCLE_LIMIT := by
  apply fixed_candidate_limits (o := 208619) rfl (by decide)
  intro h input
  rw [VerifyPlan.candidate_counts.2.2.1]
  exact close run h input
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Accepted)
open Descriptors (profileIndex)
open PairWrite (Ends)
open VerifyPlan (candidate)
set_option autoImplicit false

variable {z s y : MachineState} {a : Accepted} {w : Wire.Sig2752 (profileIndex a)}
  {pk : PublicKey} {l : Fin 4}

/-- M1. The draw state is a DrawEntry.Entry for SOME pair. Data as in
FirstPlain.entry (PlainLoader:27-35); the draw via DrawEntry.enter. -/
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

/-- Needed by PairsEnd.advance (tab). Pairs.initial + Before.data. -/
theorem Before.selectors {kg sg : Image} {input : ShrincsGolf.Input size .verify}
    (hz : z = initialState (submission kg sg image) .verify input)
    (d : Before z pk a w l s) : Pairs.Selectors s := by
  subst hz
  exact (Pairs.initial kg sg input).keep fun q _ lo _ =>
    d.data q (by unfold Pairs.selectorBase at lo; omega)

/-- Seam. Absorb.AtLeaf at PC 10772 is Leaf.Entry at the same state.
Leaf.first l + 3 and Absorb.index l 9 are both plain + 9. -/
theorem atLeaf_entry {v : Uniform2752.CountScreen.Draw.Entry l.val} {ys : Ends}
    (e : Absorb.AtLeaf s y l v ys) : Leaf.Entry s y l ys := by
  exact ⟨e.entry.1, e.entry.2.2.1, e.entry.2.1, e.bank, e.entry.2.2.2,
    e.layerWord, e.ptr, e.leaf, e.tree, e.bound, e.data⟩

/-- Saved carried from the draw state s to the PairsEnd end y. -/
theorem Saved.pairsEnd {u : MachineState} {h : Hash} {v : Uniform2752.CountScreen.Draw.Entry l.val}
    (d : Saved z pk a w s) (pe : PairsEnd.Done s u y h a w l v) : Saved z pk a w y := by
  obtain ⟨m, n, dig, keep⟩ := d.metadata
  exact ⟨pe.records, d.key.keep (pe.low _ (by decide) (by decide))
    (pe.low _ (by decide) (by decide)), pe.tables,
    fun q lo => (pe.high q lo).trans (d.data q lo),
    ⟨m, n, dig, fun q lo hi => (pe.mid q lo hi).trans (keep q lo hi)⟩⟩

/-- The tree entry at PC 11008: every premise of `PathBudget.at_tree`, carried from the draw state by the leaf, pairs and plain-chain frames. -/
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

/-- Budget side condition for the cycle seam: the pairs and leaf cost fit in the rest allowance at every layer. -/
theorem fits (l : Fin 4) :
    Pairs.cost l + 1 + 546 + Leaf.residual l ≤ 9*55 + writer l + 128 := by
  revert l; decide +kernel

/-- Layers for one l. -/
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
end
end Alias29.U2752.Verifier.LayerBudget
