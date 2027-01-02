import VerifierLayerBudget

/-! The lower three tree exits preserve the next draw's inputs.
The last tree takes field 139, the token and the original key from
the same invariant and runs the comparison to HALT. -/
namespace Alias29.U2752.Verifier.LayerBudget
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Accepted)
open Descriptors (profileIndex)
open PathBudget (Draw Tree treeBlocks treeOrdinary)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1250000

variable {z s t : MachineState} {a : Accepted} {w : Wire.Sig2752 (profileIndex a)}
  {pk : PublicKey} {input : ShrincsGolf.Input size .verify} {h : Hash}

/-- Only the address and token words from the digest metadata are
needed on the four layers. The row bank and signature remain live. -/
structure Saved (z : MachineState) (pk : PublicKey) (a : Accepted)
    (w : Wire.Sig2752 (profileIndex a)) (s : MachineState) : Prop where
  records : Unpack.Records s w
  key : KeyExit.Stored s pk
  bank : RankFront.Loaded s
  data : ∀ q : Word, base ≤ q.toNat → s.getMem q = z.getMem q
  metadata : ∃ u v, RingDigits.AtUnpack u v a ∧
    ∀ q : Word, 4320 ≤ q.toNat → q.toNat < 4400 → s.getMem q = v.getMem q

structure Before (z : MachineState) (pk : PublicKey) (a : Accepted)
    (w : Wire.Sig2752 (profileIndex a)) (l : Fin 4) (s : MachineState) : Prop
    extends Saved z pk a w s where
  draw : ∃ u, Draw w l u s

structure After (z : MachineState) (pk : PublicKey) (a : Accepted)
    (w : Wire.Sig2752 (profileIndex a)) (l : Fin 4) (s : MachineState) : Prop
    extends Saved z pk a w s where
  tree : Tree s w l

theorem start (d : LoadedPath.AtDraw z t input a w h) : Before z input.2.1 a w 0 t := by
  obtain ⟨s,_,draw⟩ := d.owner
  obtain ⟨u,v,m,keep⟩ := d.metadata
  exact ⟨⟨d.records,KeyExit.Stored.of_inputs d.inputs,d.bank,d.data,
    ⟨u,v,m,fun q lo hi => keep q (by omega) (by omega)⟩⟩,s,draw⟩

theorem Saved.keep (d : Saved z pk a w s)
    (mem : ∀ q : Word, q.toNat < 4096 ∨ 4192 ≤ q.toNat → t.getMem q = s.getMem q) :
    Saved z pk a w t := by
  have same (q : Word) (hi : 4192 ≤ q.toNat) := mem q (.inr hi)
  refine ⟨d.records.keep (fun q lo _ => same q (by omega)),
    d.key.keep (mem _ (by decide)) (mem _ (by decide)),d.bank.keep ?_,?_,?_⟩
  · intro q lo _
    exact same q (by unfold RankFront.start at lo; omega)
  · intro q lo
    exact (same q (by unfold base at lo; omega)).trans (d.data q lo)
  · obtain ⟨u,v,m,keep⟩ := d.metadata
    exact ⟨u,v,m,fun q lo hi => (same q (by omega)).trans (keep q lo hi)⟩

theorem lower (l : Fin 3) (d : After z pk a w l.castSucc s) :
    let k := profileIndex a
    Segment image (Before z pk a w l.succ) s
      (treeBlocks k l.castSucc) (treeOrdinary k l.castSucc) := by
  intro k
  refine d.tree.enter.bind (b' := PathBudget.blocks k l.succ.castSucc)
    (o' := PathBudget.ordinary k l.succ.castSucc) ?_
  intro v r
  have run := PathBudget.layer_bound l r.ready r.pc r.layer r.control
  refine run.bind (b' := 0) (o' := 0) ?_
  intro t draw
  exact .next ⟨(d.toSaved.keep r.mem).keep (Parent.Drawn.frame draw).2.2.2.2.2.2,v,draw⟩

theorem last (d : After z pk a w 3 s) :
    let k := profileIndex a
    Segment image (fun _ => False) s (treeBlocks k 3) (treeOrdinary k 3) := by
  obtain ⟨u,v,m,keep⟩ := d.metadata
  apply d.tree.terminal (q := w.top) (m := (Uniform2752.Digest.layout a).2)
    d.records.fixed.quotient _ d.key
  rw [keep 4384 (by decide) (by decide),m.token]

end Alias29.U2752.Verifier.LayerBudget
