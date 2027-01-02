import VerifierPlainContinuation
import VerifierLoadedPath2752

/-! Instantiate the common layer proof with the actual owner labels
at PC 8188. The original address words survive through PC 9212. -/
namespace Alias29.U2752.Verifier.FirstPlain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.CountScreen hiding row
open Uniform2752.Digest (Accepted good)
open Descriptors (profileIndex)
open LoadedPath (labels)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1400000

def first (h : Hash) (a : Accepted) (w : Wire.Sig2752 (profileIndex a)) :=
  bits h a 0 (labels a w h)

structure AtPlain (z s u : MachineState) (input : ShrincsGolf.Input size .verify)
    (a : Accepted) (w : Wire.Sig2752 (profileIndex a)) (h : Hash) (v : Draw.Entry 0) : Prop
    extends Done s u h a w 0 (labels a w h) v where
  draw : LoadedPath.AtDraw z s input a w h

variable {kg sg : Image} {z s u : MachineState} {input : ShrincsGolf.Input size .verify}
  {h : Hash} {a : Accepted} {w : Wire.Sig2752 (profileIndex a)} {v : Draw.Entry 0}

theorem entry
    (r : LoadedPath.AtDraw (initialState (submission kg sg image) .verify input) s input a w h) :
    DrawEntry.Entry s a 0 (labels a w h) := by
  obtain ⟨t,y,d,keep⟩ := r.metadata
  have fields : DrawEntry.Data s a := DrawEntry.Data.of_loader (kg := kg) (sg := sg)
    (input := input) d (fun q lo hi => keep q (by omega) (by omega))
    (fun q lo => r.data q (Nat.le_trans (Nat.le_add_right base 0x2700) lo))
  refine ⟨fields,⟨⟨r.pair.toNodes,fields.control,(fields.address 0).2.2⟩,r.pc,?_,r.control⟩⟩
  exact BitVec.eq_of_toNat_eq r.layer

theorem AtPlain.preserved (d : AtPlain z s u input a w h v) :
    readInputs .verify u = input ∧ OwnerRoot.Route u a ∧
    u.getMem 4400 = PathBudget.cursor (profileIndex a) 1 ∧
    ∀ q : Word, base ≤ q.toNat → u.getMem q = z.getMem q := by
  have f := d.toDone.toFrame
  refine ⟨f.inputs d.draw.inputs,d.draw.route.keep (fun q lo hi => f.low q (by omega)),
    f.saved.trans d.draw.ptr,fun q lo => ?_⟩
  exact (f.high q (.inr ((by decide : 16560 ≤ base).trans lo))).trans (d.draw.data q lo)

/-- Exact prefix for any passing draw. The loader and owner consume
i instructions and o ordinary cycles before the additional HT0 costs. -/
theorem from_loader (kg sg : Image) (input : ShrincsGolf.Input size .verify) (h : Hash)
    (g : good (Locate.answer h input)) :
    let a : Accepted := ⟨Locate.answer h input,g⟩
    let k := profileIndex a
    let z := initialState (submission kg sg image) .verify input
    ∀ w : Wire.Sig2752 k, Wire.unpack k input.2.2 = some w →
    ∀ v : Draw.Entry 0, Pass w 0 (first h a w) v →
      ∃ s u i o, AtPlain z s u input a w h v ∧
        i ≤ LoadedPath.maxSteps k ∧ o ≤ LoadedPath.maxOrdinary k ∧
        Unary.Run h z u (i + steps 0 (first h a w) v) (o + ordinary 0 (first h a w) v)
          (LoadedPath.blocks k + (1 + calls 0 v)) := by
  intro a k z w parsed v valid
  obtain ⟨s,i,o,r,hi,ho,front⟩ := LoadedPath.from_loader kg sg input h g w parsed
  obtain ⟨u,d,run⟩ := advance (entry r) r.records valid
  exact ⟨s,u,i,o,⟨d,r⟩,hi,ho,front.trans run⟩

/-- Exact failure after successful unpack, for each of the three
HT0 rejection PCs. The terminal instruction is included in j. -/
theorem reject_from_loader (kg sg : Image) (input : ShrincsGolf.Input size .verify) (h : Hash)
    (g : good (Locate.answer h input)) :
    let a : Accepted := ⟨Locate.answer h input,g⟩
    let k := profileIndex a
    let z := initialState (submission kg sg image) .verify input
    ∀ w : Wire.Sig2752 k, Wire.unpack k input.2.2 = some w →
    ∀ pc j c, Reject w 0 (first h a w) pc j c →
      ∃ s u i o, LoadedPath.AtDraw z s input a w h ∧ Stopped s u h 0 pc j c ∧
        Unpack.Records u w ∧ i ≤ LoadedPath.maxSteps k ∧ o ≤ LoadedPath.maxOrdinary k ∧
        ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + (i+j)) z) =
          ⟨.failure,u,o + 130*LoadedPath.blocks k + c,LoadedPath.blocks k + 1⟩ := by
  intro a k z w parsed pc j c bad
  obtain ⟨s,i,o,r,hi,ho,front⟩ := LoadedPath.from_loader kg sg input h g w parsed
  obtain ⟨u,halt⟩ := reject (entry r) r.records bad
  refine ⟨s,u,i,o,r,halt,halt.toFrame.records r.records,hi,ho,fun fuel => ?_⟩
  rw [Nat.add_comm i j,← Nat.add_assoc,front.execute,halt.execute]
  rfl

end Alias29.U2752.Verifier.FirstPlain
