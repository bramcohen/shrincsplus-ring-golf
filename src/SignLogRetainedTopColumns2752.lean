import SignLogRetainedTopField2752

/-! See SignLogRetainedTopColumns2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Uniform2752.CountScreen hiding row
open Verifier (Plain LayerFields Absorb PairsEnd DrawEntry)
open Verifier.Reference.Selected (PlainRun Filled Columns tipPacket)
variable {x : Paid} {d w z s i a t : MachineState} {r : Retained x d w z s i}
  {v : Draw.Entry 3} {j : ℕ}

theorem Paid.topSuffix (x : Paid) {k : ℕ} (hj : j < 22) (hk : k < Top.width j) :
    ∃ es, Verifier.Reference.Selected.Agree j (TopChain.table es) (TopChain.ends x.topLeaf) ∧
      SuffixRun (TopChain.step x.h x.p.2.2.2.val j es) k (Top.width j - 1 - k)
        ((x.topLeaf.getD j []).getD k 0) (TopChain.ends x.topLeaf j) := by
  unfold Paid.topLeaf Signer.HT3Coeff.idealLeaf
  let g := x.p.2.2.2.val / 12
  exact TopChain.run x.h x.p.2.2.2.val (Alias29.Images.FieldTree.coefsOf (LeafAll.digits g)
    (Signer.HT3Coeff.number x.h (x.sk.extractLsb' 128 128) g)) hj hk

theorem TopRun.columns (run : TopRun x d a t) (paid : PaidKept x) (head : KeptHead r)
    (got : DrawRead r 3 (r.pair 3) v) :
    Columns x.h r.a r.wire 3 v (TopChain.ends x.topLeaf) := by
  constructor
  · intro j hj
    have lt : j < 13 := hj
    let c := (⟨j,hj⟩ : Fin _).castAdd 9
    obtain ⟨valid,_,len⟩ := got.topStart c
    obtain ⟨es,_,path⟩ := x.topSuffix (j := c.val) c.isLt valid
    rw [len,← run.field paid head got c] at path
    rw [Plain.start,Plain.digit,dif_pos hj,dif_pos hj,r.topMark lt,head.topTreeZero,r.topIndex]
    exact TopChain.plain (j := c.val) lt path
  · intro b
    let c := Fin.natAdd (layer 3).plain b
    obtain ⟨valid,sum,len⟩ := got.topStart c
    obtain ⟨es,same,path⟩ := x.topSuffix (j := c.val) c.isLt valid
    rw [len,← run.field paid head got c] at path
    have pos : c.val = 13+b.val := rfl
    have width : Top.width c.val = 43 := by rw [Top.width,if_neg (by omega)]
    rw [width] at sum
    rw [r.topAbsorb b,head.topTreeZero,r.topIndex]
    exact TopChain.folded (i := b) same sum path

theorem TopRun.triple (run : TopRun x d a t) (r : Retained x d w z s i) :
    TopTriple a x.p.2.2.2.val (tipPacket r.a r.wire 3 (TopChain.ends x.topLeaf)) := by
  obtain ⟨⟨x0,x1,x2⟩,⟨y0,y1,y2⟩,⟨z0,z1,z2⟩⟩ := (run.output x.p.2.2.2.isLt).triple
  rw [BitVec.add_assoc] at y1 y2 z1 z2
  refine ⟨?_,x1,x2,y0,y1,y2,z0,z1,z2⟩
  unfold topPart
  rw [show BitVec.ofNat 64 (8*0) = 0#64 from rfl,BitVec.add_zero]
  exact x0

#print axioms Paid.topSuffix
#print axioms TopRun.columns
#print axioms TopRun.triple
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
