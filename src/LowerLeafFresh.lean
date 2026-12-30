import SignRouteTipFresh
import LowerLeafVisit

/-! The call and reduction use the nine words of the same leaf
execution. Keep those words and the selected mark buffer live
through the return to the tip insertion code. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LowerFrames (FreshTip cut addr tipPC)
open RingRows (Run)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {l : Layer} {j i : Nat} {r u s t z v y x m w f g b : MachineState} {h : Hash}
namespace Fresh
open LowerLeaf (chosen difference digits ResultLeaf Via Dispatched AtChain)
open LowerLeaf.All (Available Segment Buffer)

def limb (u : MachineState) (i k : Nat) :=
  u.getMem (LeafMark.triples i + BitVec.ofNat 64 (8*k))

theorem Reduced.transfer (done : Reduced h l g b j i) : Transfer g b := by
  have frame := done.exit.frame
  refine ⟨frame.regs _ (by decide),frame.mem _ (by decide),frame.mem _ (by decide),?_⟩
  intro q safe
  unfold Safe at safe
  exact frame.mem _ (by omega)

theorem Reduced.available (done : Reduced h l g b j i) (live : Available l u g) :
    Available l u b := by
  have frame := done.exit.frame
  constructor
  · intro k hk a ha
    have max : LowerLeaf.count l ≤ 992 := by cases l <;> decide
    refine (frame.mem _ (.inr ?_)).trans (live.triple k hk a ha)
    rw [LowerLeaf.All.triple_addr (by omega) ha]
    omega
  · intro q lo hi
    have base : 0x800000 ≤ LowerLeaf.bufferBase l := by cases l <;> decide
    exact (frame.mem _ (.inr (by omega))).trans (live.marks q lo hi)

theorem Reduced.exports (done : Reduced h l g b j i) (live : Available l u g)
    (index : g.getMem 0x2008 = r.getReg .x11) :
    Observed h l g b i (r.getReg .x11) (limb u i) :=
  done.observe index (live.triple i done.entry.bound)

/-- One specific pre-export state supplies both the leaf readback
at insertion and the data in the actual HASH request. -/
def Endpoint (h : Hash) (l : Layer) (r u g b : MachineState) (i : Nat) : Prop :=
  ∃ a p q x w, LowerFrames.Leaf l (resultPC l) r a ∧ Segment h a p ∧
    ResultLeaf l h p q (r.getMem 24 ++ r.getMem 16) (r.getReg .x11) (i/12) (i%12) ∧
    Segment h q u ∧ Steps image p 5 5 x ∧
    AtChain l x (difference l p) (digits l (i/12)) 0 ∧
    Via l h (difference l p) (digits l (i/12)) 0 x w ∧ Dispatched l w q (i/12) (i%12) ∧
    ((r.getMem (chosen l)).toNat = i → difference l p = 0 ∧ Buffer l q b) ∧
    let limbs := fun k => w.getMem (LowerLeaf.source l k)
    Values b i limbs ∧ Observed h l g b i (r.getReg .x11) limbs

theorem Reduced.endpoint (done : Reduced h l g b j i) (loaded : Loaded l h r u)
    (live : Available l u g) (index : g.getMem 0x2008 = r.getReg .x11) :
    Endpoint h l r u g b i := by
  have after := done.available live
  obtain ⟨a,p,q,x,w,enter,before,leaf,tail,setup,start,via,dispatch,values,marks⟩ :=
    loaded.read after done.entry.bound
  refine ⟨a,p,q,x,w,enter,before,leaf,tail,setup,start,via,dispatch,marks,values,
    done.observe index ?_⟩
  intro k hk
  exact (live.triple i done.entry.bound k hk).trans
    ((after.triple i done.entry.bound k hk).symm.trans (values k hk))

theorem loaded (h : Hash) (tip : FreshTip l g j i) (built : Loaded l h r u)
    (live : Available l u g) (index : g.getMem 0x2008 = r.getReg .x11) :
    ∃ b, Run h g b (blocks l) ∧ Reduced h l g b j i ∧
      Available l u b ∧ Endpoint h l r u g b i := by
  obtain ⟨b,path,done⟩ := run h tip
  exact ⟨b,path,done,done.available live,done.endpoint built live index⟩

#print axioms Reduced.transfer
#print axioms Reduced.available
#print axioms Reduced.exports
#print axioms Reduced.endpoint
#print axioms loaded
end Fresh
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
