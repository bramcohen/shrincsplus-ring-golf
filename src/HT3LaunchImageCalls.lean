import HT3LaunchOrderedPrefix2752
import HT3LaunchAfterAppendCalls

/-! A fixed-HASH execution prefix splits the ordered call list at the
reached state. Apply it at the frame-64 decision of either image. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.Asked (calls calls_bind calls_pure)
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1000000

variable {m : Mode} {h : Hash} {s x z t w : MachineState}
  {seed : BitVec 128} {ra sp : Word} {p c b i k : Nat}

/-- At the interpreter's full fuel, locate the two queries immediately
after the 380,737-block prefix. This uses the prefix's actual call list,
without identifying its length with the number of charged blocks. -/
def ImageReadout (m : Mode) (h : Hash) (s : MachineState) : Prop :=
  ∃ z w p c k, ∃ q₁ q₂ : Query,
    Runs m h s z p c 380737 ∧ Runs m h s w (p+k) (c+(k+294)) 380739 ∧ p+k ≤ CYCLE_LIMIT ∧
    q₁.1 = 0 ∧ q₂.1 = 0 ∧
    (q₁.2.toNat % 4096, q₂.2.toNat % 4096) ∈ [(512,256),(256,512)] ∧
    calls h (Riscv.execute m.image CYCLE_LIMIT s) =
      calls h (Riscv.execute m.image p s) ++ [q₁,q₂] ++
        calls h (Riscv.execute m.image (CYCLE_LIMIT-(p+k)) w)

theorem AfterAppend.readout {start : MachineState} (a : AfterAppend m h s x z t w i k)
    (r : Loaded m h seed ra sp s) (front : Runs m h start z p c 380737)
    (bound : p+k ≤ CYCLE_LIMIT) : ImageReadout m h start := by
  obtain ⟨u,v,trace,one,two,tags⟩ := a.tags r
  refine ⟨z,w,p,c,k,u,v,front,LeafAll.join front a.run,bound,Nat.succ.inj one,
    Nat.succ.inj two,?_,?_⟩
  · rw [tags]
    split <;> simp
  have path := ((CallTrace.of_run front).trans trace).path (CYCLE_LIMIT-(p+k))
  rw [Nat.sub_add_cancel bound] at path
  exact path

theorem keygen_readout (sg vf : Image) (sk : SecretKey) (h : Hash) :
    ImageReadout .keygen h (initialState (submission Keygen.Image2752.image sg vf) .keygen sk) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,bound,_,r,front,a⟩ := keygen_after_append64 sg vf sk h
  exact a.readout r front (bound.trans (by decide))

theorem signer_readout (kg vf : Image) (sk : SecretKey) (msg : Message) (h : Hash) :
    ImageReadout .sign h (initialState (submission kg Signer.image vf) .sign (sk,msg)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,bound,_,r,front,a,_⟩ := signer_after_append64 kg vf sk msg h
  exact a.readout r front (bound.trans (by decide))

#print axioms CallTrace.of_run
#print axioms AfterAppend.readout
#print axioms keygen_readout
#print axioms signer_readout
end Alias29.U2752.HT3.Launch.Group
