import SignLogRetainedTopArchive2752

/-! See SignLogRetainedTopFields2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.HT3Walk
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch.Layout (start walkCapacity mono)
open HT3.Frames (capacity)
open TopBatch (read Valid w)
variable {r s t u v : MachineState} {hash : Hash} {j k n m a d p : Nat} {b : Word}
  {im : Image} {g : HT3.Loop.Layout} {xs : TopBatch.Items} {cost : ExecCost}
open Uniform2752.JoinLabel
open Signer.Scan.Attached.Route.LowerCall.Batch (mem_of_halves)
variable {x : Word}

open HT3.Frames (addr leafNo)
open HT3.Launch.Layout (roundtrip modulus_ok)
variable {seed : BitVec 128} {ra sp : Word}

structure RequestFields (v : MachineState) (j : Nat) : Prop where
  modulus : TopSeek.word v (addr j) 12 =
    ((HT3.Frames.w (HT3.Frames.modulus j)).truncate 32).zeroExtend 64
  parent : TopSeek.word v (addr j) 20 = addr (j/2)
  header : v.getMem (addr j + 32) =
    HT3.Frames.header j (HT3.Frames.origin j) (HT3.Frames.level j)
  triple : 412 ≤ j → TopSeek.word v (addr j) 40 =
    HT3.Frames.w (0x80000 + 72 * leafNo j)

theorem initialFields (a : HT3.Launch.Loaded .sign hash seed ra sp r)
    (lo : 1 ≤ j) (hi : j < 824) : RequestFields r j := by
  obtain ⟨_,_,u,_,_,_,_,_,_,_,_,record,par⟩ := a.trace
  obtain ⟨orig,v,init,mem⟩ := record.snapshot.init
  have fields := init.readback j lo hi
  have fixed (d : Nat) (hd : d = 8 ∨ d = 16 ∨ d = 32 ∨ d = 40) :
      r.getMem (addr j + BitVec.ofNat 64 d) = v.getMem (addr j + BitVec.ofNat 64 d) := by
    have nat := frame_add_nat hi d (by omega)
    change (addr j + BitVec.ofNat 64 d).toNat = _ at nat
    have ne : addr j + BitVec.ofNat 64 d ≠ addr 512 := by
      intro bad
      rw [bad,HT3.Frames.addr_nat (by decide)] at nat
      omega
    have other : addr j + BitVec.ofNat 64 d ≠ addr 256 + 24 := by
      intro bad
      rw [bad,show addr 256 + 24 = (0x96018 : Word) from rfl] at nat
      change 0x96018 = 0x92000 + 64*j + d at nat
      omega
    exact (par.keep _ ne other).trans (mem _ (by omega) (by omega))
  have al : (addr j).toNat % 8 = 0 := by rw [HT3.Frames.addr_nat (by omega)]; omega
  have same (k : Nat) (hk : k = 12 ∨ k = 20 ∨ k = 40) :
      TopSeek.word r (addr j) k = TopSeek.word v (addr j) k := by
    have e := fixed (k/8*8) (by omega)
    have align : alignToDword (BitVec.ofNat 64 k) = BitVec.ofNat 64 (k/8*8) := by
      rcases hk with rfl|rfl|rfl <;> rfl
    rw [TopSeek.word,TopSeek.word,align,e]
  refine ⟨?_,?_,(fixed 32 (by decide)).trans fields.header,?_⟩
  · rw [same 12 (by decide),TopSeek.word_eq_getWord32 al]
    exact congrArg (fun x : BitVec 32 => x.zeroExtend 64) fields.modulus
  · rw [same 20 (by decide),TopSeek.word_eq_getWord32 al]
    exact (congrArg (fun x : BitVec 32 => x.zeroExtend 64) fields.parent).trans
      (roundtrip (n := 0x92000 + 64*(j/2)) (by omega))
  · intro tip
    rw [same 40 (by decide),TopSeek.word_eq_getWord32 al]
    exact (congrArg (fun x : BitVec 32 => x.zeroExtend 64) (fields.triple tip)).trans
      (roundtrip (by unfold leafNo; split <;> omega))

theorem StaticCopy.requestFields (copy : StaticCopy r v)
    (a : HT3.Launch.Loaded .sign hash seed ra sp r)
    (lo : 1 ≤ j) (hi : j < 824) : RequestFields v j := by
  have prev := initialFields a lo hi
  have same (k : Nat) (hk : k = 12 ∨ k = 20 ∨ k = 40) :
      TopSeek.word v (addr j) k = TopSeek.word r (addr j) k := by
    have e := copy.fields (node j+k) (by
      unfold FixedRead Valid node
      refine ⟨⟨by omega,by omega⟩,by omega,by omega,?_⟩
      omega)
    rw [readAt v hi,readAt r hi] at e
    exact BitVec.eq_of_toNat_eq e
  refine ⟨(same 12 (by decide)).trans prev.modulus,(same 20 (by decide)).trans prev.parent,
    Eq.trans ?_ prev.header,fun tip => (same 40 (by decide)).trans (prev.triple tip)⟩
  have nat : (addr j + 32).toNat = 0x92000 + 64*j + 32 := frame_add_nat hi 32 (by decide)
  apply mem_of_halves
  · exact ⟨by omega,by omega⟩
  · apply copy.fields
    rw [nat]
    unfold FixedRead Valid
    exact ⟨⟨by omega,by omega⟩,by omega,by omega,by omega⟩
  · apply copy.fields
    rw [nat]
    unfold FixedRead Valid
    exact ⟨⟨by omega,by omega⟩,by omega,by omega,by omega⟩

#print axioms initialFields
#print axioms StaticCopy.requestFields
end Alias29.U2752.SignerLog.HT3Walk
end
