import SignLogRetainedTopArchive2752

/-! See SignLogRetainedTopFields2752.md and SignLogRetainedFixedRead2752.md. -/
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

private theorem frameOffset {j k : Nat} (hi : j < 824) (small : k < 64) :
    (0x92000 + 64*j + k) % 64 = k ∧ 0x92000 + 64*j + k ≤ 0x9edff := by
  constructor
  · rw [Nat.add_mod,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small,
      show 0x92000 % 64 = 0 from rfl,Nat.zero_add,Nat.mod_eq_of_lt small]
  · exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 64
      (Nat.le_of_lt_succ hi)) 0x92000) (Nat.le_of_lt_succ small)

theorem initialFields (a : HT3.Launch.Loaded .sign hash seed ra sp r)
    (lo : 1 ≤ j) (hi : j < 824) : RequestFields r j := by
  obtain ⟨_,_,u,_,_,_,_,_,_,_,_,record,par⟩ := a.trace
  obtain ⟨orig,v,init,mem⟩ := record.snapshot.init
  have fields := init.readback j lo hi
  have fixed (d : Nat) (hd : d = 8 ∨ d = 16 ∨ d = 32 ∨ d = 40) :
      r.getMem (addr j + BitVec.ofNat 64 d) = v.getMem (addr j + BitVec.ofNat 64 d) := by
    have facts : d < 64 ∧ d ≠ 0 ∧ d ≠ 24 := by
      rcases hd with rfl|rfl|rfl|rfl <;> decide
    have nat := frame_add_nat hi d facts.1
    change (addr j + BitVec.ofNat 64 d).toNat = _ at nat
    have rem : (addr j + BitVec.ofNat 64 d).toNat % 64 = d := by
      rw [nat]
      exact (frameOffset hi facts.1).1
    have ne : addr j + BitVec.ofNat 64 d ≠ addr 512 := by
      intro bad
      rw [bad] at rem
      exact facts.2.1 rem.symm
    have other : addr j + BitVec.ofNat 64 d ≠ addr 256 + 24 := by
      intro bad
      rw [bad] at rem
      exact facts.2.2 rem.symm
    have lower : 0x92040 ≤ (addr j + BitVec.ofNat 64 d).toNat := by
      rw [nat]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 64 lo) 0x92000)
        (Nat.le_add_right _ _)
    have upper : (addr j + BitVec.ofNat 64 d).toNat < 0x9ee00 := by
      rw [nat]
      exact Nat.lt_of_le_of_lt (frameOffset hi facts.1).2 (by decide)
    exact (par.keep _ ne other).trans (mem _ lower upper)
  have al : (addr j).toNat % 8 = 0 := by
    rw [HT3.Frames.addr_nat (Nat.le_of_lt hi),← Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 64),
      Nat.add_mul_mod_self_left] <;> rfl
  have same (k : Nat) (hk : k = 12 ∨ k = 20 ∨ k = 40) :
      TopSeek.word r (addr j) k = TopSeek.word v (addr j) k := by
    have e := fixed (k/8*8) (by rcases hk with rfl|rfl|rfl <;> decide)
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

private theorem frameRead {j k : Nat} (hi : j < 824) (small : k < 64)
    (aligned : k % 4 = 0)
    (field : k = 12 ∨ k = 20 ∨ k = 32 ∨ k = 36 ∨ k = 40) :
    FixedRead (0x92000 + 64*j + k) := by
  obtain ⟨rem,bound⟩ := frameOffset hi small
  refine ⟨⟨?_,Nat.le_trans (Nat.add_le_add_right bound 4) (by decide)⟩,
    Nat.le_trans (by decide : 0x80000 ≤ 0x92000) (Nat.le_trans
      (Nat.le_add_right _ _) (Nat.le_add_right _ _)),Nat.lt_of_le_of_lt bound (by decide),?_⟩
  · rw [← Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 64),rem,aligned]
  · rw [rem]
    right
    right
    rcases field with e | e
    · exact .inl e
    · exact .inr (.inr e)

theorem StaticCopy.requestFields (copy : StaticCopy r v)
    (a : HT3.Launch.Loaded .sign hash seed ra sp r)
    (lo : 1 ≤ j) (hi : j < 824) : RequestFields v j := by
  have prev := initialFields a lo hi
  have same (k : Nat) (hk : k = 12 ∨ k = 20 ∨ k = 40) :
      TopSeek.word v (addr j) k = TopSeek.word r (addr j) k := by
    have e := copy.fields (node j+k) (by
      rcases hk with rfl|rfl|rfl <;> exact frameRead hi (by decide) (by decide) (by decide))
    rw [readAt v hi,readAt r hi] at e
    exact BitVec.eq_of_toNat_eq e
  refine ⟨(same 12 (by decide)).trans prev.modulus,(same 20 (by decide)).trans prev.parent,
    Eq.trans ?_ prev.header,fun tip => (same 40 (by decide)).trans (prev.triple tip)⟩
  have nat : (addr j + 32).toNat = 0x92000 + 64*j + 32 := frame_add_nat hi 32 (by decide)
  apply mem_of_halves
  · exact ⟨by omega,by omega⟩
  · apply copy.fields
    rw [nat]
    exact frameRead (k := 32) hi (by decide) (by decide) (by decide)
  · apply copy.fields
    rw [nat]
    exact frameRead (k := 36) hi (by decide) (by decide) (by decide)

#print axioms frameOffset
#print axioms frameRead
#print axioms initialFields
#print axioms StaticCopy.requestFields
end Alias29.U2752.SignerLog.HT3Walk
end
