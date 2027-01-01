import SignLogOfferSearch2752
import SignUpperCallback
import StepsVerificationPaths

/-! See docs/reduction/SignLogOfferDraw2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.OfferPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer
open Alias29.U2752.Signer.Scan.Attached (Layer)
open TargetStages (stop)
open PathWindow (Quiet slice slice_at slice_run)
open Alias29.U2752.Signer.OfferZero (program region at_region)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {s t u : MachineState} {l : OfferUpper.Level} {j v r : Nat} (z : Layer)

open UpperDecode
open OfferUpper (Level)
open OfferZero (Kept pair bucket)
open DrawResidual (words)
open Uniform2752.CountScreen (newNX)
open Finset

theorem jumpDiv {n c : Nat} (pc : s.pc = l.splitPC + 56)
    (run : Steps program s n c t) (le : n ≤ 4) : Travel z s n c t := by
  refine moved z (count := 4) (p := l.splitPC + 56) run ?_ ?_ ?_ le
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · rw [pc]; cases l <;> decide +kernel

open Alias29.Images.Startup (CODE_divmod_128_64)

theorem fromSlice {p : Word} {xs : List (BitVec 32)} {k c : Nat}
    (atCode : CodeAt SignerLog.image p xs)
    (clearPC : ∀ w : MachineState, stop z w →
      ¬ (p.toNat ≤ w.pc.toNat ∧ w.pc.toNat < p.toNat + 4 * xs.length))
    (run : Steps (slice p xs) s k c t) : Travel z s k c t := by
  suffices clear : ∀ w : MachineState, p.toNat ≤ w.pc.toNat →
      w.pc.toNat < p.toNat + 4 * xs.length → ¬ stop z w by
    obtain ⟨steps,q⟩ := slice_run atCode clear run
    exact ⟨run.le_cycles,steps,q⟩
  exact fun w lo hi stopped => clearPC w stopped ⟨lo,hi⟩

private theorem callDiv (p : s.pc = l.splitPC + 56) :
    ∃ t, Steps program s 4 4 t ∧ t.pc = 0x151c ∧ t.getReg .x1 = firstPC l ∧
      Kept s t ∧ t.getReg .x8 = s.getReg .x8 ∧ t.getReg .x9 = s.getReg .x9 ∧
      t.getReg .x10 = s.getReg .x11 ∧ t.getReg .x11 = s.getReg .x12 ∧
      t.getReg .x12 = s.getReg .x15 := by
  cases l
  · exact ⟨_, symRun_sound div1 (at_region 0x27c4 4 (by decide) (by decide) (by decide))
      s p True.intro,rfl,rfl,⟨rfl,rfl,fun _ => rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨_, symRun_sound div2 (at_region 0x2d8c 4 (by decide) (by decide) (by decide))
      s p True.intro,rfl,rfl,⟨rfl,rfl,fun _ => rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨_, symRun_sound div3 (at_region 0x32e8 4 (by decide) (by decide) (by decide))
      s p True.intro,rfl,rfl,⟨rfl,rfl,fun _ => rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem divideRow (p : s.pc = l.splitPC + 56) (row : Row l s j v)
    (div : (s.getReg .x15).toNat = rcount l (total l-j))
    (hj : j ≤ total l) (h : v < block l j) :
    ∃ t d c, Travel z s d c t ∧ c ≤ 658 ∧ t.pc = firstPC l ∧
      Kept s t ∧ Ranks l t j v := by
  obtain ⟨t,e,pt,ra,keep,x8,x9,x10,x11,x12⟩ := callDiv p
  obtain ⟨pos,left,_⟩ := bounds h
  have hw : s.getReg .x15 = BitVec.ofNat 64 (rcount l (total l-j)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,← div,Nat.mod_eq_of_lt (s.getReg .x15).isLt]
  have divAt : CodeAt (slice 0x151c CODE_divmod_128_64) 0x151c CODE_divmod_128_64 :=
    slice_at (by decide) (by decide) (by decide)
  obtain ⟨u,k,c,_,cost,f,link,q,_,r,regs,mem⟩ :=
    Alias29.Images.Startup.divmod128_64_spec divAt t pt _ _ _ pos
      (right_bound l _) x10 x11 (x12.trans hw)
  have here : CodeAt SignerLog.image 0x151c CODE_divmod_128_64 :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have e := jumpDiv z p e le_rfl
  have f := fromSlice z here (by
    intro w stopped
    rcases stopped with e|e|e <;> rw [e] <;> cases z <;> decide) f
  have val : (s.getReg .x11).toNat + (s.getReg .x12).toNat * 2^64 = v := by
    rw [Nat.add_comm]; exact row.index
  have fit := (s.getMem (ptr (leftBase l) 11 j)).isLt
  rw [row.tab.left hj] at fit
  rw [val,Nat.mod_eq_of_lt (left.trans fit)] at q
  rw [val] at r
  rw [ra,show firstPC l &&& ~~~1#64 = firstPC l by cases l <;> decide] at link
  exact ⟨_,_,_,e.trans f,by omega,link,
    keep.trans ⟨regs _ (by decide),regs _ (by decide),mem⟩,
    ⟨(regs _ (by decide)).trans (x8.trans row.left),
     (regs _ (by decide)).trans (x9.trans row.right),q,r⟩⟩

#print axioms fromSlice
#print axioms divideRow
end Alias29.U2752.SignerLog.Scan.OfferPath
