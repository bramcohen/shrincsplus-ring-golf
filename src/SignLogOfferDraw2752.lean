import SignLogOfferBack2752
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

open OfferUpper
open OfferZero (Saved input pair)
open Uniform2752.CountScreen
open Uniform2753.CountScreen.Rates (hits)

structure Travel (z : Layer) (s : MachineState) (n c : Nat) (t : MachineState) : Prop where
  bound : n ≤ c
  steps : Steps SignerLog.image s n c t
  run : Quiet SignerLog.image (stop z) s t n

theorem Travel.trans {z : Layer} {k n c d : Nat}
    (a : Travel z s n c t) (b : Travel z t k d u) : Travel z s (n+k) (c+d) u :=
  ⟨Nat.add_le_add a.bound b.bound,a.steps.trans b.steps,Offers.combine a.run b.run⟩

def segment (p : Word) (n : Nat) : Walk.Blocks := [(p,region p n)]

theorem moved {n c k count : Nat} {p : Word} (run : Steps program s n c t)
    (src : Walk.Placed program (segment p count))
    (dst : Walk.Placed SignerLog.image (segment p count))
    (ok : Walk.short (segment p count) k s.pc) (bound : n ≤ k) :
    Travel z s n c t :=
  let both := Walk.shorter z src dst ok run bound
  ⟨run.le_cycles,both.1,both.2⟩

theorem estimate {n c : Nat} (pc : s.pc = l.entry)
    (run : Steps program s n c t) (le : n ≤ 46) : Travel z s n c t := by
  refine moved z (count := 58) (p := l.entry) run ?_ ?_ ?_ le
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · rw [pc]; cases l <;> decide +kernel

theorem compareCut {n c : Nat} (pc : s.pc = l.entry + 184)
    (run : Steps program s n c t) (le : n ≤ 5) : Travel z s n c t := by
  refine moved z (count := 5) (p := l.entry + 184) run ?_ ?_ ?_ le
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · rw [pc]; cases l <;> decide +kernel

theorem compareTarget {n c : Nat} (pc : s.pc = l.entry + 204)
    (run : Steps program s n c t) (le : n ≤ 5) : Travel z s n c t := by
  refine moved z (count := 5) (p := l.entry + 204) run ?_ ?_ ?_ le
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · rw [pc]; cases l <;> decide +kernel

theorem refuse {n c : Nat} (pc : s.pc = l.entry + 224)
    (run : Steps program s n c t) (le : n ≤ 2) : Travel z s n c t := by
  refine moved z (count := 2) (p := l.entry + 224) run ?_ ?_ ?_ le
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · rw [pc]; cases l <;> decide +kernel

theorem beginSplit {n c : Nat} (pc : s.pc = l.entry + 232)
    (run : Steps program s n c t) (le : n ≤ 5) : Travel z s n c t := by
  refine moved z (count := 5) (p := l.entry + 232) run ?_ ?_ ?_ le
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · rw [pc]; cases l <;> decide +kernel

private theorem cutoff (p : s.pc = l.entry + 184) :
    ∃ t, Steps program s 5 5 t ∧ (t.pc =
      if !(s.getReg .x6).ult (BitVec.ofNat 64 (hits * newCT l.idx))
        then l.entry + 224 else l.entry + 204) ∧
      Kept s t ∧ pair t = pair s ∧ t.getReg .x6 = s.getReg .x6 := by
  cases l
  · exact ⟨_,symRun_sound cut1 (at_region 0x2748 5 (by decide) (by decide) (by decide))
      s p True.intro,rfl,⟨rfl,rfl,rfl,fun _ => rfl⟩,rfl,rfl⟩
  · exact ⟨_,symRun_sound cut2 (at_region 0x2d10 5 (by decide) (by decide) (by decide))
      s p True.intro,rfl,⟨rfl,rfl,rfl,fun _ => rfl⟩,rfl,rfl⟩
  · exact ⟨_,symRun_sound cut3 (at_region 0x326c 5 (by decide) (by decide) (by decide))
      s p True.intro,rfl,⟨rfl,rfl,rfl,fun _ => rfl⟩,rfl,rfl⟩

private theorem checkCarry (p : s.pc = l.entry + 204) (base : s.getReg .x2 = 0x18d0) :
    ∃ t, Steps program s 5 8 t ∧ (t.pc =
      if rv64_remu (s.getReg .x6) (BitVec.ofNat 64 (newCT l.idx)) ==
        s.getMem (s.getReg .x2 + 32) then l.entry + 232 else l.entry + 224) ∧
      Kept s t ∧ pair t = pair s := by
  cases l
  · exact ⟨_,symRun_sound carry1 (at_region 0x275c 5 (by decide) (by decide) (by decide))
      s p (by
        simp only [Result.obligs,carry1.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]
        decide),rfl,⟨rfl,rfl,rfl,fun _ => rfl⟩,rfl⟩
  · exact ⟨_,symRun_sound carry2 (at_region 0x2d24 5 (by decide) (by decide) (by decide))
      s p (by
        simp only [Result.obligs,carry2.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]
        decide),rfl,⟨rfl,rfl,rfl,fun _ => rfl⟩,rfl⟩
  · exact ⟨_,symRun_sound carry3 (at_region 0x3280 5 (by decide) (by decide) (by decide))
      s p (by
        simp only [Result.obligs,carry3.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]
        decide),rfl,⟨rfl,rfl,rfl,fun _ => rfl⟩,rfl⟩

private theorem threshold (p : s.pc = l.entry + 184) :
    ∃ t, Steps program s 5 5 t ∧ (t.pc =
      if (s.getReg .x6).toNat < hits * newCT l.idx then l.entry + 204 else l.entry + 224) ∧
      Kept s t ∧ pair t = pair s ∧ t.getReg .x6 = s.getReg .x6 := by
  obtain ⟨u,h,pu,k,r,q⟩ := cutoff p
  have e : (BitVec.ofNat 64 (hits * newCT l.idx)).toNat = hits * newCT l.idx := by
    cases l <;> decide
  refine ⟨_,h,?_,k,r,q⟩
  by_cases lt : (s.getReg .x6).toNat < hits * newCT l.idx <;>
    simp only [pu,BitVec.ult,e,lt,decide_true,decide_false,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_true,if_false]

private theorem target (p : s.pc = l.entry + 204) (base : s.getReg .x2 = 0x18d0) :
    ∃ t, Steps program s 5 8 t ∧ (t.pc =
      if (s.getReg .x6).toNat % newCT l.idx = (s.getMem 0x18f0).toNat
      then l.entry + 232 else l.entry + 224) ∧ Kept s t ∧ pair t = pair s := by
  obtain ⟨u,h,pu,k,r⟩ := checkCarry p base
  have e : (rv64_remu (s.getReg .x6) (BitVec.ofNat 64 (newCT l.idx))).toNat =
      (s.getReg .x6).toNat % newCT l.idx := by cases l <;> exact BitVec.toNat_umod
  refine ⟨_,h,?_,k,r⟩
  simp only [pu,base,show (0x18d0:Word)+32 = 0x18f0 from rfl,beq_iff_eq,
    ← BitVec.toNat_inj,e]

private theorem miss (p : s.pc = l.entry + 224) :
    ∃ t, Steps program s 2 2 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      Kept s t ∧ t.getReg .x10 = 0 := by
  have f : fetch program s = some (.base (.ADDI .x10 .x0 0)) :=
    ((no l).fetch s p).trans rfl
  have a : Steps program s 1 1 ((s.setReg .x10 0).setPC (s.pc + 4)) :=
    .step f rfl (.refl _)
  have b := Steps.of_ret (no l) 1 rfl ((s.setReg .x10 0).setPC (s.pc + 4)) (by
    change s.pc + 4 = _; rw [p]; rfl)
  exact ⟨_,a.trans b,rfl,⟨rfl,rfl,rfl,fun _ => rfl⟩,rfl⟩

private theorem setup (p : t.pc = l.entry + 232) (k : Kept s t)
    (r : pair t = rank l s) :
    ∃ u, Steps program t 5 5 u ∧ Saved s u ∧ Split l s u := by
  cases l
  · exact ⟨_,symRun_sound hit1 (at_region 0x2778 5 (by decide) (by decide) (by decide))
      t p True.intro,⟨k.link,k.frame,k.mem⟩,rfl,rfl,rfl,k.link,r⟩
  · exact ⟨_,symRun_sound hit2 (at_region 0x2d40 5 (by decide) (by decide) (by decide))
      t p True.intro,⟨k.link,k.frame,k.mem⟩,rfl,rfl,rfl,k.link,r⟩
  · exact ⟨_,symRun_sound hit3 (at_region 0x329c 5 (by decide) (by decide) (by decide))
      t p True.intro,⟨k.link,k.frame,k.mem⟩,rfl,rfl,rfl,k.link,r⟩

theorem draw (p : s.pc = l.entry) (src : s.getReg .x12 = 0x4040)
    (base : s.getReg .x2 = 0x18d0) :
    ∃ t d c, Travel z s d c t ∧ d ≤ c ∧ c ≤ 76 ∧ Saved s t ∧
      ((¬ Match l s ∧ c ≤ 73 ∧ (d + 12 = c ∨ d + 15 = c) ∧
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = 0 ∧
        t.getReg .x31 = s.getReg .x31) ∨
       (Match l s ∧ d + 15 = c ∧ Split l s t)) := by
  obtain ⟨t,d,c,e,delta,le,pc,a,q,r⟩ := divide p src
  obtain ⟨u,f,p',b,r',q'⟩ := threshold pc
  have e := estimate z p e (by omega)
  have f := compareCut z pc f le_rfl
  have cond : quotient l s < hits * newCT l.idx ↔ (input s).toNat < Draw.cutoff l.idx :=
    Nat.div_lt_iff_lt_mul (Draw.widths _ l.lt).1
  rw [q,if_congr cond rfl rfl] at p'
  have keep := a.trans b
  split at p'
  · rename_i lt
    obtain ⟨v,g,pv,y,vr⟩ := target p' (keep.frame.trans base)
    have g := compareTarget z p' g le_rfl
    rw [q',q,keep.mem] at pv
    have hand := keep.trans y
    split at pv
    · rename_i eq
      obtain ⟨w,j,save,out⟩ := setup pv hand (vr.trans (r'.trans r))
      exact ⟨_,_,_,((e.trans f).trans g).trans (beginSplit z pv j le_rfl),by omega,by omega,save,
        Or.inr ⟨⟨lt,eq⟩,by omega,out⟩⟩
    · rename_i ne
      obtain ⟨w,j,ww,save,zero⟩ := miss pv
      rw [hand.link] at ww
      have j := refuse z pv j le_rfl
      have z := hand.trans save
      exact ⟨_,_,_,((e.trans f).trans g).trans j,by omega,by omega,⟨z.link,z.frame,z.mem⟩,
        Or.inl ⟨fun hm => ne hm.2,by omega,Or.inr (by omega),ww,zero,z.caller⟩⟩
  · rename_i bad
    obtain ⟨w,j,ww,save,zero⟩ := miss p'
    rw [keep.link] at ww
    have j := refuse z p' j le_rfl
    have z := keep.trans save
    exact ⟨_,_,_,(e.trans f).trans j,by omega,by omega,⟨z.link,z.frame,z.mem⟩,
      Or.inl ⟨fun hm => bad hm.1,by omega,Or.inl (by omega),ww,zero,z.caller⟩⟩

end Alias29.U2752.SignerLog.Scan.OfferPath
