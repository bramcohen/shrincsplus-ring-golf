import SignLogOfferDivide2752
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

theorem jumpLeft {n c : Nat} (pc : s.pc = firstPC l)
    (run : Steps program s n c t) (le : n ≤ firstCost l) : Travel z s n c t := by
  refine moved z (count := (firstCost l)) (p := firstPC l) run ?_ ?_ ?_ le
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · rw [pc]; cases l <;> decide +kernel

theorem jumpRight {n c : Nat} (pc : s.pc = secondPC l)
    (run : Steps program s n c t) (le : n ≤ 4) : Travel z s n c t := by
  refine moved z (count := 4) (p := secondPC l) run ?_ ?_ ?_ le
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · rw [pc]; cases l <;> decide +kernel

open Uniform2752.Rank (ways half)

def Halves : Prop :=
  ∀ (b w : Nat), (b = 0x10000 ∨ b = 0x28000) →
    ∀ (s : MachineState) (n sum rank out : Nat) (ws : Fin n → Nat),
    (∀ i : Fin n, 0 < i.val → ws i = w) →
    n ≤ 11 → 0 < n → sum ≤ limit b → rank < ways ws sum → rank < 2^64 →
    0x42000 ≤ out → out + 8*n ≤ 0x420b0 → out % 8 = 0 →
    Ordinary b w s → s.pc = 0x20b0 → s.getReg .x10 = BitVec.ofNat 64 rank →
    s.getReg .x11 = ptr b n sum → s.getReg .x13 = BitVec.ofNat 64 out →
    s.getReg .x14 = BitVec.ofNat 64 n → (s.getReg .x1).toNat % 2 = 0 →
    ∃ t k c, Travel z s k c t ∧ c ≤ 10*n + 5*sum + 2 ∧ t.pc = s.getReg .x1 ∧
      t.getReg .x13 = BitVec.ofNat 64 (out+8*n) ∧ t.getReg .x14 = 0 ∧
      (∀ i : Fin n, (t.getMem (BitVec.ofNat 64 (out+i.val*8))).toNat =
        half ws sum rank i) ∧
      (∀ a : Word, a.toNat < out ∨ out+8*n ≤ a.toNat → t.getMem a = s.getMem a) ∧
      (∀ r : Reg, r ∈ [.x1,.x2,.x9,.x19,.x31] → t.getReg r = s.getReg r)

private theorem ordinary_keep (tab : Ordinary (base l) (width l) s)
    (keep : ∀ a : Word, a.toNat < 0x42000 → t.getMem a = s.getMem a) :
    Ordinary (base l) (width l) t := by
  intro n hn i hi
  have lim : limit (base l) ≤ 435 := by cases l <;> decide
  have hb : base l ≤ 0x28000 := by cases l <;> decide
  rw [keep _ (by rw [ptr_nat hb hn (by omega)]; omega)]
  exact tab n hn i hi

theorem bothCalls (body : Halves z) (p : s.pc = firstPC l) (tab : Table l s)
    (regs : Ranks l s j v) (hj : j ≤ total l) (lt : v < block l j) :
    ∃ t d c, Travel z s d c t ∧ c ≤ 2393 ∧ Filled l s t ∧
      ∀ i, (t.getMem (BitVec.ofNat 64 (0x42000+i.val*8))).toNat = digits l j v i := by
  obtain ⟨_,leftOK,rightOK⟩ := bounds lt
  have leftFit := (s.getMem (ptr (leftBase l) 11 j)).isLt
  rw [tab.left hj] at leftFit
  have rightFit := (s.getMem (ptr (base l) (rightN l) (total l-j))).isLt
  rw [tab.right ((Nat.sub_le _ _).trans (total_le l))] at rightFit
  obtain ⟨_,pos,n,b,_,_⟩ := geometry l
  obtain ⟨t,e,pt,rt,a,b10,b11,b13,b14,b19,b9⟩ := callLeft l p
  have e := jumpLeft z p e le_rfl
  rw [regs.left,normal_ptr] at b11
  obtain ⟨u,k,c,f,lf,pu,uu,_,lhs,mem,reg⟩ :=
    body _ _ b t 11 j _ 0x42000 (left l) (left_width l) (by decide) (by decide)
      (hj.trans (total_le l)) leftOK (leftOK.trans leftFit) (by decide) (by decide) (by decide)
      (tab.keep a).ordinary pt (b10.trans regs.quo) b11 b13 b14
      (by rw [rt]; cases l <;> decide)
  obtain ⟨w,g,pw,rw',keep,d10,d11,d13,d14⟩ := callRight l (pu.trans rt)
  have g := jumpRight z (pu.trans rt) g le_rfl
  have table : Ordinary (base l) (width l) w := by
    apply ordinary_keep (l := l) (s := t) (tab.keep a).ordinary
    intro z hz
    rw [keep.mem, mem _ (.inl hz)]
  obtain ⟨x,k',c',h,lh,px,xx,fin,rhs,mem',reg'⟩ :=
    body _ _ b w (rightN l) (total l-j) _ 0x42058 (right l)
      (by rw [right_width]; intros; rfl) n pos ((Nat.sub_le _ _).trans (total_le l)) rightOK
      (rightOK.trans rightFit)
      (by decide) (by omega) (by decide) table pw
      (d10.trans ((reg .x19 (by decide)).trans (b19.trans regs.rem)))
      (d11.trans ((reg .x9 (by decide)).trans (b9.trans regs.right)))
      (d13.trans uu) d14 (by rw [rw']; cases l <;> decide)
  refine ⟨_,_,_,((e.trans f).trans g).trans h,?_,
    ⟨px.trans rw',(reg' _ (by decide)).trans rw',?_,?_,?_,fin,?_⟩,?_⟩
  · have price : firstCost l + 4 + 10*(11+rightN l) + 5*total l + 4 ≤ 2393 := by
      cases l <;> decide
    omega
  · rw [reg' _ (by decide),keep.frame,reg _ (by decide),a.frame]
  · rw [reg' _ (by decide),keep.link,reg _ (by decide),a.link]
  · rw [xx,show 0x42058+8*rightN l = 0x42000+8*(11+rightN l) by omega]
  · intro z hz
    rw [mem' _ (by omega),keep.mem,mem _ (by omega),a.mem]
  · intro i
    unfold digits
    cases i using Fin.addCases with
    | left i =>
      rw [Fin.append_left, Fin.val_castAdd,mem' _ (Or.inl (by
        rw [BitVec.toNat_ofNat]; omega)),keep.mem]
      exact lhs i
    | right i =>
      rw [Fin.append_right, Fin.val_natAdd,
        show 0x42000 + (11+i.val)*8 = 0x42058+i.val*8 by omega]
      exact rhs i

/-- All three hits use the unranked word from the same reference decoder.
The cost includes search, division, calls and both half bodies. -/
theorem decodeRows (body : Halves z) (l : Level) (pc : s.pc = l.splitPC) (tab : Table l s)
    (x8 : s.getReg .x8 = l.left) (x9 : s.getReg .x9 = l.right) (v : pair s = r)
    (small : r < newNX l.idx) :
    ∃ t d c, Travel z s d c t ∧ c ≤ 3070 + 20*(selected l r).1 ∧
      Filled l s t ∧ UpperDecode.Output l t r := by
  obtain ⟨w,_,_,f,le,pw,a,endRow,div⟩ := findRow z pc (start tab x8 x9 v) small
  obtain ⟨hj,lt,_⟩ := selected_spec small
  obtain ⟨x,_,_,g,lg,px,b,regs⟩ := divideRow z pw endRow div hj lt
  have keep := a.trans b
  obtain ⟨t,_,_,h,lh,z,out⟩ := bothCalls z body px (tab.keep keep) regs hj lt
  exact ⟨_,_,_,(f.trans g).trans h,by omega,
    ⟨z.pc,z.returnPC,z.frame.trans keep.frame,z.link.trans keep.link,z.finish,z.remaining,
      fun i hi => (z.mem i hi).trans (keep.mem i)⟩,output out⟩

#print axioms decodeRows
end Alias29.U2752.SignerLog.Scan.OfferPath
