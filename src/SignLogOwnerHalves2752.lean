import SignLogOwnerShort2752
import SignOfferZero

/-! See docs/reduction/SignLogOwnerFirstPass2752.md. -/
namespace Alias29.U2752.Signer.OfferZero.Capped
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

open Uniform2752.Rank (half)
def Half : Prop :=
  ∀ (s : MachineState) (n sum rank out : Nat),
    n ≤ 11 → 0 < n → sum ≤ 435 → rank < count n sum →
    0x42000 ≤ out → out + 8*n ≤ 0x420a8 → out % 8 = 0 →
    Table s → s.pc = 0x20b0 → s.getReg .x10 = BitVec.ofNat 64 rank →
    s.getReg .x11 = ptr n sum → s.getReg .x13 = BitVec.ofNat 64 out →
    s.getReg .x14 = BitVec.ofNat 64 n → (s.getReg .x1).toNat % 2 = 0 →
    ∃ t k c, Steps SignerLog.image s k c t ∧ c ≤ 10*n + 5*sum + 2 ∧ t.pc = s.getReg .x1 ∧
      t.getReg .x13 = BitVec.ofNat 64 (out+8*n) ∧ t.getReg .x14 = 0 ∧
      (∀ i : Fin n, (t.getMem (BitVec.ofNat 64 (out+i.val*8))).toNat =
        half (fun _ : Fin n => 54) sum rank i) ∧
      (∀ a : Word, a.toNat < out ∨ out+8*n ≤ a.toNat → t.getMem a = s.getMem a) ∧
      (∀ r : Reg, r ∈ [.x1,.x2,.x9,.x19,.x31] → t.getReg r = s.getReg r)

theorem decode : Half := by
  intro s n sum rank out hn pos hs valid low high aligned h pc r p dst len ret
  have small : rank < 2^64 := by
    rw [← h n hn sum hs] at valid
    exact valid.trans (BitVec.isLt _)
  have atHalf : CodeAt SignerLog.image 0x20b0 HalfDecode.code :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  obtain ⟨t,steps,rest⟩ := HalfUpper.run_at atHalf 0x28000 54 (.inr rfl) s n sum rank out
    (fun _ => 54) (fun _ _ => rfl) hn pos hs valid small low (by omega) aligned h pc r p dst len ret
  exact ⟨t,_,_,steps,le_rfl,rest⟩

private theorem currentDiv : CodeAt SignerLog.image 0x151c Alias29.Images.Startup.CODE_divmod_128_64 :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

variable {s t u : MachineState} {pc : Word} {n : Nat}
variable {j v : Nat}

private theorem callDiv (p : s.pc = 0x2268) :
    ∃ t, Steps SignerLog.image s 4 4 t ∧ t.pc = 0x151c ∧ t.getReg .x1 = 0x2278 ∧
      Kept s t ∧ t.getReg .x8 = s.getReg .x8 ∧ t.getReg .x9 = s.getReg .x9 ∧
      t.getReg .x10 = s.getReg .x11 ∧ t.getReg .x11 = s.getReg .x12 ∧
      t.getReg .x12 = s.getReg .x15 := by
  have e := symRun_reloc prepareDiv rfl ((show CodeAt SignerLog.image 0x2268 (region 0x2268 3) from
    CodeAt.of_take (by decide) (by decide) (by decide) rfl)) s p True.intro
  have h := (show CodeAt SignerLog.image 0x2274 (region 0x2274 1) from
    CodeAt.of_take (by decide) (by decide) (by decide) rfl)
  have f := Steps.of_jal_ra (off := 0x1ff2a8#21)
    ((h.fetch (prepareDiv.res.st.toState s 0x2274) rfl).trans rfl)
  have jump : (0x2274:Word) + signExtend21 0x1ff2a8#21 = 0x151c := by decide +kernel
  exact ⟨_,e.trans f,jump,rfl,⟨rfl,rfl,fun _ => rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem splitDiv (p : s.pc = 0x2268) (row : Row s j v)
    (div : (s.getReg .x15).toNat = count 10 (435-j))
    (hj : j ≤ 435) (h : v < block j) :
    ∃ t d c, Steps SignerLog.image s d c t ∧ c ≤ 658 ∧ t.pc = 0x2278 ∧
      Kept s t ∧ Ranks t j v := by
  obtain ⟨t,e,pt,ra,keep,x8,x9,x10,x11,x12⟩ := callDiv p
  obtain ⟨pos,left,_⟩ := bounds h
  have hw : s.getReg .x15 = BitVec.ofNat 64 (count 10 (435-j)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,← div,Nat.mod_eq_of_lt (s.getReg .x15).isLt]
  obtain ⟨u,k,c,_,cost,f,link,q,_,r,regs,mem⟩ :=
    Alias29.Images.Startup.divmod128_64_spec currentDiv t pt _ _ _ pos
      (right_bound _) x10 x11 (x12.trans hw)
  have val : (s.getReg .x11).toNat + (s.getReg .x12).toNat * 2^64 = v := by
    rw [Nat.add_comm]; exact row.index
  have fit := (s.getMem (ptr 11 j)).isLt
  rw [row.tab _ (by decide) _ hj] at fit
  rw [val,Nat.mod_eq_of_lt (left.trans fit)] at q
  rw [val] at r
  rw [ra] at link
  exact ⟨_,_,_,e.trans f,by omega,link,
    keep.trans ⟨regs _ (by decide),regs _ (by decide),mem⟩,
    ⟨(regs _ (by decide)).trans (x8.trans row.left),
     (regs _ (by decide)).trans (x9.trans row.right),q,r⟩⟩

/-! The two calls to the same digit routine. The left call must preserve
the right pointer, the saved remainder and the table for the right call. -/

open Uniform2752.Rank (half)

private theorem callLeft (p : s.pc = 0x2278) :
    ∃ t, Steps SignerLog.image s 5 5 t ∧ t.pc = 0x20b0 ∧ t.getReg .x1 = 0x228c ∧
      Kept s t ∧ t.getReg .x10 = s.getReg .x10 ∧ t.getReg .x11 = s.getReg .x8 ∧
      t.getReg .x13 = 0x42000 ∧ t.getReg .x14 = 11 ∧
      t.getReg .x19 = s.getReg .x12 ∧ t.getReg .x9 = s.getReg .x9 := by
  have e := symRun_reloc prepareLeft rfl ((show CodeAt SignerLog.image 0x2278 (region 0x2278 4) from
    CodeAt.of_take (by decide) (by decide) (by decide) rfl)) s p True.intro
  have h := (show CodeAt SignerLog.image 0x2288 (region 0x2288 1) from
    CodeAt.of_take (by decide) (by decide) (by decide) rfl)
  have f := Steps.of_jal_ra (off := 0x1ffe28#21)
    ((h.fetch (prepareLeft.res.st.toState s 0x2288) rfl).trans rfl)
  have jump : (0x2288:Word) + signExtend21 0x1ffe28#21 = 0x20b0 := by decide +kernel
  exact ⟨_,e.trans f,jump,rfl,⟨rfl,rfl,fun _ => rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem callRight (p : s.pc = 0x228c) :
    ∃ t, Steps SignerLog.image s 4 4 t ∧ t.pc = 0x20b0 ∧ t.getReg .x1 = 0x229c ∧
      Kept s t ∧ t.getReg .x10 = s.getReg .x19 ∧ t.getReg .x11 = s.getReg .x9 ∧
      t.getReg .x13 = s.getReg .x13 ∧ t.getReg .x14 = 10 := by
  have e := symRun_reloc prepareRight rfl ((show CodeAt SignerLog.image 0x228c (region 0x228c 3) from
    CodeAt.of_take (by decide) (by decide) (by decide) rfl)) s p True.intro
  have h := (show CodeAt SignerLog.image 0x2298 (region 0x2298 1) from
    CodeAt.of_take (by decide) (by decide) (by decide) rfl)
  have f := Steps.of_jal_ra (off := 0x1ffe18#21)
    ((h.fetch (prepareRight.res.st.toState s 0x2298) rfl).trans rfl)
  have jump : (0x2298:Word) + signExtend21 0x1ffe18#21 = 0x20b0 := by decide +kernel
  exact ⟨_,e.trans f,jump,rfl,⟨rfl,rfl,fun _ => rfl⟩,rfl,rfl,rfl,rfl⟩

theorem calls (body : Half) (p : s.pc = 0x2278) (tab : Table s)
    (regs : Ranks s j v) (hj : j ≤ 435) (lt : v < block j) :
    ∃ t d c, Steps SignerLog.image s d c t ∧ c ≤ 2398 ∧ Filled s t ∧ Output t (digits j v) := by
  obtain ⟨_,l,r⟩ := bounds lt
  obtain ⟨t,e,pt,rt,a,b10,b11,b13,b14,b19,b9⟩ := callLeft p
  obtain ⟨u,k,c,f,lf,pu,uu,_,left,mem,reg⟩ :=
    body t 11 j _ 0x42000 (by decide) (by decide) hj l (by decide) (by decide)
      (by decide) (a.table tab) pt (b10.trans regs.quo) (b11.trans regs.left)
      b13 b14 (by rw [rt]; decide)
  have table : Table u := by
    intro n hn i hi
    rw [mem _ (Or.inl (by rw [ptr_nat hn hi]; omega)),a.mem]
    exact tab n hn i hi
  obtain ⟨w,g,pw,rw',b,d10,d11,d13,d14⟩ := callRight (pu.trans rt)
  obtain ⟨x,k',c',h,lh,px,xx,fin,right,mem',reg'⟩ :=
    body w 10 (435-j) _ 0x42058 (by decide) (by decide) (by omega) r
      (by decide) (by decide) (by decide) (b.table table) pw
      (d10.trans ((reg .x19 (by decide)).trans (b19.trans regs.rem)))
      (d11.trans ((reg .x9 (by decide)).trans (b9.trans regs.right)))
      (d13.trans uu) d14 (by rw [rw']; decide)
  refine ⟨_,_,_,((e.trans f).trans g).trans h,by omega,
    ⟨px.trans rw',(reg' _ (by decide)).trans rw',?_,?_,xx,fin,?_⟩,?_⟩
  · rw [reg' _ (by decide),b.frame,reg _ (by decide),a.frame]
  · rw [reg' _ (by decide),b.link,reg _ (by decide),a.link]
  · intro z hz
    rw [mem' _ (by omega),b.mem,mem _ (by omega),a.mem]
  · intro i
    unfold digits
    cases i using Fin.addCases with
    | left i =>
      rw [Fin.append_left, Fin.val_castAdd,mem' _ (Or.inl (by
        rw [BitVec.toNat_ofNat]; omega)),b.mem]
      exact left i
    | right i =>
      rw [Fin.append_right, Fin.val_natAdd,
        show 0x42000 + (11+i.val)*8 = 0x42058+i.val*8 by omega]
      exact right i

#print axioms decode
#print axioms splitDiv
#print axioms calls
end Alias29.U2752.Signer.OfferZero.Capped
