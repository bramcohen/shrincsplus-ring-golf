import SignOfferZeroRow

/-! The split row provides a nonzero divisor that fits the preconditions
of the 128-by-64 subroutine. Both resulting ranks fit a machine word. -/
namespace Alias29.U2752.Signer.OfferZero
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

variable {s t u : MachineState} {pc : Word} {n : Nat}
variable {j v : Nat}

private theorem callDiv (p : s.pc = 0x2268) :
    ∃ t, Steps program s 4 4 t ∧ t.pc = 0x151c ∧ t.getReg .x1 = 0x2278 ∧
      Kept s t ∧ t.getReg .x8 = s.getReg .x8 ∧ t.getReg .x9 = s.getReg .x9 ∧
      t.getReg .x10 = s.getReg .x11 ∧ t.getReg .x11 = s.getReg .x12 ∧
      t.getReg .x12 = s.getReg .x15 := by
  have e := symRun_reloc prepareDiv rfl (at_region 0x2268 3 (by decide) (by decide)
    (by decide)) s p True.intro
  have h := at_region 0x2274 1 (by decide) (by decide) (by decide)
  have f := Steps.of_jal_ra (off := 0x1ff2a8#21)
    ((h.fetch (prepareDiv.res.st.toState s 0x2274) rfl).trans rfl)
  have jump : (0x2274:Word) + signExtend21 0x1ff2a8#21 = 0x151c := by decide +kernel
  exact ⟨_,e.trans f,jump,rfl,⟨rfl,rfl,fun _ => rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

structure Ranks (s : MachineState) (j v : Nat) : Prop where
  left : s.getReg .x8 = ptr 11 j
  right : s.getReg .x9 = ptr 10 (435-j)
  quo : s.getReg .x10 = BitVec.ofNat 64 (v / count 10 (435-j))
  rem : s.getReg .x12 = BitVec.ofNat 64 (v % count 10 (435-j))

theorem bounds (h : v < block j) :
    0 < count 10 (435-j) ∧ v / count 10 (435-j) < count 11 j ∧
    v % count 10 (435-j) < count 10 (435-j) := by
  unfold block at h
  have pos : 0 < count 10 (435-j) := Nat.pos_of_ne_zero (by
    intro z; rw [z, Nat.mul_zero] at h; omega)
  exact ⟨pos,(Nat.div_lt_iff_lt_mul pos).mpr h,Nat.mod_lt _ pos⟩

theorem splitDiv (p : s.pc = 0x2268) (row : Row s j v)
    (div : (s.getReg .x15).toNat = count 10 (435-j))
    (hj : j ≤ 435) (h : v < block j) :
    ∃ t d c, Steps program s d c t ∧ c ≤ 658 ∧ t.pc = 0x2278 ∧
      Kept s t ∧ Ranks t j v := by
  obtain ⟨t,e,pt,ra,keep,x8,x9,x10,x11,x12⟩ := callDiv p
  obtain ⟨pos,left,_⟩ := bounds h
  have hw : s.getReg .x15 = BitVec.ofNat 64 (count 10 (435-j)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,← div,Nat.mod_eq_of_lt (s.getReg .x15).isLt]
  obtain ⟨u,k,c,_,cost,f,link,q,_,r,regs,mem⟩ :=
    Alias29.Images.Startup.divmod128_64_spec divAt t pt _ _ _ pos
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
    ∃ t, Steps program s 5 5 t ∧ t.pc = 0x20b0 ∧ t.getReg .x1 = 0x228c ∧
      Kept s t ∧ t.getReg .x10 = s.getReg .x10 ∧ t.getReg .x11 = s.getReg .x8 ∧
      t.getReg .x13 = 0x42000 ∧ t.getReg .x14 = 11 ∧
      t.getReg .x19 = s.getReg .x12 ∧ t.getReg .x9 = s.getReg .x9 := by
  have e := symRun_reloc prepareLeft rfl (at_region 0x2278 4 (by decide) (by decide)
    (by decide)) s p True.intro
  have h := at_region 0x2288 1 (by decide) (by decide) (by decide)
  have f := Steps.of_jal_ra (off := 0x1ffe28#21)
    ((h.fetch (prepareLeft.res.st.toState s 0x2288) rfl).trans rfl)
  have jump : (0x2288:Word) + signExtend21 0x1ffe28#21 = 0x20b0 := by decide +kernel
  exact ⟨_,e.trans f,jump,rfl,⟨rfl,rfl,fun _ => rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem callRight (p : s.pc = 0x228c) :
    ∃ t, Steps program s 4 4 t ∧ t.pc = 0x20b0 ∧ t.getReg .x1 = 0x229c ∧
      Kept s t ∧ t.getReg .x10 = s.getReg .x19 ∧ t.getReg .x11 = s.getReg .x9 ∧
      t.getReg .x13 = s.getReg .x13 ∧ t.getReg .x14 = 10 := by
  have e := symRun_reloc prepareRight rfl (at_region 0x228c 3 (by decide)
    (by decide) (by decide)) s p True.intro
  have h := at_region 0x2298 1 (by decide) (by decide) (by decide)
  have f := Steps.of_jal_ra (off := 0x1ffe18#21)
    ((h.fetch (prepareRight.res.st.toState s 0x2298) rfl).trans rfl)
  have jump : (0x2298:Word) + signExtend21 0x1ffe18#21 = 0x20b0 := by decide +kernel
  exact ⟨_,e.trans f,jump,rfl,⟨rfl,rfl,fun _ => rfl⟩,rfl,rfl,rfl,rfl⟩

def digits (j v : Nat) : Fin (11+10) → Nat :=
  let q := count 10 (435-j)
  Fin.append (half (fun _ : Fin 11 => 54) j (v/q))
    (half (fun _ : Fin 10 => 54) (435-j) (v%q))

def Output (t : MachineState) (d : Fin (11+10) → Nat) : Prop :=
  ∀ i, (t.getMem (BitVec.ofNat 64 (0x42000 + i.val*8))).toNat = d i

structure Filled (s t : MachineState) : Prop where
  pc : t.pc = 0x229c
  returnPC : t.getReg .x1 = 0x229c
  frame : t.getReg .x2 = s.getReg .x2
  link : t.getReg .x31 = s.getReg .x31
  finish : t.getReg .x13 = 0x420a8
  remaining : t.getReg .x14 = 0
  mem : ∀ a : Word, a.toNat < 0x42000 ∨ 0x420a8 ≤ a.toNat → t.getMem a = s.getMem a

theorem calls (body : Half) (p : s.pc = 0x2278) (tab : Table s)
    (regs : Ranks s j v) (hj : j ≤ 435) (lt : v < block j) :
    ∃ t d c, Steps program s d c t ∧ c ≤ 2398 ∧ Filled s t ∧ Output t (digits j v) := by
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

end Alias29.U2752.Signer.OfferZero
