import SignOfferZeroDraw
import SignHalf2752

/-! The shared HT0 decoder supplies the half contract. The two callers use
disjoint output buffers. Each must retain the other half and the table. -/
namespace Alias29.U2752.Signer.OfferZero
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

open Uniform2752.Rank (ways half)

export HalfDecode (ptr count Table Half)

/-! One iteration of the split-table search. Products and comparisons use
both limbs. The zero-count case goes to the next row without changing the rank. -/

open DrawResidual (words)
variable {s t u : MachineState} {pc : Word} {n : Nat}
variable {j v : Nat}

structure Kept (s t : MachineState) : Prop where
  frame : t.getReg .x2 = s.getReg .x2
  link : t.getReg .x31 = s.getReg .x31
  mem : ∀ a, t.getMem a = s.getMem a

theorem Kept.trans (a : Kept s t) (b : Kept t u) : Kept s u :=
  ⟨b.frame.trans a.frame,b.link.trans a.link,fun p => (b.mem p).trans (a.mem p)⟩

theorem Kept.table (a : Kept s t) (tab : Table s) : Table t := by
  intro k hk i hi
  rw [a.mem]
  exact tab k hk i hi

theorem ptr_nat {k : Nat} (hk : k ≤ 11) (hj : j ≤ 435) :
    (ptr k j).toNat = 0x28200 + k*8192 + j*8 := by
  rw [ptr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem ptr_valid {k : Nat} (hk : k ≤ 11) (hj : j ≤ 435) :
    accessValid (ptr k j) 8 = true := by
  apply accessValid_of_nat
  · rw [ptr_nat hk hj]; unfold MEMORY_BYTES; omega
  · rw [ptr_nat hk hj]; omega

private theorem prod (x y : Word) : words (rv64_mulhu x y) (x*y) = x.toNat * y.toNat := by
  have t := DrawResidual.product_words x 0 y
  have e : words 0 y = y.toNat := Nat.zero_add _
  have sm : x.toNat * y.toNat < 2^128 := BitVec.toNat_mul_toNat_lt
  rw [e,Nat.mod_eq_of_lt sm,
    show x * (0:Word) = 0#64 from BitVec.mul_zero, BitVec.add_zero] at t
  exact t

def block (j : Nat) := count 11 j * count 10 (435-j)

structure Row (s : MachineState) (j v : Nat) : Prop where
  tab : Table s
  left : s.getReg .x8 = ptr 11 j
  right : s.getReg .x9 = ptr 10 (435-j)
  index : pair s = v

theorem start (p : s.pc = 0x221c) (tab : Table s) :
    ∃ t, Steps program s 5 5 t ∧ t.pc = 0x2230 ∧ Row t 0 (pair s) ∧
      t.getReg .x31 = s.getReg .x1 ∧ t.getReg .x2 = s.getReg .x2 ∧
      ∀ a, t.getMem a = s.getMem a := by
  have e := symRun_reloc hit rfl (at_region 0x221c 5 (by decide) (by decide)
    (by decide)) s p True.intro
  exact ⟨_,e,rfl,⟨fun k hk i hi => tab k hk i hi,rfl,rfl,rfl⟩,rfl,rfl,fun _ => rfl⟩

private theorem load (p : s.pc = 0x2230) (row : Row s j v) (hj : j ≤ 435) :
    ∃ t, Steps program s 4 10 t ∧ t.pc = 0x2240 ∧ Kept s t ∧ Row t j v ∧
      words (t.getReg .x28) (t.getReg .x7) = block j ∧
      (t.getReg .x15).toNat = count 10 (435-j) := by
  have l : accessValid (s.getReg .x8) 8 = true := by
    rw [row.left]; exact ptr_valid (by decide) hj
  have r : accessValid (s.getReg .x9) 8 = true := by
    rw [row.right]; exact ptr_valid (by decide) (by omega)
  have e := symRun_reloc bucket rfl (at_region 0x2230 4 (by decide) (by decide)
    (by decide)) s p (by
      simpa [Result.obligs,bucket.res,Oblig.all,Oblig.holds,Addr.eval,E.eval] using And.intro r l)
  refine ⟨_,e,rfl,⟨rfl,rfl,fun _ => rfl⟩,
    ⟨fun k hk i hi => row.tab k hk i hi,row.left,row.right,row.index⟩,?_,?_⟩
  · change words (rv64_mulhu (s.getMem (s.getReg .x8)) (s.getMem (s.getReg .x9)))
      (s.getMem (s.getReg .x8) * s.getMem (s.getReg .x9)) = _
    rw [prod,row.left,row.right,row.tab _ (by decide) _ hj,row.tab _ (by decide) _ (by omega)]
    rfl
  · change (s.getMem (s.getReg .x9)).toNat = _
    rw [row.right]
    exact row.tab _ (by decide) _ (by omega)

theorem test (p : s.pc = 0x2230) (row : Row s j v) (hj : j ≤ 435) :
    ∃ t d c, Steps program s d c t ∧ c ≤ 13 ∧
      t.pc = (if v < block j then 0x2268 else 0x224c) ∧ Kept s t ∧ Row t j v ∧
      words (t.getReg .x28) (t.getReg .x7) = block j ∧
      (t.getReg .x15).toNat = count 10 (435-j) := by
  obtain ⟨t,e,pc,k,h,x,y⟩ := load p row hj
  obtain ⟨n,hn,f⟩ := rowBranches.run pc
  rw [x,h.index] at f
  exact ⟨_,_,_,e.trans f,by omega,rfl,⟨k.frame,k.link,k.mem⟩,
    ⟨fun a b c d => h.tab a b c d,h.left,h.right,h.index⟩,x,y⟩

private theorem ptr_succ (k i : Nat) : ptr k i + 8 = ptr k (i+1) := by
  unfold ptr
  rw [show 0x28200+k*8192+(i+1)*8 = 0x28200+k*8192+i*8+8 by omega]
  exact (BitVec.ofNat_add ..).symm

theorem skip (p : s.pc = 0x224c) (row : Row s j v) (hj : j < 435)
    (x : words (s.getReg .x28) (s.getReg .x7) = block j) (ge : block j ≤ v) :
    ∃ t, Steps program s 7 7 t ∧ t.pc = 0x2230 ∧ Kept s t ∧ Row t (j+1) (v - block j) := by
  have e := symRun_reloc advance rfl (at_region 0x224c 7 (by decide) (by decide)
    (by decide)) s p True.intro
  have next : ptr 10 (435-j) = ptr 10 (435-(j+1)) + 8 := by
    rw [ptr_succ,show 435-(j+1)+1 = 435-j by omega]
  refine ⟨_,e,rfl,⟨rfl,rfl,fun _ => rfl⟩,⟨fun a b c d => row.tab a b c d,?_,?_,?_⟩⟩
  · change s.getReg .x8 + 8 = _
    rw [row.left,ptr_succ]
  · change s.getReg .x9 + 18446744073709551608#64 = _
    rw [row.right,next,BitVec.add_assoc,show (8:Word) + 18446744073709551608#64 = 0#64 from rfl,
        BitVec.add_zero]
  · exact subtractPair (s:=s) (a:=s.getReg .x28) (b:=s.getReg .x7)
      (by rw [row.index,x,Nat.add_sub_of_le ge])

/-! The split search terminates at the sum and residual rank returned by
the reference decoder, with an instruction bound linear in that sum. -/

open Finset
open Uniform2752.CountScreen (newNX layer counts)
open Uniform2752

variable {r : Nat}

def selected (r : Nat) := Rank.seek block 436 r

theorem widths_zero : (layer 0).widths = (fun _ : Fin 21 => 54) := by
  funext i
  exact Uniform2752.CountScreen.geometry.2.2 0 (by decide) i

theorem selected_spec (small : r < newNX 0) :
    (selected r).1 ≤ 435 ∧ (selected r).2 < block (selected r).1 ∧
      (∑ i ∈ range (selected r).1, block i) + (selected r).2 = r := by
  have h : (Rank.words (layer 0).widths 435).card = newNX 0 := (counts (l:=0) (by decide)).1
  rw [widths_zero] at h
  have e : (∑ i ∈ range 436, block i) = newNX 0 :=
    (Rank.by_sum (m:=11) (n:=10) (fun _ => 54) 435).symm.trans h
  have spec := Rank.seek_spec block 436 r (by rw [e]; exact small)
  exact ⟨Nat.le_of_lt_succ spec.1,spec.2⟩

private theorem walk (k : Nat) (p : s.pc = 0x2230) (row : Row s j v)
    (bound : j+k ≤ 435) (lt : r < block (j+k))
    (eq : (∑ i ∈ range k, block (j+i)) + r = v) :
    ∃ t d c, Steps program s d c t ∧ c ≤ 20*k + 13 ∧
      t.pc = 0x2268 ∧ Kept s t ∧ Row t (j+k) r ∧
      (t.getReg .x15).toNat = count 10 (435-(j+k)) := by
  induction k generalizing s j v with
  | zero =>
    simp only [range_zero,sum_empty,zero_add] at eq
    subst v
    obtain ⟨t,d,c,e,le,pt,keep,h,_,div⟩ := test p row bound
    rw [if_pos (show r < block j from lt)] at pt
    exact ⟨_,_,_,e,le,pt,keep,h,div⟩
  | succ k ih =>
    rw [sum_range_succ'] at eq
    have shift : (fun i => block (j+(i+1))) = (fun i => block (j+1+i)) := by
      funext i
      rw [show j+(i+1) = j+1+i by omega]
    rw [shift] at eq
    change (∑ i ∈ range k, block (j+1+i)) + block j + r = v at eq
    have ge : block j ≤ v := by omega
    obtain ⟨t,d,c,e,le,pt,keep,h,x,_⟩ := test p row (by omega)
    rw [if_neg (Nat.not_lt.mpr ge)] at pt
    obtain ⟨u,f,pu,h',row'⟩ := skip pt h (by omega) x ge
    rw [show j+k.succ = j+1+k by omega] at lt ⊢
    obtain ⟨w,m,n,g,cost,pw,k',row'',div⟩ :=
      ih pu row' (by omega) lt (by omega)
    exact ⟨_,_,_,(e.trans f).trans g,by omega,pw,(keep.trans h').trans k',row'',div⟩

theorem search (p : s.pc = 0x2230) (row : Row s 0 v) (small : v < newNX 0) :
    let j := (selected v).1
    let r := (selected v).2
    ∃ t d c, Steps program s d c t ∧ c ≤ 20*j + 13 ∧
      t.pc = 0x2268 ∧ Kept s t ∧ Row t j r ∧
      (t.getReg .x15).toNat = count 10 (435-j) := by
  obtain ⟨le,lt,eq⟩ := selected_spec small
  simpa only [Nat.zero_add] using
    (walk (selected v).1 (r:=(selected v).2) p row (by omega)
      (by simpa only [Nat.zero_add] using lt)
      (by simpa only [Nat.zero_add] using eq))

theorem right_bound (i : Nat) : count 10 i < 2^63 := by
  rw [count, Rank.ways_eq,Rank.words]
  refine lt_of_le_of_lt (Finset.card_filter_le ..) ?_
  simp only [Uniform2753.CountScreen.box, Fintype.card_piFinset, card_range, prod_const,
    card_univ,Fintype.card_fin]
  decide

end Alias29.U2752.Signer.OfferZero
