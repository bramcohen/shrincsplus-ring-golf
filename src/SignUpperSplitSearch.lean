import SignUpperSplitData

/-! The seventeen instructions copied into each upper callback start with
the same product, unsigned comparison and subtraction as the HT0 callback.
Only the base addresses and count functions differ. -/
namespace Alias29.U2752.Signer.UpperDecode
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open OfferUpper (Level)
open OfferZero (program region at_region Kept pair bucket advance subtractPair)
open DrawResidual (words)
open Uniform2752.CountScreen (newNX)
open Finset
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

variable {s t u : MachineState} {l : Level} {j v r : Nat}

theorem load_at (l : Level) : CodeAt program l.splitPC (region 0x2230 4) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem branches (l : Level) :
    OfferZero.Compare (l.splitPC+16) (l.splitPC+56) .x7 .x28 40 32 := by
  have h := at_region (l.splitPC+16) 3 (by cases l <;> decide)
    (by cases l <;> decide) (by cases l <;> decide)
  cases l <;> exact ⟨fun s p => (h.fetch s p).trans rfl,fun s p => (h.tail.fetch s p).trans rfl,
    fun s p => (h.tail.tail.fetch s p).trans rfl,rfl,rfl⟩

theorem advance_at (l : Level) : CodeAt program (l.splitPC+28) (region 0x224c 7) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

structure Row (l : Level) (s : MachineState) (j v : Nat) : Prop where
  tab : Table l s
  left : s.getReg .x8 = ptr (leftBase l) 11 j
  right : s.getReg .x9 = ptr (base l) (rightN l) (total l-j)
  index : pair s = v

theorem start (tab : Table l s) (x8 : s.getReg .x8 = l.left) (x9 : s.getReg .x9 = l.right)
    (val : pair s = v) : Row l s 0 v := by
  exact ⟨tab,x8.trans (by cases l <;> rfl),x9.trans (by cases l <;> rfl),val⟩

private theorem prod (x y : Word) : words (rv64_mulhu x y) (x*y) = x.toNat * y.toNat := by
  have t := DrawResidual.product_words x 0 y
  have e : words 0 y = y.toNat := Nat.zero_add _
  have sm : x.toNat * y.toNat < 2^128 := BitVec.toNat_mul_toNat_lt
  rw [e,Nat.mod_eq_of_lt sm,
    show x * (0:Word) = 0#64 from BitVec.mul_zero, BitVec.add_zero] at t
  exact t

private theorem load (p : s.pc = l.splitPC) (row : Row l s j v) (hj : j ≤ total l) :
    ∃ t, Steps program s 4 10 t ∧ t.pc = l.splitPC+16 ∧ Kept s t ∧ Row l t j v ∧
      words (t.getReg .x28) (t.getReg .x7) = block l j ∧
      (t.getReg .x15).toNat = rcount l (total l-j) := by
  obtain ⟨lim,_,n,base,up,aligned⟩ := geometry l
  have limitOK := total_le l
  have leftOK : accessValid (s.getReg .x8) 8 = true := by
    rw [row.left]; exact ptr_valid up aligned (by decide) (by omega)
  have rightOK : accessValid (s.getReg .x9) 8 = true := by
    rw [row.right]; exact ptr_valid (by omega) (by omega) n (by omega)
  have e := symRun_reloc bucket rfl (load_at l) s p (by
    simpa [Result.obligs,OfferZero.bucket.res,Oblig.all,Oblig.holds,Addr.eval,E.eval] using
      And.intro rightOK leftOK)
  refine ⟨_,e,by cases l <;> rfl,⟨rfl,rfl,fun _ => rfl⟩,
    ⟨⟨row.tab.ordinary,row.tab.narrow⟩,row.left,row.right,row.index⟩,?_,?_⟩
  · change words (rv64_mulhu (s.getMem (s.getReg .x8)) (s.getMem (s.getReg .x9)))
      (s.getMem (s.getReg .x8) * s.getMem (s.getReg .x9)) = _
    rw [prod,row.left,row.right,row.tab.left hj,row.tab.right (by omega)]
    rfl
  · change (s.getMem (s.getReg .x9)).toNat = _
    rw [row.right]
    exact row.tab.right (by omega)

theorem test (p : s.pc = l.splitPC) (row : Row l s j v) (hj : j ≤ total l) :
    ∃ t d c, Steps program s d c t ∧ c ≤ 13 ∧
      t.pc = (if v < block l j then l.splitPC+56 else l.splitPC+28) ∧
      Kept s t ∧ Row l t j v ∧ words (t.getReg .x28) (t.getReg .x7) = block l j ∧
      (t.getReg .x15).toNat = rcount l (total l-j) := by
  obtain ⟨t,e,pc,k,h,x,y⟩ := load p row hj
  obtain ⟨n,hn,f⟩ := (branches l).run pc
  rw [x,h.index,show l.splitPC+16+12 = l.splitPC+28 by cases l <;> rfl] at f
  exact ⟨_,_,_,e.trans f,by omega,rfl,⟨k.frame,k.link,k.mem⟩,
    ⟨⟨h.tab.ordinary,h.tab.narrow⟩,h.left,h.right,h.index⟩,x,y⟩

private theorem ptr_succ (b k i : Nat) : ptr b k i + 8 = ptr b k (i+1) := by
  unfold ptr
  rw [show b+512+k*8192+(i+1)*8 = b+512+k*8192+i*8+8 by omega]
  exact (BitVec.ofNat_add ..).symm

theorem skip (p : s.pc = l.splitPC+28) (row : Row l s j v) (hj : j < total l)
    (x : words (s.getReg .x28) (s.getReg .x7) = block l j) (ge : block l j ≤ v) :
    ∃ t, Steps program s 7 7 t ∧ t.pc = l.splitPC ∧ Kept s t ∧
      Row l t (j+1) (v - block l j) := by
  have e := symRun_reloc advance rfl (advance_at l) s p True.intro
  have next : ptr (base l) (rightN l) (total l-j) = ptr (base l) (rightN l) (total l-(j+1)) + 8 := by
    rw [ptr_succ,show total l-(j+1)+1 = total l-j by omega]
  refine ⟨_,e,by cases l <;> rfl,⟨rfl,rfl,fun _ => rfl⟩,
    ⟨⟨row.tab.ordinary,row.tab.narrow⟩,?_,?_,?_⟩⟩
  · change s.getReg .x8 + 8 = _
    rw [row.left,ptr_succ]
  · change s.getReg .x9 + 18446744073709551608#64 = _
    rw [row.right,next,BitVec.add_assoc,show (8:Word) + 18446744073709551608#64 = 0#64 from rfl,
        BitVec.add_zero]
  · exact subtractPair (s:=s) (a:=s.getReg .x28) (b:=s.getReg .x7)
      (by rw [row.index,x,Nat.add_sub_of_le ge])

private theorem walk (k : Nat) (p : s.pc = l.splitPC) (row : Row l s j v)
    (bound : j+k ≤ total l) (lt : r < block l (j+k))
    (eq : (∑ i ∈ range k, block l (j+i)) + r = v) :
    ∃ t d c, Steps program s d c t ∧ c ≤ 20*k + 13 ∧
      t.pc = l.splitPC+56 ∧ Kept s t ∧ Row l t (j+k) r ∧
      (t.getReg .x15).toNat = rcount l (total l-(j+k)) := by
  induction k generalizing s j v with
  | zero =>
    simp only [range_zero,sum_empty,zero_add] at eq
    subst v
    obtain ⟨t,d,c,e,le,pt,keep,h,_,div⟩ := test p row bound
    rw [if_pos (show r < block l j from lt)] at pt
    exact ⟨_,_,_,e,le,pt,keep,h,div⟩
  | succ k ih =>
    rw [sum_range_succ'] at eq
    have shift : (fun i => block l (j+(i+1))) = (fun i => block l (j+1+i)) := by
      funext i
      rw [show j+(i+1) = j+1+i by omega]
    rw [shift] at eq
    change (∑ i ∈ range k, block l (j+1+i)) + block l j + r = v at eq
    have ge : block l j ≤ v := by omega
    obtain ⟨t,d,c,e,le,pt,keep,h,x,_⟩ := test p row (by omega)
    rw [if_neg (Nat.not_lt.mpr ge)] at pt
    obtain ⟨u,f,pu,h',row'⟩ := skip pt h (by omega) x ge
    rw [show j+k.succ = j+1+k by omega] at lt ⊢
    obtain ⟨w,m,n,g,cost,pw,k',row'',div⟩ :=
      ih pu row' (by omega) lt (by omega)
    exact ⟨_,_,_,(e.trans f).trans g,by omega,pw,(keep.trans h').trans k',row'',div⟩

theorem search (p : s.pc = l.splitPC) (row : Row l s 0 v) (small : v < newNX l.idx) :
    let j := (selected l v).1
    let r := (selected l v).2
    ∃ t d c, Steps program s d c t ∧ c ≤ 20*j + 13 ∧
      t.pc = l.splitPC+56 ∧ Kept s t ∧ Row l t j r ∧
      (t.getReg .x15).toNat = rcount l (total l-j) := by
  obtain ⟨le,lt,eq⟩ := selected_spec small
  simpa only [Nat.zero_add] using
    (walk (selected l v).1 (r:=(selected l v).2) p row (by omega)
      (by simpa only [Nat.zero_add] using lt)
      (by simpa only [Nat.zero_add] using eq))

end Alias29.U2752.Signer.UpperDecode
