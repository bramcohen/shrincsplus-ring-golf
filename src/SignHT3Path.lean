import SignHT3Strip
import SignHT3Carry
import SignHistoryRetry

/-! The full signer HT3 path from the attached entry to the HT2 call. -/
namespace Alias29.U2752.Signer.Scan.HT3
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1200000

variable {s t u v : MachineState} {r i j : Nat}

theorem Opposite.modAt_eq (h : Opposite r j s t) (hi : i < 7) : modAt t i = modAt s i := by
  have high : 0xffb360 ≤ (alignToDword (tab i)).toNat := by
    rw [alignToDword_toNat,tab_nat hi]; omega
  unfold modAt MachineState.getHalfword
  rw [h.frame]
  all_goals intro e; rw [e] at high; exact absurd high (by decide)

theorem Opposite.table (h : Opposite r j s t) (ok : Table s) : Table t := by
  intro k hk
  rw [h.modAt_eq hk]
  exact ok k hk

theorem Opposite.below (h : Opposite r j s t) {x : Word} (low : x.toNat < 0x58000) :
    t.getMem x = s.getMem x := by
  apply h.frame
  all_goals intro e; rw [e] at low; exact absurd low (by decide)

theorem Opposite.record_eq (h : Opposite r (top r) s t) (hr : r < 412) (hi : i < 7)
    (hj : j+1 ≤ top r) : record t r i j = record s r i j := by
  have bound := (sibling_bounds hr hj).2
  unfold record modulus
  rw [h.modAt_eq hi,h.below (x := ptr (sibling r (j+1))) ?_,
    h.below (x := ptr (sibling r (j+1))+8) ?_]
  all_goals simp only [ptr,word,BitVec.toNat_add,BitVec.toNat_ofNat,
    show (8 : Word).toNat = 8 from rfl]; omega

def Protected (x : Word) : Prop :=
  (x.toNat < 0x71038 ∨ 0x710e0 ≤ x.toNat) ∧
    x ∉ [0x18f0,0x18f8,0x1908,0x70cd8,0x70d08,0x70d10,0x70d68,0x70d70]

structure Output (r : Nat) (s t : MachineState) : Prop where
  pc : t.pc = 0x4d18
  link : t.getReg .x1 = 0x1c88
  base : t.getReg .x2 = 0x18d0
  index : t.getReg .x11 = s.getMem 4320 >>> (28 : Nat)
  oppositeLo : t.getMem 0x70d08 = s.getMem (5008 + opposite r (top r))
  oppositeHi : t.getMem 0x70d10 = s.getMem (5016 + opposite r (top r))
  strip : Strip s t r 0 (top r - 1)
  lo : t.getMem 0x70d68 = low (label s r / 55304)
  hi : t.getMem 0x70d70 = high (label s r / 55304)
  target : t.getMem 0x18f0 = word (label s r % 55304)
  leafNonce : t.getMem 0x70cd8 = nonceValue s r
  path : t.getMem 0x1908 = dst (top r - 1)
  pad : t.getMem 0x18f8 = 0
  frame : ∀ x, Protected x → t.getMem x = s.getMem x

private theorem combine (hr : r < 412) (head : Opposite r (top r) s u)
    (mid : Frame 0 u v) (strip : Strip u v r 0 (top r - 1))
    (done : Enter r (dst (top r - 1)) v t) : Output r s t := by
  have below (x : Word) (hx : x.toNat < 0x58000) : v.getMem x = s.getMem x :=
    (mid x (.inl (by omega))).trans (head.below hx)
  have lab : label v r = label s r := by
    have bound := (sibling_bounds hr (Nat.zero_le _)).2
    unfold label
    dsimp only
    rw [below _ ?_,below _ ?_]
    all_goals simp only [ptr,word,BitVec.toNat_add,BitVec.toNat_ofNat,
      show (8 : Word).toNat = 8 from rfl]; omega
  have nv : nonceValue v r = nonceValue s r := by
    have bound := leaf_bounds hr
    unfold nonceValue
    rw [below _ ?_]
    rw [ptr,word,BitVec.toNat_add,BitVec.toNat_ofNat,show (16 : Word).toNat = 16 from rfl]
    omega
  have stripKept (x : Word) (hx : 0x71038 ≤ x.toNat) : t.getMem x = v.getMem x := by
    apply done.frame
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (e|e|e|e|e|e) <;> rw [e] at hx <;> exact absurd hx (by decide)
  refine ⟨done.pc,done.link,done.base,?_,?_,?_,?_,?_,?_,?_,done.leafNonce.trans nv,
    done.path,done.pad,?_⟩
  · rw [done.index,below 4320 (by decide)]
  · rw [done.frame 0x70d08 (by decide),mid 0x70d08 (.inl (by decide)),head.lo]
  · rw [done.frame 0x70d10 (by decide),mid 0x70d10 (.inl (by decide)),head.hi]
  · intro k low high
    have bound : top r ≤ 8 := by unfold top; split <;> decide
    have size := dst_nat (i := k+1) (by omega)
    have le : 0x71038 ≤ (dst (k+1)+8).toNat := by
      rw [BitVec.toNat_add,show (8 : Word).toNat = 8 from rfl,Nat.mod_eq_of_lt (by omega)]
      omega
    rw [stripKept (dst (k+1)) (by omega), stripKept _ le,strip k low high,
      head.record_eq (i := k) (j := 0+(top r-1)-(k+1)) hr (by omega) (by omega)]
  · rw [done.lo,lab]
  · rw [done.hi,lab]
  · rw [done.target,lab]
  · rintro x ⟨bound,res⟩
    have high := dst_nat (i := 0) (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at res
    obtain ⟨target,pad,path,nonce,lo,hi,carryLo,carryHi⟩ := res
    rw [done.frame,mid x (by omega),head.frame _ lo hi]
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨carryLo,carryHi,target,nonce,path,pad⟩

theorem Output.keep (out : Output r s t) (x : Word) (hx : RetryWord x ∨ Bitmap.Region x) :
    t.getMem x = s.getMem x := by
  apply out.frame
  rcases hx with (hx|high)|region
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Protected <;> decide
  all_goals
    try unfold Bitmap.Region at region
    have bound : (0x58000 ≤ x.toNat ∧ x.toNat < 0x70000) ∨ 0xff6000 ≤ x.toNat := by omega
    refine ⟨by omega,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact absurd bound (by decide)

/-- Run the entire HT3 path, including the call instruction to HT2.
The machine starts immediately after coordinate decoding. -/
theorem to_ht2_framed_of_code {im : Image} (prog : WalkCode im)
    (pc : s.pc = 0x1b48) (base : s.getReg .x2 = 0x18d0)
    (hr : r < 412) (row : s.getMem 4352 = word r) (path : s.getMem 0x1908 = 0x710e0)
    (heap : Children s) (table : Table s) :
    ∃ t n c, Steps im s n c t ∧ n ≤ 5523 ∧ c ≤ 5634 ∧ Output r s t ∧ HT3.PathFrame s t := by
  have bound : top r ≤ 8 ∧ 1 ≤ top r := by unfold top; split <;> decide
  obtain ⟨u,n,go,cap,cur,out,children⟩ := first_of_code prog.walk pc base hr row path heap
  obtain ⟨v,k,c,body,lim,clim,leafState,kept,preserved,strip⟩ := iterate_framed_of_code prog (i := 0) (top r - 1)
    cur hr (by omega) children (out.table table)
  rw [Nat.zero_add] at leafState
  obtain ⟨t,l,h,last,endCap,endC,enter⟩ := leafState.finish_of_code prog hr
  refine ⟨_,n+k+l,n+c+h,(go.trans body).trans last,by omega,by omega,combine hr out kept strip enter,?_⟩
  intro x high away
  refine (enter.frame x ?_).trans ((preserved x high away).trans (out.frame x ?_ ?_))
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> exact absurd high (by decide)
  all_goals rintro rfl; exact absurd high (by decide)

theorem to_ht2_framed (pc : s.pc = 0x1b48) (base : s.getReg .x2 = 0x18d0)
    (hr : r < 412) (row : s.getMem 4352 = word r) (path : s.getMem 0x1908 = 0x710e0)
    (heap : Children s) (table : Table s) :
    ∃ t n c, Steps image s n c t ∧ n ≤ 5523 ∧ c ≤ 5634 ∧ Output r s t ∧ HT3.PathFrame s t :=
  to_ht2_framed_of_code walkCode pc base hr row path heap table

theorem to_ht2 (pc : s.pc = 0x1b48) (base : s.getReg .x2 = 0x18d0)
    (hr : r < 412) (row : s.getMem 4352 = word r) (path : s.getMem 0x1908 = 0x710e0)
    (heap : Children s) (table : Table s) :
    ∃ t n c, Steps image s n c t ∧ n ≤ 5523 ∧ c ≤ 5634 ∧ Output r s t := by
  obtain ⟨t,n,c,go,cap,cycles,out,_⟩ := to_ht2_framed pc base hr row path heap table
  exact ⟨t,n,c,go,cap,cycles,out⟩

#print axioms to_ht2_framed_of_code
#print axioms to_ht2_framed
#print axioms to_ht2
end Alias29.U2752.Signer.Scan.HT3
