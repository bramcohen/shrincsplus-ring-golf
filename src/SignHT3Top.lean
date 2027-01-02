import SignHT3Select

/-! First HT3 edge, including the special quotient from the opposite
top child, and the two child-pointer loads shared by all internal edges. -/
namespace Alias29.U2752.Signer.Scan.HT3
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1200000

abbrev edge.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r8 := (.c 0xffb360#64) }, [], []⟩, (.ite .ne (.reg .x21) (.c 0xffb360#64) (.c 0x1bd8#64) (.c 0x1bac#64)), .branch, 3, 3⟩
theorem edge : (symRun {} (part 22 3) 0x1ba0 3) = some edge.res := by rfl
abbrev address.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r7 := (.bin .add (.reg .x2) (.bin .sll (.bin .xor (.bin .sltu (.c 0#64) (.reg .x7)) (.c 1#64)) (.c 4#64))) }, [], []⟩, (.c 0x1bbc#64), .fuel, 4, 4⟩
theorem address : (symRun {} (part 25 4) 0x1bac 4) = some address.res := by rfl
abbrev special.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x7) (.c 0xfffffffffffffac0#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .add (.reg .x7) (.c 0xfffffffffffffac8#64))
  let e3 : E := (.ld e2)
  ⟨⟨{ RegFile.init with r7 := (.c 0x70d08#64), r10 := e1, r11 := e3 }, [(⟨none, 0x70d10#64⟩, e3), (⟨none, 0x70d08#64⟩, e1)], [.valid ⟨(some (.reg .x7)), 0xfffffffffffffac8#64⟩ 8, .valid ⟨(some (.reg .x7)), 0xfffffffffffffac0#64⟩ 8]⟩, (.c 0x1c34#64), .jump, 7, 7⟩
theorem special : (symRun {} (part 29 7) 0x1bbc 7) = some special.res := by rfl
abbrev more.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x17) (.c 16#64))
  let e1 : E := (.ld e0)
  ⟨⟨{ RegFile.init with r17 := (.un (.ld .wu 0) e1), r18 := (.un (.ld .wu 4) e1), r21 := (.bin .add (.reg .x21) (.c 2#64)) }, [], [.valid ⟨(some (.reg .x17)), 16#64⟩ 4, .align8 (.reg .x17), .valid ⟨(some (.reg .x17)), 20#64⟩ 4]⟩, (.c 0x1b7c#64), .jump, 4, 4⟩
theorem more : (symRun {} (part 59 4) 0x1c34 4) = some more.res := by rfl

variable {s t : MachineState} {i r j : Nat} {m d : Word}

/-- Each internal node stores two adjacent 32-bit pointers at offset 16.
At the leaves that word holds the nonce instead. -/
def Children (s : MachineState) := ∀ i, 2 ≤ i → i < 412 →
  (extractWord32 (s.getMem (ptr i + 16)) 0).zeroExtend 64 = ptr (2*i) ∧
  (extractWord32 (s.getMem (ptr i + 16)) 1).zeroExtend 64 = ptr (2*i+1)

structure Down (r j : Nat) (m d : Word) (s : MachineState) : Prop where
  pc : s.pc = 0x1c34
  base : s.getReg .x2 = 0x18d0
  child : s.getReg .x17 = ptr (node r (j+1))
  route : s.getReg .x19 = word (key r)
  mask : s.getReg .x20 = word (2^j)
  table : s.getReg .x21 = m
  dest : s.getReg .x22 = d

private theorem more_valid (child : s.getReg .x17 = ptr i) (hi : i < 412) :
    more.res.obligs s := by
  simp only [Result.obligs, more.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, child,
    accessValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq, MEMORY_BYTES, ptr,
    word, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem Down.next_of_code {im : Image} (block : CodeAt im 0x1b48 code)
    (cur : Down r j m d s) (hr : r < 412) (hj : j+1 ≤ top r)
    (heap : Children s) :
    Steps im s 4 4 (more.res.toState s) ∧ Cursor r j (m+2) d (more.res.toState s) ∧
    (more.res.toState s).mem = s.mem := by
  have c : CodeAt im 0x1c34 (part 59 4) := CodeAt.sub block 59 4 (by decide)
  obtain ⟨lo,_,hi⟩ := node_bounds hr hj
  obtain ⟨l,u⟩ := heap _ lo (hi (by omega))
  refine ⟨symRun_sound more c s cur.pc (more_valid cur.child (hi (by omega))),
    ⟨rfl,cur.base,?_,?_,cur.route,cur.mask,?_,cur.dest⟩,rfl⟩
  · change (extractWord32 (s.getMem (s.getReg .x17 + 16)) 0).zeroExtend 64 = _
    rw [cur.child]
    exact l
  · change (extractWord32 (s.getMem (s.getReg .x17 + 16)) 1).zeroExtend 64 = _
    rw [cur.child]
    exact u
  · change s.getReg .x21 + 2 = _
    rw [cur.table]

theorem Down.next (cur : Down r j m d s) (hr : r < 412) (hj : j+1 ≤ top r)
    (heap : Children s) :
    Steps image s 4 4 (more.res.toState s) ∧ Cursor r j (m+2) d (more.res.toState s) ∧
    (more.res.toState s).mem = s.mem :=
  Down.next_of_code code_at cur hr hj heap

/-- Offset into the saved top quotients. A left turn discloses the
right quotient and conversely. -/
def opposite (r j : Nat) : Word := if node r j % 2 = 0 then 16 else 0

private theorem offset (hr : r < 412) (hj : j ≤ top r) (x : Word) (flag : x = bit r j) :
    (((if BitVec.ult 0 x then 1#64 else 0) ^^^ 1) <<< (4 : Nat)) = opposite r j := by
  have eq : BitVec.ult 0 x = true ↔ node r j % 2 ≠ 0 := by
    rw [← not_iff_not, not_not, ← bit_zero hr hj, ← flag]
    simp only [BitVec.ult, decide_eq_true_eq, show (0 : Word).toNat = 0 from rfl,
      ← BitVec.toNat_inj]
    omega
  simp only [eq, opposite]
  split_ifs <;> first | rfl | contradiction

structure Opposite (r j : Nat) (s t : MachineState) : Prop where
  lo : t.getMem 0x70d08 = s.getMem (5008 + opposite r j)
  hi : t.getMem 0x70d10 = s.getMem (5016 + opposite r j)
  frame : ∀ x, x ≠ 0x70d08 → x ≠ 0x70d10 → t.getMem x = s.getMem x

private theorem address_eq (base : s.getReg .x2 = 0x18d0)
    (hr : r < 412) (hj : j ≤ top r) (flag : s.getReg .x7 = bit r j) :
    (address.res.toState s).getReg .x7 = 0x18d0 + opposite r j := by
  rw [← base, ← offset hr hj _ flag]
  rfl

private theorem opp_lo (x : Word) :
    0x18d0 + x + 18446744073709550272#64 = 5008 + x := by
  rw [BitVec.add_assoc, BitVec.add_comm x, ← BitVec.add_assoc]; rfl

private theorem opp_hi (x : Word) :
    0x18d0 + x + 18446744073709550280#64 = 5016 + x := by
  rw [BitVec.add_assoc, BitVec.add_comm x, ← BitVec.add_assoc]; rfl

private theorem valid_opposite (input : s.getReg .x7 = 0x18d0 + opposite r j) :
    special.res.obligs s := by
  simp only [Result.obligs, special.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, input]
  rw [opp_lo,opp_hi]
  unfold opposite; split <;> decide

private theorem first_opposite_aux (s : MachineState) (x : Word)
    (h : x ≠ 0x70d10) (e : x = 0x70d08) :
    (special.res.toState s).getMem x = s.getMem (s.getReg .x7 + 18446744073709550272#64) := by
  simp only [Result.toState_getMem, special.res, memEval]
  refine Eq.trans (if_neg h) ?_
  exact if_pos e

private theorem first_opposite (s : MachineState) :
    (special.res.toState s).getMem 0x70d08 = s.getMem (s.getReg .x7 + 18446744073709550272#64) :=
  first_opposite_aux s _ (by decide) rfl

private theorem second_opposite (s : MachineState) :
    (special.res.toState s).getMem 0x70d10 = s.getMem (s.getReg .x7 + 18446744073709550280#64) := by
  simp only [Result.toState_getMem, special.res, memEval, Addr.eval, E.eval]
  rfl

private theorem store_opposite (input : s.getReg .x7 = 0x18d0 + opposite r j) :
    special.res.obligs s ∧ Opposite r j s (special.res.toState s) := by
  refine ⟨valid_opposite input,?_,?_,?_⟩
  · rw [first_opposite, input,opp_lo]
  · rw [second_opposite, input,opp_hi]
  · intro x a b
    apply Result.toState_getMem_frame
    simp only [special.res, List.mem_cons, List.not_mem_nil, or_false]
    rintro y (rfl|rfl)
    · exact b
    · exact a

theorem Loaded.first_of_code {im : Image} (block : CodeAt im 0x1b48 code)
    (cur : Loaded r (j+1) 0xffb360 d s) (hr : r < 412)
    (hj : j+1 ≤ top r) :
    ∃ t, Steps im s 14 14 t ∧ Down r j 0xffb360 d t ∧ Opposite r (j+1) s t := by
  have a : CodeAt im 0x1ba0 (part 22 3) := CodeAt.sub block 22 3 (by decide)
  have b : CodeAt im 0x1bac (part 25 4) := CodeAt.sub block 25 4 (by decide)
  have c : CodeAt im 0x1bbc (part 29 7) := CodeAt.sub block 29 7 (by decide)
  have go := symRun_sound edge a s (cur.pc.trans (if_neg (by omega))) True.intro
  let v := edge.res.toState s
  have pc : v.pc = 0x1bac := by
    change (if (s.getReg .x21 != 0xffb360) then 0x1bd8#64 else 0x1bac) = _
    rw [cur.table]; rfl
  have addr := symRun_sound address b v pc True.intro
  obtain ⟨valid,save⟩ := store_opposite (address_eq (s := v) cur.base hr hj cur.flag)
  have put := symRun_sound special c (address.res.toState v) rfl valid
  have mask := cur.mask
  rw [pow_succ, Nat.mul_div_cancel _ (by decide)] at mask
  exact ⟨_,(go.trans addr).trans put,⟨rfl,cur.base,cur.child,cur.route,mask,cur.table,cur.dest⟩,
    ⟨save.lo,save.hi,save.frame⟩⟩

theorem Loaded.first (cur : Loaded r (j+1) 0xffb360 d s) (hr : r < 412)
    (hj : j+1 ≤ top r) :
    ∃ t, Steps image s 14 14 t ∧ Down r j 0xffb360 d t ∧ Opposite r (j+1) s t :=
  Loaded.first_of_code code_at cur hr hj

theorem Opposite.children (out : Opposite r j s t) (heap : Children s) : Children t := by
  intro i lo hi
  have bound : (ptr i + 16).toNat < 0x58000 := by
    rw [ptr, word, BitVec.toNat_add, BitVec.toNat_ofNat, show (16 : Word).toNat = 16 from rfl]
    omega
  rw [out.frame _ (by intro h; rw [h] at bound; exact absurd bound (by decide))
    (by intro h; rw [h] at bound; exact absurd bound (by decide))]
  exact heap i lo hi

/-- Complete the special first iteration. Apart from field 139 the
whole memory, including the saved heap and pending retry, is unchanged. -/
theorem first_of_code {im : Image} (block : CodeAt im 0x1b48 code)
    (pc : s.pc = 0x1b48) (base : s.getReg .x2 = 0x18d0)
    (hr : r < 412) (row : s.getMem 4352 = word r) (path : s.getMem 0x1908 = d)
    (heap : Children s) :
    ∃ t n, Steps im s n n t ∧ n ≤ 40 ∧ Cursor r (top r - 1) 0xffb362 d t ∧
      Opposite r (top r) s t ∧ Children t := by
  let j := top r - 1
  have eq : j+1 = top r := by unfold j top; split <;> decide
  obtain ⟨u,n,go,cap,cur,mem⟩ := start_of_code block pc base hr row path
  rw [← eq] at cur
  obtain ⟨v,k,load,lim,data,same⟩ := cur.load_of_code block hr eq.le
  obtain ⟨w,save,down,out⟩ := data.first_of_code block hr eq.le
  have kept : v.mem = s.mem := same.trans mem
  have recd : Opposite r (top r) s w := by
    rw [← eq]
    refine ⟨out.lo.trans ?_,out.hi.trans ?_,fun x a b => (out.frame _ a b).trans ?_⟩
    all_goals rw [MachineState.getMem,kept]; rfl
  have children := recd.children heap
  obtain ⟨step,res,last⟩ := down.next_of_code block hr eq.le children
  refine ⟨_,n+k+14+4,((go.trans load).trans save).trans step,by omega,res,
    ⟨recd.lo,recd.hi,recd.frame⟩,?_⟩
  exact fun i a b => children i a b

theorem first (pc : s.pc = 0x1b48) (base : s.getReg .x2 = 0x18d0)
    (hr : r < 412) (row : s.getMem 4352 = word r) (path : s.getMem 0x1908 = d)
    (heap : Children s) :
    ∃ t n, Steps image s n n t ∧ n ≤ 40 ∧ Cursor r (top r - 1) 0xffb362 d t ∧
      Opposite r (top r) s t ∧ Children t :=
  first_of_code code_at pc base hr row path heap

#print axioms first

#print axioms Down.next
#print axioms Loaded.first
end Alias29.U2752.Signer.Scan.HT3
