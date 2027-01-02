import SignStoreBounds

/-! Decode the two possible HT3 path lengths and select a pair in
the heap saved by the signer. Heap indices start at one. -/
namespace Alias29.U2752.Signer.Scan.HT3
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

/-- The instructions from attached through the call to the HT2 tree. -/
def code : List (BitVec 32) :=
  [0x000508b7,0x04088893,0x00050937,0x06090913,0x83013983,0x10000a13,0x13800393,0x0079e663,
   0xf6498993,0x001a5a13,0x00ffbab7,0x360a8a93,0x03813b03,0x0149f3b3,0x00038863,0x00088413,
   0x00090893,0x00040913,0x00093503,0x00893583,0x001a5a13,0x0a0a0463,0x00ffb437,0x36040413,
   0x028a9863,0x007033b3,0x0013c393,0x00439393,0x007103b3,0xac03b503,0xac83b583,0x000713b7,
   0xd0838393,0x00a3b023,0x00b3b423,0x0600006f,0x000ad603,0x00100393,0x007a1463,0x00100613,
   0xfff60b93,0x00cbfbb3,0x000b8863,0x0385dc13,0x00859593,0x0085d593,0x91dff0ef,0x020b8263,
   0x08300393,0x02753333,0x027585b3,0x006585b3,0x02750533,0x01850533,0x01853333,0x006585b3,
   0xfe8b0b13,0x00ab3023,0x00bb3423,0x002a8a93,0x0148e903,0x0108e883,0xf3dff06f,0x0000e637,
   0x80860613,0x8d1ff0ef,0x000713b7,0xd6838393,0x00a3b023,0x00b3b423,0x02c13023,0x0108e383,
   0x00071437,0xcd840413,0x00743023,0x03613c23,0x02013423,0x81013583,0x01c5d593,0x094030ef]

theorem code_at : CodeAt image 0x1b48 code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

def part (i n : Nat) := (code.drop i).take n

abbrev setup.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x2) (.c 0xfffffffffffff830#64))
  let e1 : E := (.ld e0)
  ⟨⟨{ RegFile.init with r7 := (.c 0x138#64), r17 := (.c 0x50040#64), r18 := (.c 0x50060#64), r19 := e1, r20 := (.c 0x100#64) }, [], [.valid ⟨(some (.reg .x2)), 0xfffffffffffff830#64⟩ 8]⟩, (.ite .ltu e1 (.c 0x138#64) (.c 0x1b70#64) (.c 0x1b68#64)), .branch, 8, 8⟩
theorem setup : (symRun {} (part 0 8) 0x1b48 8) = some setup.res := by rfl
abbrev shorten.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r19 := (.bin .add (.reg .x19) (.c 0xffffffffffffff64#64)), r20 := (.bin .srl (.reg .x20) (.c 1#64)) }, [], []⟩, (.c 0x1b70#64), .fuel, 2, 2⟩
theorem shorten : (symRun {} (part 8 2) 0x1b68 2) = some shorten.res := by rfl
abbrev init.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r21 := (.c 0xffb360#64), r22 := (.ld (.bin .add (.reg .x2) (.c 56#64))) }, [], [.valid ⟨(some (.reg .x2)), 56#64⟩ 8]⟩, (.c 0x1b7c#64), .fuel, 3, 3⟩
theorem init : (symRun {} (part 10 3) 0x1b70 3) = some init.res := by rfl
abbrev choose.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .and (.reg .x19) (.reg .x20))
  ⟨⟨{ RegFile.init with r7 := e0 }, [], []⟩, (.ite .eq e0 (.c 0#64) (.c 0x1b90#64) (.c 0x1b84#64)), .branch, 2, 2⟩
theorem choose : (symRun {} (part 13 2) 0x1b7c 2) = some choose.res := by rfl
abbrev swap.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r8 := (.reg .x17), r17 := (.reg .x18), r18 := (.reg .x17) }, [], []⟩, (.c 0x1b90#64), .fuel, 3, 3⟩
theorem swap : (symRun {} (part 15 3) 0x1b84 3) = some swap.res := by rfl
abbrev read.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .srl (.reg .x20) (.c 1#64))
  ⟨⟨{ RegFile.init with r10 := (.ld (.reg .x18)), r11 := (.ld (.bin .add (.reg .x18) (.c 8#64))), r20 := e0 }, [], [.valid ⟨(some (.reg .x18)), 8#64⟩ 8, .valid ⟨(some (.reg .x18)), 0#64⟩ 8]⟩, (.ite .eq e0 (.c 0#64) (.c 0x1c44#64) (.c 0x1ba0#64)), .branch, 4, 4⟩
theorem read : (symRun {} (part 18 4) 0x1b90 4) = some read.res := by rfl

def word (n : Nat) : Word := BitVec.ofNat 64 n
def ptr (i : Nat) := word (0x50000 + 32*i)
def top (r : Nat) := if r < 312 then 8 else 7
def key (r : Nat) := if r < 312 then r else r - 156
def leaf (r : Nat) := if r < 312 then r + 512 else r + 100
def node (r j : Nat) := leaf r / 2^j
def left (r j : Nat) := 2 * node r (j+1)
def sibling (r j : Nat) := if node r j % 2 = 0 then left r j + 1 else left r j
def bit (r j : Nat) := word (key r) &&& word (2^j)

variable {s t : MachineState} {r j : Nat} {m d : Word}

theorem leaf_bounds (hr : r < 412) : 412 ≤ leaf r ∧ leaf r < 824 := by
  unfold leaf; split <;> omega

theorem node_split (r j : Nat) : node r j = left r j + node r j % 2 := by
  unfold left node
  rw [pow_succ, ← Nat.div_div_eq_div_mul]
  omega

theorem node_bounds (hr : r < 412) (hj : j ≤ top r) :
    2 ≤ node r j ∧ node r j < 824 ∧ (0 < j → node r j < 412) := by
  unfold node
  have bound := leaf_bounds hr
  have pow : 2^j ≤ 2^top r := Nat.pow_le_pow_right (by decide) hj
  refine ⟨(Nat.le_div_iff_mul_le (by positivity)).mpr ?_,
    (Nat.div_le_self _ _).trans_lt bound.2, ?_⟩
  · unfold top at pow
    unfold leaf
    split_ifs at * <;> omega
  · intro pos
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ j from pos)
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)

theorem sibling_bounds (hr : r < 412) (hj : j ≤ top r) :
    2 ≤ sibling r j ∧ sibling r j < 824 := by
  have := node_bounds hr hj
  have := node_split r j
  have : left r j = 2 * node r (j+1) := rfl
  unfold sibling
  split <;> omega

private theorem and_bit (n i : Nat) :
    n &&& 2^i = 2^i * (n / 2^i % 2) := by
  have eq := Nat.mod_add_div (n &&& 2^i) (2^i)
  rw [Nat.and_mod_two_pow, Nat.mod_self, Nat.and_zero, Nat.zero_add, Nat.and_div_two_pow,
    Nat.div_self (by positivity), Nat.and_one_is_mod] at eq
  exact eq.symm

theorem bit_zero (hr : r < 412) (hj : j ≤ top r) :
    bit r j = 0 ↔ node r j % 2 = 0 := by
  have hk : key r < 2^64 := by unfold key; split <;> omega
  have lt : 2^j < 2^64 := Nat.pow_lt_pow_right (by decide) (by unfold top at hj; split at hj <;> omega)
  have sum : leaf r = key r + 2^(top r+1) := by
    unfold leaf key top; split <;> omega
  have turn : node r j % 2 = key r / 2^j % 2 := by
    rw [node, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (key r),
      ← pow_succ, sum, Nat.add_mod, Nat.mod_eq_zero_of_dvd
        (pow_dvd_pow 2 (Nat.succ_le_succ hj)), Nat.add_zero, Nat.mod_mod]
  rw [turn, ← BitVec.toNat_inj, bit, word, word, BitVec.toNat_and,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt lt,
    and_bit, show (0 : Word).toNat = 0 from rfl]
  exact mul_eq_zero.trans (or_iff_right (by positivity))

theorem ptr_valid {i : Nat} (hi : i < 824) :
    accessValid (ptr i) 8 = true ∧ accessValid (ptr i + 8) 8 = true := by
  simp only [accessValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq, MEMORY_BYTES, ptr,
    word, BitVec.toNat_add, BitVec.toNat_ofNat, show (8 : Word).toNat = 8 from rfl]
  omega

structure Cursor (r j : Nat) (m d : Word) (s : MachineState) : Prop where
  pc : s.pc = 0x1b7c
  base : s.getReg .x2 = 0x18d0
  lo : s.getReg .x17 = ptr (left r j)
  hi : s.getReg .x18 = ptr (left r j + 1)
  route : s.getReg .x19 = word (key r)
  mask : s.getReg .x20 = word (2^j)
  table : s.getReg .x21 = m
  dest : s.getReg .x22 = d

private theorem first_pair (hr : r < 412) : left r (top r) = 2 := by
  unfold left node top leaf
  split <;> omega

private theorem small_key (h : ¬r < 312) :
    word r + 0xffffffffffffff64#64 = word (key r) := by
  have e : word r = word (r-156) + word 156 := by
    rw [word, word, word, ← BitVec.ofNat_add, Nat.sub_add_cancel (by omega)]
  rw [e, BitVec.add_assoc, show word 156 + 0xffffffffffffff64#64 = 0#64 from rfl,
    BitVec.add_zero, key, if_neg h]

theorem start_of_code {im : Image} (block : CodeAt im 0x1b48 code)
    (pc : s.pc = 0x1b48) (base : s.getReg .x2 = 0x18d0)
    (hr : r < 412) (row : s.getMem 4352 = word r) (path : s.getMem 0x1908 = d) :
    ∃ t n, Steps im s n n t ∧ n ≤ 13 ∧ Cursor r (top r) 0xffb360 d t ∧ t.mem = s.mem := by
  have a : CodeAt im 0x1b48 (part 0 8) := CodeAt.sub block 0 8 (by decide)
  have b : CodeAt im 0x1b68 (part 8 2) := CodeAt.sub block 8 2 (by decide)
  have c : CodeAt im 0x1b70 (part 10 3) := CodeAt.sub block 10 3 (by decide)
  have go := symRun_sound setup a s pc (by
    simp only [Result.obligs, setup.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, base]; decide)
  let u := setup.res.toState s
  have ux : u.getReg .x19 = word r := by
    change s.getMem (s.getReg .x2 + 0xfffffffffffff830#64) = _
    rw [base]; exact row
  have up : u.pc = if r < 312 then 0x1b70 else 0x1b68 := by
    change (if (u.getReg .x19).ult 312 then 0x1b70 else 0x1b68) = _
    simp only [ux, word, BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : r < 2^64), show (312 : Word).toNat = 312 from rfl]
  have mid : ∃ v n, Steps im s n n v ∧ n ≤ 10 ∧ v.pc = 0x1b70 ∧
      v.getReg .x2 = 0x18d0 ∧ v.getReg .x17 = 0x50040 ∧ v.getReg .x18 = 0x50060 ∧
      v.getReg .x19 = word (key r) ∧ v.getReg .x20 = word (2^top r) ∧ v.mem = s.mem := by
    by_cases long : r < 312
    · rw [if_pos long] at up
      exact ⟨u,8,go,by decide,up,base,rfl,rfl,by rw [ux,key,if_pos long],by rw [top,if_pos long]; rfl,rfl⟩
    · have cut := symRun_sound shorten b u (up.trans (if_neg long)) True.intro
      have next : (shorten.res.toState u).getReg .x20 = word (2^top r) := by
        change u.getReg .x20 >>> (1 : Nat) = _
        rw [show u.getReg .x20 = 256 from rfl, top, if_neg long]
        rfl
      refine ⟨_,10,go.trans cut,by decide,rfl,base,rfl,rfl,?_,next,rfl⟩
      change u.getReg .x19 + 0xffffffffffffff64#64 = _
      rw [ux,small_key long]
  obtain ⟨v,n,q,cap,here,vb,lo,hi,x,y,mem⟩ := mid
  have done := symRun_sound init c v here (by
    simp only [Result.obligs, init.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, vb]; decide)
  refine ⟨_,n+3,q.trans done,by omega,⟨rfl,vb,?_,?_,x,y,rfl,?_⟩,mem⟩
  · rw [first_pair hr]; exact lo
  · rw [first_pair hr]; exact hi
  · change v.getMem (v.getReg .x2 + 56) = d
    rw [vb, MachineState.getMem, mem]
    exact path

theorem start (pc : s.pc = 0x1b48) (base : s.getReg .x2 = 0x18d0)
    (hr : r < 412) (row : s.getMem 4352 = word r) (path : s.getMem 0x1908 = d) :
    ∃ t n, Steps image s n n t ∧ n ≤ 13 ∧ Cursor r (top r) 0xffb360 d t ∧ t.mem = s.mem :=
  start_of_code code_at pc base hr row path

structure Chosen (r j : Nat) (m d : Word) (s : MachineState) : Prop where
  pc : s.pc = 0x1b90
  base : s.getReg .x2 = 0x18d0
  flag : s.getReg .x7 = bit r j
  child : s.getReg .x17 = ptr (node r j)
  other : s.getReg .x18 = ptr (sibling r j)
  route : s.getReg .x19 = word (key r)
  mask : s.getReg .x20 = word (2^j)
  table : s.getReg .x21 = m
  dest : s.getReg .x22 = d

theorem Cursor.pick_of_code {im : Image} (block : CodeAt im 0x1b48 code)
    (cur : Cursor r j m d s) (hr : r < 412) (hj : j ≤ top r) :
    ∃ t n, Steps im s n n t ∧ n ≤ 5 ∧ Chosen r j m d t ∧ t.mem = s.mem := by
  have a : CodeAt im 0x1b7c (part 13 2) := CodeAt.sub block 13 2 (by decide)
  have b : CodeAt im 0x1b84 (part 15 3) := CodeAt.sub block 15 3 (by decide)
  have go := symRun_sound choose a s cur.pc True.intro
  let v := choose.res.toState s
  have flag : v.getReg .x7 = bit r j := by
    change s.getReg .x19 &&& s.getReg .x20 = _
    rw [cur.route, cur.mask]; rfl
  have dest : v.pc = if node r j % 2 = 0 then 0x1b90 else 0x1b84 := by
    change (if (v.getReg .x7 == 0) then 0x1b90#64 else 0x1b84) = _
    simp only [flag, beq_iff_eq, bit_zero hr hj]
    rfl
  have := node_split r j
  by_cases first : node r j % 2 = 0
  · refine ⟨v,2,go,by decide,⟨dest.trans (if_pos first),cur.base,flag,?_,?_,
      cur.route,cur.mask,cur.table,cur.dest⟩,rfl⟩
    · rw [show node r j = left r j by omega]; exact cur.lo
    · rw [sibling,if_pos first]; exact cur.hi
  · have flip := symRun_sound swap b v (dest.trans (if_neg first)) True.intro
    refine ⟨_,5,go.trans flip,by decide,⟨rfl,cur.base,flag,?_,?_,
      cur.route,cur.mask,cur.table,cur.dest⟩,rfl⟩
    · rw [show node r j = left r j + 1 by omega]
      exact cur.hi
    · rw [sibling,if_neg first]
      exact cur.lo

theorem Cursor.pick (cur : Cursor r j m d s) (hr : r < 412) (hj : j ≤ top r) :
    ∃ t n, Steps image s n n t ∧ n ≤ 5 ∧ Chosen r j m d t ∧ t.mem = s.mem :=
  Cursor.pick_of_code code_at cur hr hj

structure Loaded (r j : Nat) (m d : Word) (s : MachineState) : Prop where
  pc : s.pc = if j = 0 then 0x1c44 else 0x1ba0
  base : s.getReg .x2 = 0x18d0
  flag : s.getReg .x7 = bit r j
  lo : s.getReg .x10 = s.getMem (ptr (sibling r j))
  hi : s.getReg .x11 = s.getMem (ptr (sibling r j) + 8)
  child : s.getReg .x17 = ptr (node r j)
  route : s.getReg .x19 = word (key r)
  mask : s.getReg .x20 = word (2^j / 2)
  table : s.getReg .x21 = m
  dest : s.getReg .x22 = d

theorem Cursor.load_of_code {im : Image} (block : CodeAt im 0x1b48 code)
    (cur : Cursor r j m d s) (hr : r < 412) (hj : j ≤ top r) :
    ∃ t n, Steps im s n n t ∧ n ≤ 9 ∧ Loaded r j m d t ∧ t.mem = s.mem := by
  obtain ⟨v,n,go,cap,hit,mem⟩ := cur.pick_of_code block hr hj
  have code : CodeAt im 0x1b90 (part 18 4) := CodeAt.sub block 18 4 (by decide)
  have valid := ptr_valid (sibling_bounds hr hj).2
  have run := symRun_sound read code v hit.pc (by
    simp only [Result.obligs, read.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hit.other,
      BitVec.add_zero]
    exact ⟨valid.2,valid.1⟩)
  have bound : 2^j < 2^64 := Nat.pow_lt_pow_right (by decide) (by unfold top at hj; split at hj <;> omega)
  have mask : (read.res.toState v).getReg .x20 = word (2^j / 2) := by
    change v.getReg .x20 >>> (1 : Nat) = _
    rw [hit.mask, word, word]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt (by omega)]
  refine ⟨_,n+4,go.trans run,by omega,⟨?_,hit.base,hit.flag,?_,?_,hit.child,
    hit.route,mask,hit.table,hit.dest⟩,mem⟩
  · change (if ((read.res.toState v).getReg .x20 == 0) then 0x1c44#64 else 0x1ba0) = _
    simp only [mask, beq_iff_eq]
    have zero : word (2^j/2) = 0 ↔ j = 0 := by
      rw [← BitVec.toNat_inj, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      cases j with
      | zero => decide
      | succ j =>
        rw [pow_succ, Nat.mul_div_cancel _ (by decide), show (0 : Word).toNat = 0 from rfl]
        simp
    simp only [zero]
    rfl
  · change v.getMem (v.getReg .x18) = v.getMem _
    rw [hit.other]
  · change v.getMem (v.getReg .x18 + 8) = v.getMem _
    rw [hit.other]

theorem Cursor.load (cur : Cursor r j m d s) (hr : r < 412) (hj : j ≤ top r) :
    ∃ t n, Steps image s n n t ∧ n ≤ 9 ∧ Loaded r j m d t ∧ t.mem = s.mem :=
  Cursor.load_of_code code_at cur hr hj

#print axioms Cursor.load
#print axioms bit_zero
#print axioms start
end Alias29.U2752.Signer.Scan.HT3
