import SignPackRun

/-! A bit-level specification for the two parts of the signer wire.
The recurrence reads every triple from the original memory. Its limit
projection records the product of the high radices already processed. -/
namespace Alias29.U2752.Signer.PackValue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

abbrev Memory := Word → Word

def addr (i : Nat) := BitVec.ofNat 64 (0x70000+24*i)

def triple (m : Memory) (i : Nat) : BitVec 192 :=
  m (addr i + 16) ++ (m (addr i + 8) ++ m (addr i))

structure Value where
  high : Nat
  limit : Nat
  low : Nat → Bool

def zero : Value := ⟨0,1,fun _ => false⟩

/-- The low bits are indexed from the start of guest memory. -/
def push (m : Memory) (i w p r : Nat) (v : Value) : Value :=
  ⟨v.high * r + (triple m i).toNat / 2^w, v.limit * r,
    fun j => v.low j || if p ≤ j ∧ j < p+w then (triple m i).getLsbD (j-p) else false⟩

def paths (m : Memory) : List Nat → Value → Value
  | [], v => v
  | r::rs, v =>
    paths m rs (push m (144+rs.length) 104 (17288+104*rs.length) r v)

def common (m : Memory) (v : Value) : Nat → Value
  | 0 => v
  | n+1 =>
    let i := 143-n
    push m i (PackCommon.site i).width (PackCommon.bits i) (PackCommon.site i).radix
      (common m v n)

def encode (m : Memory) (k : Fin 4) : Value :=
  common m (paths m (PackPrefix.radices k) zero) 144

private theorem paths_limit (m n : Memory) (rs : List Nat) (a b : Value)
    (eq : a.limit = b.limit) : (paths m rs a).limit = (paths n rs b).limit := by
  induction rs generalizing a b with
  | nil => exact eq
  | cons r rs ih =>
    rw [paths, paths]
    exact ih _ _ (congrArg (· * r) eq)

private theorem common_limit (m n : Memory) (i : Nat) (a b : Value)
    (eq : a.limit = b.limit) : (common m a i).limit = (common n b i).limit := by
  induction i with
  | zero => exact eq
  | succ i ih =>
    rw [common, common]
    exact congrArg (· * (PackCommon.site (143-i)).radix) ih

/-- The product for each profile fits exactly the copied 203-byte width. -/
theorem capacity (m : Memory) (k : Fin 4) : (encode m k).limit ≤ 2^(8*203) := by
  let z : Memory := fun _ => 0
  have all : ∀ j : Fin 4, (encode (fun _ => 0) j).limit ≤ 2^(8*203) := by decide +kernel
  unfold encode
  rw [common_limit m z 144 _ _ (paths_limit m z (PackPrefix.radices k) zero zero rfl)]
  exact all k

def high (m : Memory) := PackHorner.high { initialMachine with mem := m }

/-- The low strip initially shares its last word with the high block.
Track those bits until the byte copy at the end of the packer. -/
structure Holds (m n : Memory) (v : Value) : Prop where
  frame : ∀ a : Word, (a.toNat < 80 ∨ 2832 ≤ a.toNat) →
    (a.toNat < 0x72000 ∨ 0x720d0 ≤ a.toNat) → n a = m a
  highValue : high n = v.high
  fits : v.high < v.limit
  bits : ∀ j, 10 ≤ j → j < 354 → ∀ b, b < 64 →
    (n (PackDigit.word (8*j))).getLsbD b = v.low (64*j+b)

variable {s t : MachineState} {m n : Memory} {v : Value} {i w p r : Nat}

theorem start (s : MachineState) : Holds s.mem (PackPrefix.clearedMem s) zero := by
  refine ⟨?_,?_,by decide,?_⟩
  · intro a out away
    rw [PackPrefix.clearedMem, if_neg (by omega), if_neg (by omega)]
    rfl
  · apply PackHorner.high_zero
    intro i hi
    change PackPrefix.clearedMem s (BitVec.ofNat 64 (0x72000+8*i)) = 0
    rw [PackPrefix.clearedMem, bv_ofNat_toNat_of_lt (by omega), if_pos (by omega)]
  · intro j lo hi b hb
    have clear : PackPrefix.clearedMem s (PackDigit.word (8*j)) = 0#64 := by
      rw [PackPrefix.clearedMem, PackDigit.nat_word (by omega), if_neg (by omega),
        if_pos (by omega)]
      rfl
    rw [clear, BitVec.getLsbD_zero]
    rfl

theorem Holds.input (h : Holds m s.mem v) (hi : i < 180)
    (a : s.getReg .x3 = addr i) : PackDigit.field s = triple m i := by
  have keep (d : Word) (hd : d.toNat ≤ 16) : s.getMem (addr i+d) = m (addr i+d) := by
    have eq : (addr i+d).toNat = 0x70000+24*i+d.toNat := by
      rw [BitVec.toNat_add, addr, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact h.frame _ (by omega) (by omega)
  have at0 : s.getMem (addr i) = m (addr i) := by
    simpa using keep 0 (by decide)
  rw [PackDigit.field, PackDigit.first, PackDigit.second, PackDigit.third, a,
    at0, keep 8 (by decide), keep 16 (by decide)]
  rfl

theorem Holds.advance (h : Holds m s.mem v) (hi : i < 180) (a : s.getReg .x3 = addr i)
    (width : w < 128) (lo : 640 ≤ p) (up : p ≤ 21032)
    (radix : (s.getReg .x7).toNat = r) (ret : PackDigit.Return s t w p) :
    Holds m t.mem (push m i w p r v) := by
  have input := h.input hi a
  have good := ret.digit
  rw [input,radix] at good
  refine ⟨fun z out away => (ret.frame lo up z out away).trans (h.frame z out away),?_,?_,?_⟩
  · change PackHorner.high t = v.high * r + (triple m i).toNat / 2^w
    rw [ret.value, PackDigit.nextHigh, radix, input, show PackHorner.high s = v.high from h.highValue]
  · change v.high * r + (triple m i).toNat / 2^w < v.limit * r
    have le := Nat.mul_le_mul_right r (Nat.succ_le_of_lt h.fits)
    rw [Nat.succ_mul] at le
    exact lt_of_lt_of_le (Nat.add_lt_add_left good _) le
  · intro j lower upper b hb
    change (t.getMem (PackDigit.word (8*j))).getLsbD b = _
    rw [ret.bit width up upper hb, input,
      show (s.getMem (PackDigit.word (8*j))).getLsbD b = _ from h.bits j lower upper b hb]
    rfl

/-! ## Instantiate both caller schedules with the successful memory update. -/

def update (i r : Nat) (n n' : Memory) : Prop :=
  ∀ m v, Holds m n v → Holds m n' (push m i 104 (17288+104*(i-144)) r v)

theorem pathDigit : PackPrefix.Digit update := by
  intro s i r pc hi radix a rad even
  obtain ⟨lo,up,al,lt,ne,pos,lower,upper⟩ := a.arguments hi
  obtain ⟨t,d,c,path,le,bound,save,out⟩ :=
    PackDigit.checkedCall s pc lo up al lt ne (by omega) (by omega) a.temp a.limit even
  refine ⟨_,_,_,path,le,bound,save,?_⟩
  rcases out with bad | ⟨w,p,width,cursor,left,right,ret⟩
  · exact .inl bad
  · refine .inr ⟨ret.pc,a.advance ret.fields ret.cursor (ret.regs _ (by decide))
      (ret.regs _ (by decide)) (ret.regs _ (by decide)), ret.regs _ (by decide),
      ret.regs _ (by decide), ret.regs _ (by decide), ?_⟩
    intro m v h
    have src : s.getReg .x3 = addr (144+i) := by
      rw [a.field, addr, show 0x70d68+24*(i+1) = 0x70000+24*(144+i) by omega]
    have rwid : w = 104 := by rw [width, a.width]; rfl
    have rr : (s.getReg .x7).toNat = r := by
      rw [rad, bv_ofNat_toNat_of_lt (by omega)]
    rw [show 144+i-144 = i by omega, show 17288+104*i = p by omega, ← rwid]
    exact h.advance (by omega) src (by omega) left right rr ret

theorem effects {rs : List Nat} {n' : Memory} (eff : PackPrefix.Effects update rs n n')
    (h : Holds m n v) : Holds m n' (paths m rs v) := by
  induction rs generalizing n v with
  | nil =>
    change n' = n at eff
    rw [eff]
    exact h
  | cons r rs ih =>
    obtain ⟨mid,step,rest⟩ := eff
    have updated := step m v h
    rw [show 144+rs.length-144 = rs.length by omega] at updated
    exact ih rest updated

def invariant (m : Memory) (v : Value) (i : Nat) (n : Memory) : Prop :=
  Holds m n (common m v (144-i))

theorem commonDigit (m : Memory) (v : Value) : PackCommon.Digit (invariant m v) := by
  intro i hi s a h
  obtain ⟨width,ne,_,radix,lo,up,ptr,align,even,_⟩ := PackCommon.valid i hi
  rw [PackCommon.bits] at up
  have w : (s.getReg .x6).toNat = (PackCommon.site i).width := by
    rw [a.width, PackCommon.word, bv_ofNat_toNat_of_lt (by omega)]
  have p : (s.getReg .x4).toNat = PackCommon.bits i + (PackCommon.site i).width := by
    rw [a.low, PackCommon.word, bv_ofNat_toNat_of_lt (by omega)]
  obtain ⟨t,d,c,path,le,bound,save,out⟩ := PackDigit.checkedCall s a.pc
    (by rw [a.field, ptr]; omega) (by rw [a.field, ptr]; omega)
    (by rw [a.field, align]) (by rw [w]; exact width) (by rw [w]; exact ne)
    (by omega) (by omega) a.temp a.limit (by rw [a.link, even])
  refine ⟨_,_,_,path,le,bound,save,?_⟩
  rcases out with bad | ⟨w',p',rw',rp,left,right,ret⟩
  · exact .inl bad
  · refine .inr ⟨⟨ret.pc,ret.fields,ret.cursor,?_⟩,?_⟩
    · intro r hr
      apply ret.regs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    · have src : s.getReg .x3 = addr i := by
        rw [a.field, PackCommon.ptr, PackCommon.word, addr,
          show 0x6ffe8 + 24*(i+1) = 0x70000 + 24*i by omega]
      have rad : (s.getReg .x7).toNat = (PackCommon.site i).radix := by
        rw [a.radix, PackCommon.word, bv_ofNat_toNat_of_lt (by omega)]
      unfold invariant at h ⊢
      rw [show 144-i = 144-(i+1)+1 by omega, common]
      rw [show 143-(144-(i+1)) = i by omega, show (PackCommon.site i).width = w' by omega,
        show PackCommon.bits i = p' by omega]
      exact h.advance (by omega) src (by omega) left right rad ret

theorem computed (pc : s.pc = 0x621c) (k : Fin 4)
    (prof : s.getReg .x10 = BitVec.ofNat 64 k.val) :
    ∃ t d c, Steps image s d c t ∧ d ≤ c ∧ c ≤ 79415 ∧
      t.getReg .x1 = s.getReg .x1 ∧ (t.pc = 0x68dc ∨
        (t.pc = 0x68b4 ∧ t.getReg .x5 = 0x72000 ∧ Holds s.mem t.mem (encode s.mem k))) := by
  have limit := PackPrefix.cost_le k
  obtain ⟨u,d,c,path,le,bound,save,out⟩ := PackPrefix.run pathDigit pc k prof
  rcases out with fail | ⟨here,ready,_,_,eff⟩
  · exact ⟨_,_,_,path,le,by omega,save,.inl fail⟩
  have init := effects eff (start s)
  obtain ⟨t,d',c',tail,le',bound',keep,result⟩ :=
    PackCommon.run (commonDigit s.mem (paths s.mem (PackPrefix.radices k) zero))
      here ready.field ready.offset ready.temp ready.limit init
  refine ⟨_,_,_,path.trans tail,by omega,by omega,keep.trans save,?_⟩
  rcases result with fail | ⟨done,_,_,_,temp,_,h⟩
  · exact .inl fail
  · exact .inr ⟨done,temp,h⟩

/-! ## Transfer the recurrence to the final little-endian signature. -/

theorem Holds.strip (h : Holds m s.mem v) (i : Nat) (hi : i < 8*2549) :
    (readBuffer s 80 2549).getLsbD i = v.low (640+i) := by
  rw [readBuffer_getLsbD _ _ _ _ hi]
  let j := i/64
  let b := (i/8)%8
  have hb : b < 8 := Nat.mod_lt _ (by decide)
  have div : i/8 = 8*j+b := by unfold j b; omega
  have e := getByte_aligned_eq s 80 (by decide) j b hb (by
    change 80 + 8*j + b < 2^64
    omega)
  have pos : (80 : Word) + BitVec.ofNat 64 (8*j) = PackDigit.word (8*(10+j)) := by
    rw [PackDigit.word, show 8*(10+j) = 80+8*j by omega, BitVec.ofNat_add]
    rfl
  rw [div, show (80 : Nat) = (80 : Word).toNat from rfl, e, pos, extractByte_getLsbD]
  have rem : i%8 < 8 := Nat.mod_lt _ (by decide)
  have atBit : (s.getMem (PackDigit.word (8*(10+j)))).getLsbD (b*8+i%8) =
      v.low (64*(10+j)+(b*8+i%8)) :=
    h.bits (10+j) (by omega) (by omega) _ (by omega)
  rw [decide_eq_true rem, Bool.true_and, atBit, show 64*(10+j)+(b*8+i%8) = 640+i by omega]

/-- The representation uses the exact natural number in the high part.
The low strip specifies each bit in little-endian order. -/
def Encoded (s t : MachineState) : Prop :=
  ∃ k : Fin 4, s.getMem 0x1900 = BitVec.ofNat 64 k.val ∧
  ∃ (upper : Bytes 203) (lower : Bytes 2549),
    readBuffer t 80 2752 = upper ++ lower ∧ upper.toNat = (encode s.mem k).high ∧
    ∀ i, i < 8*2549 → lower.getLsbD i = (encode s.mem k).low (640+i)

theorem result {u : MachineState} (k : Fin 4)
    (prof : s.getMem 0x1900 = BitVec.ofNat 64 k.val)
    (h : Holds s.mem u.mem (encode s.mem k))
    (bytes : readBuffer t 80 2752 = PackTail.signature u) : Encoded s t := by
  refine ⟨k,prof,readBuffer u 0x72000 203,readBuffer u 80 2549,bytes,?_,h.strip⟩
  have val : PackHorner.high u = (encode s.mem k).high := h.highValue
  rw [PackHorner.copied, val, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (lt_of_lt_of_le h.fits (capacity s.mem k))]

theorem success (pc : s.pc = 0x74a4) (base : s.getReg .x2 = 0x18d0)
    (h : Hash) (fuel : Nat)
    (ok : (evalWithAnswerFn h (Riscv.execute image (fuel+80441) s)).exit = .success) :
    Encoded s (evalWithAnswerFn h (Riscv.execute image (fuel+80441) s)).state := by
  by_cases good : (s.getMem 0x1900).toNat < 4
  · let k : Fin 4 := ⟨_,good⟩
    have prof : s.getMem 0x1900 = BitVec.ofNat 64 k.val := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := k.isLt; omega)]
    obtain ⟨u,entry,here,ra,profile,mem,_⟩ := PackTail.enter pc base
    obtain ⟨z,d,c,path,le,bound,save,out⟩ := computed here k (profile.trans prof)
    have link := save.trans ra
    rcases out with fail | ⟨done,temp,hold⟩
    · rw [show fuel+80441 = (fuel+(80441-(2+d)-7)+7)+(2+d) by omega,
        (entry.trans path).execute, evalWithAnswerFn_map, PackTail.rejected fail link] at ok
      cases ok
    · obtain ⟨t,bytes,_,halt⟩ := PackTail.packed done temp link
      rw [show fuel+80441 = (fuel+(80441-(2+d)-1024)+1024)+(2+d) by omega,
        (entry.trans path).execute, evalWithAnswerFn_map, halt]
      rw [mem] at hold
      exact result k prof hold bytes
  · obtain ⟨t,_,halt⟩ := PackRun.invalid pc base (by omega)
    rw [show fuel+80441 = (fuel+80430)+11 by omega, halt] at ok
    cases ok

end Alias29.U2752.Signer.PackValue
