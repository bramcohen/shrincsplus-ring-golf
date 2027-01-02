import SignHistoryRetry

/-! Retained mark copies in the attached part of the 2,752-byte signer.
The instruction blocks are the setup and body of `reveal` in
`generators/sign_image_2752.py`. -/

namespace Alias29.U2752.Signer.Scan.Reveal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 14500
set_option maxHeartbeats 1500000

def setup1Code : List (BitVec 32) :=
  [0x000421b7, 0x00070237, 0x67820213, 0x008102b7, 0x01600313, 0x01800393]
def loop1Code : List (BitVec 32) :=
  [0x02a00413, 0x0001b483, 0x40940433, 0x02740433, 0x00540433, 0x00043483,
   0x00923023, 0x00843483, 0x00923423, 0x01043483, 0x00923823, 0x00818193,
   0x01820213, 0x40828293, 0xfff30313, 0xfc0312e3]
def setup2Code : List (BitVec 32) :=
  [0x000421b7, 0x00071237, 0x88820213, 0x008202b7, 0x01500313, 0x01800393]
def loop2Code : List (BitVec 32) :=
  [0x03500413, 0x0001b483, 0x40940433, 0x02740433, 0x00540433, 0x00043483,
   0x00923023, 0x00843483, 0x00923423, 0x01043483, 0x00923823, 0x00818193,
   0x01820213, 0x51028293, 0xfff30313, 0xfc0312e3]

abbrev setup1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r3 := (.c 0x42000#64), r4 := (.c 0x70678#64), r5 := (.c 0x810000#64), r6 := (.c 22#64), r7 := (.c 24#64) }, [], []⟩, (.c 0x206c#64), .fuel, 6, 6⟩
theorem setup1 : (symRun {} setup1Code 0x2054#64 6) = some setup1.res := by rfl
abbrev loop1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x6) (.c 0xffffffffffffffff#64))
  let e1 : E := (.ld (.reg .x3))
  let e2 : E := (.bin .sub (.c 42#64) e1)
  let e3 : E := (.bin .mul e2 (.reg .x7))
  let e4 : E := (.bin .add e3 (.reg .x5))
  let e5 : E := (.bin .add e4 (.c 16#64))
  let e6 : E := (.ld e5)
  ⟨⟨{ RegFile.init with r3 := (.bin .add (.reg .x3) (.c 8#64)), r4 := (.bin .add (.reg .x4) (.c 24#64)), r5 := (.bin .add (.reg .x5) (.c 0x408#64)), r6 := e0, r8 := e4, r9 := e6 }, [(⟨(some (.reg .x4)), 16#64⟩, e6), (⟨(some (.reg .x4)), 8#64⟩, (.ld (.bin .add e4 (.c 8#64)))), (⟨(some (.reg .x4)), 0#64⟩, (.ld e4))], [.valid ⟨(some (.reg .x4)), 16#64⟩ 8, .ne ⟨(some e4), 16#64⟩ ⟨(some (.reg .x4)), 0#64⟩, .ne ⟨(some e4), 16#64⟩ ⟨(some (.reg .x4)), 8#64⟩, .valid ⟨(some e4), 16#64⟩ 8, .valid ⟨(some (.reg .x4)), 8#64⟩ 8, .ne ⟨(some e4), 8#64⟩ ⟨(some (.reg .x4)), 0#64⟩, .valid ⟨(some e4), 8#64⟩ 8, .valid ⟨(some (.reg .x4)), 0#64⟩ 8, .valid ⟨(some e4), 0#64⟩ 8, .valid ⟨(some (.reg .x3)), 0#64⟩ 8]⟩, (.ite .ne e0 (.c 0#64) (.c 0x206c#64) (.c 0x20ac#64)), .branch, 16, 19⟩
theorem loop1 : (symRun { noAlias := true } loop1Code 0x206c#64 16) = some loop1.res := by rfl
abbrev setup2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r3 := (.c 0x42000#64), r4 := (.c 0x70888#64), r5 := (.c 0x820000#64), r6 := (.c 21#64), r7 := (.c 24#64) }, [], []⟩, (.c 0x1f24#64), .fuel, 6, 6⟩
theorem setup2 : (symRun {} setup2Code 0x1f0c#64 6) = some setup2.res := by rfl
abbrev loop2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x6) (.c 0xffffffffffffffff#64))
  let e1 : E := (.ld (.reg .x3))
  let e2 : E := (.bin .sub (.c 53#64) e1)
  let e3 : E := (.bin .mul e2 (.reg .x7))
  let e4 : E := (.bin .add e3 (.reg .x5))
  let e5 : E := (.bin .add e4 (.c 16#64))
  let e6 : E := (.ld e5)
  ⟨⟨{ RegFile.init with r3 := (.bin .add (.reg .x3) (.c 8#64)), r4 := (.bin .add (.reg .x4) (.c 24#64)), r5 := (.bin .add (.reg .x5) (.c 0x510#64)), r6 := e0, r8 := e4, r9 := e6 }, [(⟨(some (.reg .x4)), 16#64⟩, e6), (⟨(some (.reg .x4)), 8#64⟩, (.ld (.bin .add e4 (.c 8#64)))), (⟨(some (.reg .x4)), 0#64⟩, (.ld e4))], [.valid ⟨(some (.reg .x4)), 16#64⟩ 8, .ne ⟨(some e4), 16#64⟩ ⟨(some (.reg .x4)), 0#64⟩, .ne ⟨(some e4), 16#64⟩ ⟨(some (.reg .x4)), 8#64⟩, .valid ⟨(some e4), 16#64⟩ 8, .valid ⟨(some (.reg .x4)), 8#64⟩ 8, .ne ⟨(some e4), 8#64⟩ ⟨(some (.reg .x4)), 0#64⟩, .valid ⟨(some e4), 8#64⟩ 8, .valid ⟨(some (.reg .x4)), 0#64⟩ 8, .valid ⟨(some e4), 0#64⟩ 8, .valid ⟨(some (.reg .x3)), 0#64⟩ 8]⟩, (.ite .ne e0 (.c 0#64) (.c 0x1f24#64) (.c 0x1f64#64)), .branch, 16, 19⟩
theorem loop2 : (symRun { noAlias := true } loop2Code 0x1f24#64 16) = some loop2.res := by rfl

private theorem code1 : CodeAt image 0x2054 (setup1Code ++ loop1Code) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
private theorem code2 : CodeAt image 0x1f0c (setup2Code ++ loop2Code) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

variable {s t u entry : MachineState} {i n lo mid hi : Nat}

def atN (a : Nat) : Word := BitVec.ofNat 64 a

theorem atN_nat {a : Nat} (ha : a < 2^64) : (atN a).toNat = a := by
  rw [atN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

theorem plus (x y : Nat) : atN x + atN y = atN (x+y) := (BitVec.ofNat_add ..).symm

def Frame (s t : MachineState) (lo hi : Nat) :=
  ∀ p : Word, p.toNat < lo ∨ hi ≤ p.toNat → t.getMem p = s.getMem p

theorem Frame.join (a : Frame s t lo mid) (b : Frame t u mid hi)
    (l : lo ≤ mid) (r : mid ≤ hi) : Frame s u lo hi :=
  fun p h => (b p (by omega)).trans (a p (by omega))

theorem Frame.saved (a : Frame s t lo hi) (l : 0x70000 ≤ lo) (r : hi ≤ 0x72000) :
    (∀ p, RetryWord p ∨ Bitmap.Region p → t.getMem p = s.getMem p) ∧
    ∀ p ∈ [0x18d0,0x18d8,0x1910,0x1918,0x1920], t.getMem p = s.getMem p := by
  constructor
  · intro p h
    apply a
    rcases h with (h|h)|h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        exact .inl (lt_of_lt_of_le (by decide) l)
    · omega
    · unfold Bitmap.Region at h
      omega
  · intro p h
    apply a
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> exact .inl (lt_of_lt_of_le (by decide) l)

structure Record where
  first : Word
  second : Word
  third : Word

def Written (t : MachineState) (p : Nat) (v : Record) :=
  t.getMem (atN p) = v.first ∧ t.getMem (atN (p+8)) = v.second ∧ t.getMem (atN (p+16)) = v.third

/-- Transport the three SD results, without imposing a store order.
The first two hypotheses specify the outside words and the three inside words. -/
theorem copied {p : Nat} {v : Record} (bound : p+24 ≤ 0x72000)
    (other : ∀ a, a ≠ atN p → a ≠ atN p + 8 → a ≠ atN p + 16 → t.getMem a = s.getMem a)
    (inside : t.getMem (atN p) = v.first ∧ t.getMem (atN p + 8) = v.second ∧
      t.getMem (atN p + 16) = v.third) :
    Frame s t p (p+24) ∧ Written t p v := by
  have e8 : atN p + 8 = atN (p+8) := plus p 8
  have e16 : atN p + 16 = atN (p+16) := plus p 16
  rw [e8, e16] at other inside
  refine ⟨?_,inside⟩
  intro a ha
  apply other <;> intro e <;> rw [e, atN_nat (by omega)] at ha <;> omega

def digit (s : MachineState) (i : Nat) : Word := s.getMem (atN (0x42000+8*i))

/-- Iterate a checked turn. At each step the frame relative to entry lets the
body read its digit and retained data from the original memory. -/
theorem walk {k c : Nat} {cur : Nat → MachineState → Prop} {value : Nat → Record}
    (bound : lo + 24*n ≤ 0x72000)
    (step : ∀ i s, i < n → cur i s → Frame entry s lo (lo+24*i) →
      ∃ t, Steps image s k c t ∧ cur (i+1) t ∧ Frame s t (lo+24*i) (lo+24*i+24) ∧
        Written t (lo+24*i) (value i))
    (left : Nat) (eq : i + left = n) (here : cur i s) (init : Frame entry s lo (lo+24*i)) :
    ∃ t, Steps image s (k*left) (c*left) t ∧ cur n t ∧ Frame s t (lo+24*i) (lo+24*n) ∧
      ∀ j, i ≤ j → j < n → Written t (lo+24*j) (value j) := by
  induction left generalizing i s with
  | zero =>
    rw [Nat.add_zero] at eq
    subst i
    rw [Nat.mul_zero, Nat.mul_zero]
    exact ⟨_, .refl s, here, fun _ _ => rfl, fun _ _ _ => by omega⟩
  | succ left ih =>
    obtain ⟨u, r, next, frame, out⟩ := step i s (by omega) here init
    rw [show lo+24*i+24 = lo+24*(i+1) by omega] at frame
    obtain ⟨v, q, last, tail, all⟩ := ih (i := i+1) (by omega) next
      (init.join frame (by omega) (by omega))
    refine ⟨_, (r.trans q).of_eq (by rw [Nat.mul_succ, Nat.add_comm])
      (by rw [Nat.mul_succ, Nat.add_comm]), last, frame.join tail (by omega) (by omega), ?_⟩
    intro j low high
    by_cases e : j = i
    · subst j
      unfold Written
      rw [tail _ (.inl (by rw [atN_nat (by omega)]; omega)),
        tail _ (.inl (by rw [atN_nat (by omega)]; omega)),
        tail _ (.inl (by rw [atN_nat (by omega)]; omega))]
      exact out
    · exact all _ (by omega) high

theorem counter (h : i < n) (small : n ≤ 22) :
    atN (n-i) + 18446744073709551615 = atN (n-(i+1)) := by
  rw [show (18446744073709551615 : Word) = -(1 : Word) from rfl, ← sub_eq_add_neg]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le, atN_nat (by omega), atN_nat (by omega),
    show (1 : Word).toNat = 1 from rfl]
  · omega
  · change (1 : Word).toNat ≤ _
    rw [atN_nat (by omega), show (1 : Word).toNat = 1 from rfl]
    omega

theorem branch (back donePC : Word) (h : i < n) (small : n ≤ 22) :
    (if atN (n-i) + 18446744073709551615 != 0 then back else donePC) =
      if i+1 < n then back else donePC := by
  rw [counter h small]
  have e : atN (n-(i+1)) = 0 ↔ n ≤ i+1 := by
    rw [BitVec.toNat_eq, atN_nat (by omega), show (0 : Word).toNat = 0 from rfl]
    omega
  simp only [bne_iff_ne, ne_eq, e, not_le]

theorem valid8 {a : Nat} (h : a + 8 ≤ 0x1000000) (m : a % 8 = 0) :
    accessValid (atN a) 8 = true := by
  apply accessValid_of_nat
  · rw [atN_nat (by omega), MEMORY_BYTES]
    omega
  · rw [atN_nat (by omega)]
    exact m

theorem distinct (p : Word) : p ≠ p + 8 ∧ p ≠ p + 16 ∧ p + 8 ≠ p + 16 := by
  have h (a b : Word) (ne : a ≠ b) : p + a ≠ p + b :=
    fun e => ne ((BitVec.add_right_inj p).mp e)
  refine ⟨?_, ?_, h 8 16 (by decide)⟩
  · simpa only [show p + 0 = p from BitVec.add_zero p] using h 0 8 (by decide)
  · simpa only [show p + 0 = p from BitVec.add_zero p] using h 0 16 (by decide)

def lowerValue (s : MachineState) (p : Word) : Record :=
  ⟨s.getMem p, s.getMem (p+8), s.getMem (p+16)⟩

private theorem lowerCopy {p : Nat} {v : Record} (bound : p+24 ≤ 0x72000)
    (mem : ∀ a, t.getMem a =
      if a = atN p + 16 then v.third else if a = atN p + 8 then v.second
      else if a = atN p then v.first else s.getMem a) :
    Frame s t p (p+24) ∧ Written t p v := by
  obtain ⟨h8,h16,h816⟩ := distinct (atN p)
  apply copied bound
  · intro a h h' h''
    rw [mem, if_neg h'', if_neg h', if_neg h]
  · simp only [mem, if_neg h8, if_neg h16, if_neg h816, ↓reduceIte, and_self]

private def Checks (d p m : Word) : Prop :=
  accessValid (p+16) 8 = true ∧ m+16 ≠ p ∧ m+16 ≠ p+8 ∧ accessValid (m+16) 8 = true ∧
  accessValid (p+8) 8 = true ∧ m+8 ≠ p ∧ accessValid (m+8) 8 = true ∧
  accessValid p 8 = true ∧ accessValid m 8 = true ∧ accessValid d 8 = true

private theorem checks {d p m : Nat}
    (hd : d+8 ≤ 0x70000) (hp : p+24 ≤ 0x72000) (hm : m+24 ≤ 0x830000)
    (low : 0x810000 ≤ m) (ad : d % 8 = 0) (ap : p % 8 = 0) (am : m % 8 = 0) :
    Checks (atN d) (atN p) (atN m) := by
  have add8 (x : Nat) : atN x + 8 = atN (x+8) := plus x 8
  have add16 (x : Nat) : atN x + 16 = atN (x+16) := plus x 16
  simp only [Checks, add8, add16]
  refine ⟨valid8 (by omega) (by omega), ?_, ?_, valid8 (by omega) (by omega),
    valid8 (by omega) (by omega), ?_, valid8 (by omega) (by omega),
    valid8 (by omega) ap, valid8 (by omega) am, valid8 (by omega) ad⟩
  all_goals rw [ne_eq, BitVec.toNat_eq, atN_nat (by omega), atN_nat (by omega)]; omega

inductive Lower
  | one
  | two

namespace Lower

def count : Lower → Nat | .one => 22 | .two => 21
def width : Lower → Nat | .one => 43 | .two => 54
def bank : Lower → Nat | .one => 0x810000 | .two => 0x820000
def start : Lower → Word | .one => 0x2054 | .two => 0x1f0c
def back : Lower → Word | .one => 0x206c | .two => 0x1f24
def stop : Lower → Word | .one => 0x20ac | .two => 0x1f64
def dest : Lower → Nat | .one => 0x70678 | .two => 0x70888

/-- The selected mark is counted down from the last mark of this chain. -/
def source (l : Lower) (s : MachineState) (i : Nat) :=
  atN (l.bank + 24*(l.width*i + (l.width - 1 - (digit s i).toNat)))

structure Cursor (l : Lower) (entry : MachineState) (i : Nat) (s : MachineState) : Prop where
  pc : s.pc = if i < l.count then l.back else l.stop
  base : s.getReg .x2 = entry.getReg .x2
  dig : s.getReg .x3 = atN (0x42000 + 8*i)
  out : s.getReg .x4 = atN (l.dest + 24*i)
  mark : s.getReg .x5 = atN (l.bank + (24*l.width)*i)
  left : s.getReg .x6 = atN (l.count - i)
  size : s.getReg .x7 = 24

variable {l : Lower}

private theorem setup (l : Lower) (pc : entry.pc = l.start) :
    ∃ t, Steps image entry 6 6 t ∧ Cursor l entry 0 t ∧ ∀ a, t.getMem a = entry.getMem a := by
  cases l with
  | one =>
    have code : CodeAt image 0x2054 setup1Code := CodeAt.sub code1 0 6 (by decide)
    exact ⟨_, symRun_sound setup1 code entry pc True.intro, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, fun _ => rfl⟩
  | two =>
    have code : CodeAt image 0x1f0c setup2Code := CodeAt.sub code2 0 6 (by decide)
    exact ⟨_, symRun_sound setup2 code entry pc True.intro, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, fun _ => rfl⟩

private def readAt (l : Lower) (s : MachineState) :=
  (atN (l.width-1) - s.getMem (s.getReg .x3)) * s.getReg .x7 + s.getReg .x5

private theorem selected (cur : Cursor l entry i s) (hi : i < l.count)
    (mem : Frame entry s l.dest (l.dest+24*i))
    (bound : (digit entry i).toNat < l.width) :
    Checks (s.getReg .x3) (s.getReg .x4) (readAt l s) ∧
    lowerValue s (readAt l s) = lowerValue entry (l.source entry i) := by
  have eq : s.getMem (s.getReg .x3) = digit entry i := by
    rw [cur.dig]
    refine mem _ (.inl ?_)
    rw [atN_nat (by cases l <;> simp [count] at hi ⊢ <;> omega)]
    cases l <;> simp [count,dest] at hi ⊢ <;> omega
  let a := l.bank + 24*(l.width*i + (l.width - 1 - (digit entry i).toNat))
  have low : 0x810000 ≤ a := by unfold a; cases l <;> simp [bank]; omega
  have high : a+24 ≤ 0x830000 := by
    unfold a
    cases l <;> simp [width,count,bank] at hi bound ⊢ <;> omega
  have ptr : readAt l s = atN a := by
    rw [readAt, eq, cur.size, cur.mark]
    have sub : atN (l.width-1) - digit entry i = atN (l.width-1-(digit entry i).toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le, atN_nat (by cases l <;> decide),
        atN_nat (by cases l <;> simp [width] <;> omega)]
      rw [BitVec.le_def, atN_nat (by cases l <;> decide)]
      omega
    rw [sub, show (24 : Word) = atN 24 from rfl, atN, atN, atN, ← BitVec.ofNat_mul,
      ← BitVec.ofNat_add]
    congr 1
    unfold a
    ring
  rw [ptr]
  constructor
  · rw [cur.dig, cur.out]
    have limit : i < 22 := lt_of_lt_of_le hi (by cases l <;> decide)
    refine checks (by omega) ?_ high low (by omega) ?_ ?_
    · cases l <;> simp [dest] <;> omega
    · cases l <;> simp [dest] <;> omega
    · unfold a
      cases l <;> simp [bank] <;> omega
  · have e (j : Nat) (hj : j ≤ 16) : s.getMem (atN a + atN j) = entry.getMem (atN a + atN j) := by
      refine mem _ (.inr ?_)
      rw [plus, atN_nat (by omega)]
      cases l <;> simp [dest,count] at hi ⊢ <;> omega
    have first : s.getMem (atN a) = entry.getMem (atN a) := by
      simpa only [show atN a + atN 0 = atN a from BitVec.add_zero _] using e 0 (by decide)
    rw [lowerValue, first, show (8 : Word) = atN 8 from rfl, e 8 (by decide),
      show (16 : Word) = atN 16 from rfl, e 16 (by decide)]
    rfl

private theorem turn (l : Lower) (pc : s.pc = l.back)
    (ok : Checks (s.getReg .x3) (s.getReg .x4) (readAt l s)) :
    ∃ t, Steps image s 16 19 t ∧
      t.pc = (if s.getReg .x6 + 18446744073709551615 != 0 then l.back else l.stop) ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x3 = s.getReg .x3 + atN 8 ∧
      t.getReg .x4 = s.getReg .x4 + atN 24 ∧ t.getReg .x5 = s.getReg .x5 + atN (24*l.width) ∧
      t.getReg .x6 = s.getReg .x6 + 18446744073709551615 ∧ t.getReg .x7 = s.getReg .x7 ∧
      ∀ a, t.getMem a =
        if a = s.getReg .x4 + 16 then s.getMem (readAt l s + 16)
        else if a = s.getReg .x4 + 8 then s.getMem (readAt l s + 8)
        else if a = s.getReg .x4 then s.getMem (readAt l s) else s.getMem a := by
  cases l with
  | one =>
    have code : CodeAt image 0x206c loop1Code := CodeAt.sub code1 6 16 (by decide)
    refine ⟨_, symRun_sound loop1 code s pc ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · simp only [Result.obligs, loop1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        BitVec.add_zero]
      exact ok
    · simp only [Result.toState_pc, loop1.res, E.eval, CmpOp.eval, BinOp.eval, back, stop]
      rfl
    · intro a
      simp only [Result.toState_getMem, loop1.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.add_zero]
      rfl
  | two =>
    have code : CodeAt image 0x1f24 loop2Code := CodeAt.sub code2 6 16 (by decide)
    refine ⟨_, symRun_sound loop2 code s pc ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · simp only [Result.obligs, loop2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        BitVec.add_zero]
      exact ok
    · simp only [Result.toState_pc, loop2.res, E.eval, CmpOp.eval, BinOp.eval, back, stop]
      rfl
    · intro a
      simp only [Result.toState_getMem, loop2.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.add_zero]
      rfl

private theorem step (hi : i < l.count) (cur : Cursor l entry i s)
    (mem : Frame entry s l.dest (l.dest+24*i))
    (bound : (digit entry i).toNat < l.width) :
    ∃ t, Steps image s 16 19 t ∧ Cursor l entry (i+1) t ∧
      Frame s t (l.dest+24*i) (l.dest+24*i+24) ∧
      Written t (l.dest+24*i) (lowerValue entry (l.source entry i)) := by
  obtain ⟨ok, val⟩ := selected cur hi mem bound
  obtain ⟨t, run, pc, base, dig, out, mark, left, size, write⟩ :=
    turn l (cur.pc.trans (if_pos hi)) ok
  have small : l.count ≤ 22 := by cases l <;> decide
  have endBound : l.dest+24*l.count ≤ 0x72000 := by cases l <;> decide
  refine ⟨t, run, ⟨?_, base.trans cur.base, ?_, ?_, ?_, ?_, size.trans cur.size⟩, ?_⟩
  · rw [pc, cur.left, branch _ _ hi small]
  · rw [dig, cur.dig, plus, Nat.mul_succ, Nat.add_assoc]
  · rw [out, cur.out, plus, Nat.mul_succ, Nat.add_assoc]
  · rw [mark, cur.mark, plus, Nat.mul_succ, Nat.add_assoc]
  · rw [left, cur.left, counter hi small]
  · rw [← val]
    apply lowerCopy (by omega)
    intro a
    rw [write, cur.out]
    rfl

theorem run (l : Lower) (pc : entry.pc = l.start)
    (digits : ∀ i, i < l.count → (digit entry i).toNat < l.width) :
    ∃ t, Steps image entry (6+16*l.count) (6+19*l.count) t ∧ t.pc = l.stop ∧
      t.getReg .x2 = entry.getReg .x2 ∧ Frame entry t l.dest (l.dest+24*l.count) ∧
      ∀ i, i < l.count → Written t (l.dest+24*i) (lowerValue entry (l.source entry i)) := by
  obtain ⟨s, r, cur, mem⟩ := setup l pc
  obtain ⟨t,q,last,frame,out⟩ :=
    walk (cur := Cursor l entry) (value := fun i => lowerValue entry (l.source entry i))
      (lo := l.dest) (n := l.count) (k := 16) (c := 19) (entry := entry)
      (by cases l <;> decide) (fun i _ h a b => step h a b (digits i h))
      l.count (Nat.zero_add _) cur (fun a _ => mem a)
  refine ⟨_, r.trans q, last.pc.trans (if_neg (by omega)), last.base, ?_,
    fun i h => out i (Nat.zero_le _) h⟩
  intro p hp
  exact (frame _ hp).trans (mem _)

#print axioms run
end Lower
end Alias29.U2752.Signer.Scan.Reveal
