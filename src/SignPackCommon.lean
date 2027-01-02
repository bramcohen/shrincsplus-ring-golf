import SignPackCommonCode

/-! The common calls after any of the four path profiles. The supplied
digit contract covers splitting, insertion and the high accumulator.
The caller performs the schedule and stops on the first failure. -/
namespace Alias29.U2752.Signer.PackCommon
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 1500000

def bits : Nat → Nat
  | 0 => 640
  | n+1 => bits n + (site n).width

def ptr (n : Nat) := word (0x6ffe8 + 24*n)

def pc : Nat → Word
  | 0 => 0x68b4
  | n+1 => (site n).pc

def mark (i : Nat) := 2 ≤ i ∧ i ≤ 132

instance (i : Nat) : Decidable (mark i) := by unfold mark; infer_instance

def cost : Nat → Nat
  | 0 => 0
  | n+1 => cost n + (site n).count + (if mark n then 2 else 0) + 432

/-- The width, radix, input triple and low-bit cursor fit the digit body.
Each JAL link is even. All mark calls return to the decrement instruction. -/
def Valid (i : Nat) :=
  (site i).width < 128 ∧ (site i).width ≠ 64 ∧
  0 < (site i).radix ∧ (site i).radix ≤ 190214365 ∧
  640 ≤ bits i ∧ bits (i+1) ≤ 17288 ∧
  (ptr (i+1)).toNat = 0x70000 + 24*i ∧ (ptr (i+1)).toNat % 8 = 0 ∧
  (site i).link.toNat % 2 = 0 ∧
  (site i).link = (if mark i then 0x6894 else pc i) ∧
  ((site i).count = 1 ↔ 2 ≤ i ∧ i < 132) ∧
  ((site i).offset = 34 ↔ i = 132) ∧
  (mark i → (site i).width = 121 ∧ (site i).radix = 131 ∧
    pc i = if 2 < i then 0x6890 else 0x689c)

instance (i : Nat) : Decidable (Valid i) := by unfold Valid; infer_instance

theorem valid (i : Nat) (hi : i < 144) : Valid i := by
  have all : ∀ j : Fin 144, Valid j.val := by decide +kernel
  exact all ⟨i,hi⟩

/-- Optional invariant on the packer's memory after higher fields are processed. -/
abbrev Invariant := Nat → (Word → Word) → Prop

structure Core (I : Invariant) (ra sp : Word) (n : Nat) (s : MachineState) : Prop where
  link : s.getReg .x1 = ra
  base : s.getReg .x2 = sp
  field : s.getReg .x3 = ptr n
  low : s.getReg .x4 = word (bits n)
  temp : s.getReg .x5 = 0x72000
  limit : s.getReg .x8 = 0x720d0
  mem : I n s.mem

structure Ready (I : Invariant) (ra sp : Word) (n : Nat) (s : MachineState) : Prop
    extends Core I ra sp n s where
  here : s.pc = pc n
  repeated : 3 ≤ n → n ≤ 132 →
    s.getReg .x6 = 121 ∧ s.getReg .x7 = 131 ∧ s.getReg .x9 = word (n-2)

structure Argument (i : Nat) (s : MachineState) : Prop where
  pc : s.pc = 0x68e4
  field : s.getReg .x3 = ptr (i+1)
  low : s.getReg .x4 = word (bits i + (site i).width)
  width : s.getReg .x6 = word (site i).width
  radix : s.getReg .x7 = word (site i).radix
  temp : s.getReg .x5 = 0x72000
  limit : s.getReg .x8 = 0x720d0
  link : s.getReg .x31 = (site i).link

/-- A successful digit updates the cursors and returns to x31.
Failure branches directly to the packer's shared zero-status return. -/
structure Return (s t : MachineState) : Prop where
  pc : t.pc = s.getReg .x31
  field : t.getReg .x3 = s.getReg .x3 - 24
  low : t.getReg .x4 = s.getReg .x4 - s.getReg .x6
  regs : ∀ r ∈ [.x2,.x5,.x6,.x7,.x8,.x9], t.getReg r = s.getReg r

def Digit (I : Invariant) : Prop :=
  ∀ i, i < 144 → ∀ s, Argument i s → I (i+1) s.mem →
    ∃ t d c, Steps image s d c t ∧ d ≤ c ∧ c ≤ 432 ∧ t.getReg .x1 = s.getReg .x1 ∧
      (t.pc = 0x68dc ∨ (Return s t ∧ I i t.mem))

variable {I : Invariant} {s t u : MachineState} {ra sp : Word} {i : Nat}

/-- Interface of the machine digit proof, independent of the calling schedule. -/
def MachineDigit : Prop :=
  ∀ s : MachineState, s.pc = 0x68e4 →
    0x70000 ≤ (s.getReg .x3).toNat → (s.getReg .x3).toNat ≤ 0x710c8 →
    (s.getReg .x3).toNat % 8 = 0 →
    (s.getReg .x6).toNat < 128 → (s.getReg .x6).toNat ≠ 64 →
    640 + (s.getReg .x6).toNat ≤ (s.getReg .x4).toNat → (s.getReg .x4).toNat ≤ 21032 →
    s.getReg .x5 = 0x72000 → s.getReg .x8 = 0x720d0 →
    (s.getReg .x31).toNat % 2 = 0 →
    ∃ t d c, Steps image s d c t ∧ d ≤ c ∧ c ≤ 432 ∧ t.getReg .x1 = s.getReg .x1 ∧
      (t.pc = 0x68dc ∨ (t.pc = s.getReg .x31 ∧ t.getReg .x3 = s.getReg .x3 - 24 ∧
        t.getReg .x4 = s.getReg .x4 - s.getReg .x6 ∧
        ∀ r : Reg, r ∈ [.x2,.x5,.x6,.x7,.x8,.x9,.x10,.x31] → t.getReg r = s.getReg r))

theorem digitOfMachine (body : MachineDigit) : Digit (fun _ _ => True) := by
  intro i hi s a _
  obtain ⟨width,ne,_,_,lo,up,ptr,align,even,_⟩ := valid i hi
  rw [bits] at up
  have w : (s.getReg .x6).toNat = (site i).width := by
    rw [a.width, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have p : (s.getReg .x4).toNat = bits i + (site i).width := by
    rw [a.low, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨t,d,c,run,le,bound,save,out⟩ := body s a.pc
    (by rw [a.field, ptr]; omega) (by rw [a.field, ptr]; omega)
    (by rw [a.field, align]) (by rw [w]; exact width) (by rw [w]; exact ne)
    (by omega) (by omega) a.temp a.limit (by rw [a.link, even])
  refine ⟨_,_,_,run,le,bound,save,out.imp_right ?_⟩
  rintro ⟨here,field,low,regs⟩
  refine ⟨⟨here,field,low,fun r hr => regs r ?_⟩,trivial⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  exact hr.imp_right fun h => h.imp_right fun h => h.imp_right fun h =>
    h.imp_right fun h => h.imp_right Or.inl

theorem arguments (cur : Ready I ra sp (i+1) s) (hi : i < 144)
    (c : Called (site i) s t) :
    Argument i t ∧ I (i+1) t.mem ∧ (mark i → t.getReg .x9 = word (i-1)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,single,load,marks⟩ := valid i hi
  refine ⟨⟨c.pc, c.x3.trans cur.field, c.x4.trans cur.low, ?_, ?_, c.x5.trans cur.temp,
    c.x8.trans cur.limit, c.link⟩, by rw [c.mem]; exact cur.mem, ?_⟩
  · rw [c.width, Site.args]
    split
    · rename_i h
      obtain ⟨lo,lt⟩ := single.mp h
      rw [(marks ⟨lo,by omega⟩).1]
      exact (cur.repeated (by omega) (by omega)).1
    · rfl
  · rw [c.radix, Site.args]
    split
    · rename_i h
      obtain ⟨lo,lt⟩ := single.mp h
      rw [(marks ⟨lo,by omega⟩).2.1]
      exact (cur.repeated (by omega) (by omega)).2.1
    · rfl
  · intro m
    obtain ⟨lo,up⟩ := m
    simp only [c.counter, load]
    split
    · subst i; rfl
    · rw [(cur.repeated (by omega) (by omega)).2.2, show i+1-2 = i-1 by omega]

private theorem returned (cur : Ready I ra sp (i+1) s) (c : Called (site i) s t)
    (arg : Argument i t) (r : Return t u) (save : u.getReg .x1 = t.getReg .x1)
    (mem : I i u.mem) : Core I ra sp i u := by
  refine ⟨save.trans (c.x1.trans cur.link), (r.regs _ (by decide)).trans (c.x2.trans cur.base),
    ?_, ?_, (r.regs _ (by decide)).trans arg.temp, (r.regs _ (by decide)).trans arg.limit, mem⟩
  · rw [r.field, arg.field, ptr, show 0x6ffe8 + 24*(i+1) = (0x6ffe8 + 24*i) + 24 by omega,
      word, BitVec.ofNat_add]
    exact add_sub_cancel_right (ptr i) (24 : Word)
  · rw [r.low, arg.low, arg.width, word, BitVec.ofNat_add, word, add_sub_cancel_right]
    rfl

private theorem countdown (lo : 2 ≤ i) (hi : i ≤ 132) (cur : Core I ra sp i s)
    (here : s.pc = 0x6894) (w : s.getReg .x6 = 121) (r : s.getReg .x7 = 131)
    (left : s.getReg .x9 = word (i-1))
    (whereTo : pc i = if 2 < i then 0x6890 else 0x689c) :
    ∃ t, Steps image s 2 2 t ∧ Ready I ra sp i t := by
  have dec : s.getReg .x9 + 0xffffffffffffffff#64 = word (i-2) := by
    rw [left, show i-1 = i-2+1 by omega, word, BitVec.ofNat_add, BitVec.add_assoc,
      show BitVec.ofNat 64 1 + 0xffffffffffffffff#64 = 0#64 from rfl, BitVec.add_zero]
    rfl
  refine ⟨_, symRun_sound branch branch_at s here True.intro,
    ⟨cur.link,cur.base,cur.field,cur.low,cur.temp,cur.limit,cur.mem⟩, ?_, fun _ _ => ⟨w,r,dec⟩⟩
  simp only [Result.toState_pc, branch.res, E.eval, CmpOp.eval, BinOp.eval]
  have test : (word (i-2) != 0#64) = true ↔ 2 < i := by
    rw [bne_iff_ne, Ne, ← BitVec.toNat_inj, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i-2 < 2^64), show (0#64).toNat = 0 from rfl]
    omega
  simp only [dec, test, whereTo]
  rfl

def Fail (ra : Word) (s : MachineState) : Prop :=
  s.pc = 0x68dc ∧ s.getReg .x1 = ra

/-- Continue after a known successful digit. Valid-input proofs can use
this route directly without admitting a failure branch. -/
theorem advance (hi : i < 144) (cur : Ready I ra sp (i+1) s)
    (setup : Called (site i) s t) (arg : Argument i t)
    (marks : mark i → t.getReg .x9 = word (i-1))
    (ok : Return t u) (save : u.getReg .x1 = t.getReg .x1) (mem : I i u.mem) :
    ∃ v, Steps image u (if mark i then 2 else 0) (if mark i then 2 else 0) v ∧
      Ready I ra sp i v := by
  have core := returned cur setup arg ok save mem
  obtain ⟨_,_,_,_,_,_,_,_,_,link,_,_,params⟩ := valid i hi
  have ret := ok.pc.trans (arg.link.trans link)
  by_cases m : mark i
  · obtain ⟨width,radix,whereTo⟩ := params m
    have w := (ok.regs .x6 (by decide)).trans arg.width
    have r := (ok.regs .x7 (by decide)).trans arg.radix
    rw [width] at w
    rw [radix] at r
    obtain ⟨v,step,next⟩ := countdown m.1 m.2 core (ret.trans (if_pos m)) w r
      ((ok.regs .x9 (by decide)).trans (marks m)) whereTo
    rw [if_pos m]
    exact ⟨_,step,next⟩
  · rw [if_neg m]
    refine ⟨u,.refl _,core,ret.trans (if_neg m),?_⟩
    intro lower upper
    exact (m ⟨by omega,upper⟩).elim

theorem one (digit : Digit I) (hi : i < 144) (cur : Ready I ra sp (i+1) s) :
    ∃ t d c, Steps image s d c t ∧ d ≤ c ∧
      c ≤ (site i).count + (if mark i then 2 else 0) + 432 ∧
      (Fail ra t ∨ Ready I ra sp i t) := by
  obtain ⟨t, start, setup⟩ := call i hi cur.here
  obtain ⟨arg, inv, marks⟩ := arguments cur hi setup
  obtain ⟨u,d,c,run,le,bound,save,out⟩ := digit i hi t arg inv
  rcases out with fail | ⟨ok,mem⟩
  · exact ⟨_,_,_, start.trans run, by omega, by omega,
      .inl ⟨fail,save.trans (setup.x1.trans cur.link)⟩⟩
  obtain ⟨v,step,next⟩ := advance hi cur setup arg marks ok save mem
  exact ⟨_,_,_,(start.trans run).trans step, by omega, by omega, .inr next⟩

theorem walk (digit : Digit I) (hi : i ≤ 144) (cur : Ready I ra sp i s) :
    ∃ t d c, Steps image s d c t ∧ d ≤ c ∧ c ≤ cost i ∧
      (Fail ra t ∨ Ready I ra sp 0 t) := by
  induction i generalizing s with
  | zero => exact ⟨s,0,0,.refl _,le_rfl,le_rfl,.inr cur⟩
  | succ i ih =>
    obtain ⟨u,d,c,run,le,bound,out⟩ := one digit (by omega : i < 144) cur
    rw [cost]
    rcases out with fail | next
    · exact ⟨_,_,_,run,le,by omega,.inl fail⟩
    obtain ⟨t,d',c',path,le',bound',result⟩ := ih (by omega) next
    exact ⟨_,_,_,run.trans path,by omega,by omega,result⟩

/-- The 144 digit calls cost at most 62,208 cycles. The ordinary caller
adds 436 cycles including the marks loop, with no further HASH. -/
theorem run (digit : Digit I) (here : s.pc = 0x67fc) (field : s.getReg .x3 = 0x70d68)
    (low : s.getReg .x4 = 17288) (temp : s.getReg .x5 = 0x72000)
    (limit : s.getReg .x8 = 0x720d0) (mem : I 144 s.mem) :
    ∃ t d c, Steps image s d c t ∧ d ≤ c ∧ c ≤ 62644 ∧
      t.getReg .x1 = s.getReg .x1 ∧ (t.pc = 0x68dc ∨
        (t.pc = 0x68b4 ∧ t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x3 = 0x6ffe8 ∧
         t.getReg .x4 = 640 ∧ t.getReg .x5 = 0x72000 ∧ t.getReg .x8 = 0x720d0 ∧ I 0 t.mem)) := by
  have start : Ready I (s.getReg .x1) (s.getReg .x2) 144 s := by
    refine ⟨⟨rfl,rfl,field,?_,temp,limit,mem⟩,here,fun _ h => False.elim (by omega)⟩
    rw [show bits 144 = 17288 by decide +kernel]
    exact low
  obtain ⟨t,d,c,path,le,bound,out⟩ := walk digit (by decide : 144 ≤ 144) start
  rw [show cost 144 = 62644 by decide +kernel] at bound
  refine ⟨_,_,_,path,le,bound,?_⟩
  rcases out with fail|ok
  · exact ⟨fail.2,.inl fail.1⟩
  · exact ⟨ok.link,.inr ⟨ok.here,ok.base,ok.field,ok.low,ok.temp,ok.limit,ok.mem⟩⟩

end Alias29.U2752.Signer.PackCommon
