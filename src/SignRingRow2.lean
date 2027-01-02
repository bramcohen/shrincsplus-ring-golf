import SignRingCopy

namespace Alias29.U2752.Signer.Scan.Row2
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

set_option maxHeartbeats 1100000
set_option maxRecDepth 6500

section
def src (a i : Nat) := word (a + 32*i)

def dst : Mode → Nat → Word
  | .siblings, i => word (0x70060 + 24*i)
  | .labels, i => word (0x44000 + 32*i)

def Input (a n : Nat) : Mode → Prop
  | .siblings => a = 8288 ∧ n = 44
  | .labels => 0x80000 ≤ a ∧ a % 8 = 0 ∧ a + 32*n ≤ 2^24 ∧ n ≤ 512

variable {m : Mode} {a n i j : Nat} {k d p : Word} {s t : MachineState}

theorem Lane.bounds (h : Lane k) : k.toNat ≤ 16 ∧ k.toNat % 8 = 0 := by
  rcases h with rfl|rfl|rfl <;> decide

theorem Input.cap (h : Input a n m) : n ≤ 512 := by
  cases m <;> unfold Input at h <;> omega

theorem Input.bounds (h : Input a n m) : a + 32*n ≤ 2^24 ∧ a % 8 = 0 := by
  cases m <;> unfold Input at h <;> omega

private theorem plus_nat {b : Nat} (hb : b ≤ 2^24) (hk : Lane k) :
    (word b + k).toNat = b + k.toNat := by
  have := hk.bounds
  rw [BitVec.toNat_add, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b < 2^64),
    Nat.mod_eq_of_lt (by omega)]

theorem src_nat (h : Input a n m) (hi : i < n) (hk : Lane k) :
    (src a i + k).toNat = a + 32*i + k.toNat := by
  have := h.bounds
  exact plus_nat (by omega) hk

theorem dst_nat (hi : i < 512) (hk : Lane k) :
    (dst m i + k).toNat = (match m with
      | .siblings => 0x70060 + 24*i
      | .labels => 0x44000 + 32*i) + k.toNat := by
  cases m <;> exact plus_nat (by omega) hk

theorem separate (h : Input a n m) (hi : i < n) (hj : j < n) (hk : Lane k) (hd : Lane d) :
    src a i + k ≠ dst m j + d := by
  intro eq
  have c := h.cap
  have lt := congrArg BitVec.toNat eq
  rw [src_nat h hi hk, dst_nat (by omega) hd] at lt
  have := hk.bounds
  have := hd.bounds
  cases m <;> unfold Input at h <;> simp only at lt <;> omega

theorem distinct (hi : i < 512) (hj : j < 512) (ne : i ≠ j) (hk : Lane k) (hd : Lane d) :
    dst m i + k ≠ dst m j + d := by
  intro eq
  have lt := congrArg BitVec.toNat eq
  rw [dst_nat hi hk, dst_nat hj hd] at lt
  have := hk.bounds
  have := hd.bounds
  cases m <;> simp only at lt <;> omega

theorem safe (h : Input a n m) (hi : i < n) : Safe (src a i) (dst m i) := by
  have cap := h.cap
  have bs := h.bounds
  refine ⟨?_, ?_, fun _ _ hk hd => separate h hi hi hk hd⟩
  · intro k hk
    have := hk.bounds
    simp only [accessValid, rangeValid, MEMORY_BYTES, Bool.and_eq_true, decide_eq_true_eq,
      src_nat h hi hk]
    omega
  · intro k hk
    have := hk.bounds
    simp only [accessValid, rangeValid, MEMORY_BYTES, Bool.and_eq_true, decide_eq_true_eq,
      dst_nat (by omega : i < 512) hk]
    cases m <;> simp only <;> omega

structure Cursor (m : Mode) (a n i : Nat) (s : MachineState) : Prop where
  pc : s.pc = if i < n then loopPC m else endPC m
  read : s.getReg (srcReg m) = src a i
  write : s.getReg (dstReg m) = dst m i
  count : s.getReg (countReg m) = word (n-i)

private theorem decrement (hi : i < n) :
    word (n-i) + 0xffffffffffffffff = word (n-(i+1)) := by
  rw [show n-i = n-(i+1)+1 by omega, word, BitVec.ofNat_add, BitVec.add_assoc,
    show BitVec.ofNat 64 1 + 0xffffffffffffffff = 0#64 from rfl, BitVec.add_zero]
  rfl

theorem Turn.advance (h : Input a n m) (cur : Cursor m a n i s) (hi : i < n)
    (r : Turn m s t) : Cursor m a n (i+1) t := by
  have cnt := r.count.trans ((congrArg (· + 0xffffffffffffffff) cur.count).trans (decrement hi))
  refine ⟨?_, ?_, ?_, cnt⟩
  · have cap := h.cap
    have flag : (word (n-(i+1)) != 0) = true ↔ i+1 < n := by
      rw [bne_iff_ne, Ne, ← BitVec.toNat_inj, word, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : n-(i+1) < 2^64), show (0 : Word).toNat = 0 from rfl]
      omega
    simp only [r.pc, cnt, flag]
  · rw [r.src, cur.read, Row2.src, Row2.src, Nat.mul_add, ← Nat.add_assoc]
    simp only [word, BitVec.ofNat_add]
    rfl
  · rw [r.dst, cur.write]
    cases m <;> simp only [Row2.dst, stride] <;>
      rw [Nat.mul_add, ← Nat.add_assoc] <;> simp only [word, BitVec.ofNat_add]

/-- Exact values and all untouched words, including padding in the label records. -/
structure Copied (m : Mode) (a i n : Nat) (s t : MachineState) : Prop where
  regs : RegsPreserved (clobber m) s t
  value : ∀ j, i ≤ j → j < n → ∀ k, Lane k → t.getMem (dst m j + k) = s.getMem (src a j + k)
  other : ∀ p, (∀ j, i ≤ j → j < n → ∀ k, Lane k → p ≠ dst m j + k) → t.getMem p = s.getMem p

theorem walk (left : Nat) (h : Input a n m) (eq : i + left = n) (cur : Cursor m a n i s) :
    ∃ t, Steps image s (10*left) (10*left) t ∧ Cursor m a n n t ∧ Copied m a i n s t := by
  induction left generalizing s i with
  | zero =>
    rw [Nat.add_zero] at eq
    subst i
    exact ⟨_, .refl s, cur, fun _ _ => rfl, fun _ _ _ => False.elim (by omega), fun _ _ => rfl⟩
  | succ left ih =>
    have hi : i < n := by omega
    have cap := h.cap
    obtain ⟨u, step, r⟩ := turn (cur.pc.trans (if_pos hi))
      (by rw [cur.read, cur.write]; exact safe h hi)
    obtain ⟨v, path, last, out⟩ := ih (i := i+1) (by omega) (r.advance h cur hi)
    refine ⟨_, (step.trans path).of_eq (by omega) (by omega), last,
      fun x hx => (out.regs x hx).trans (r.regs x hx), ?_, ?_⟩
    · intro j lo hj k hk
      by_cases same : j = i
      · subst j
        rw [out.other, r.mem, cur.read, cur.write, copy_here _ _ _ hk]
        intro q l hq d hd
        exact distinct (by omega) (by omega) (by omega) hk hd
      · rw [out.value j (by omega) hj k hk, r.mem, cur.read, cur.write]
        exact copy_other _ _ _ _ (fun _ hd => separate h hj hi hk hd)
    · intro p hp
      rw [out.other p (fun j l => hp j (by omega)), r.mem, cur.read, cur.write]
      exact copy_other _ _ _ _ (hp i le_rfl hi)
end

variable {s t : MachineState} {h a : Nat} {k p : Word}

def start (s : MachineState) := setup.res.toState s

theorem start_run (pc : s.pc = 0x6cf8) :
    Steps image s 12 12 (start s) ∧ Cursor .siblings 8288 44 0 (start s) ∧
    ∀ p, (start s).getMem p = copy s 8192 0x70018 p := by
  refine ⟨symRun_sound setup setup_at s pc True.intro, ⟨rfl,rfl,rfl,rfl⟩, ?_⟩
  intro p
  rfl

def sized (s : MachineState) := size.res.toState s

theorem height_bounds (lo : 4 ≤ h) (hi : h ≤ 6) : 0 < 8*2^h ∧ 8*2^h ≤ 512 := by
  rcases (show h = 4 ∨ h = 5 ∨ h = 6 by omega) with rfl|rfl|rfl <;> decide

theorem size_run (pc : s.pc = 0x6d50) (base : s.getReg .x2 = 0x18d0)
    (height : (s.getMem 4376).toNat = h) (lo : 4 ≤ h) (hi : h ≤ 6)
    (source : s.getReg .x19 = word a) :
    Steps image s 5 5 (sized s) ∧ Cursor .labels a (8*2^h) 0 (sized s) ∧
    (sized s).getReg .x26 = word (2^h) := by
  have ptr : s.getReg .x2 + 18446744073709549640#64 = 4376 := by rw [base]; decide
  refine ⟨symRun_sound size size_at s pc ?_, ⟨(if_pos (height_bounds lo hi).1).symm,
    source, rfl, ?_⟩, ?_⟩
  · simp only [Result.obligs, size.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ptr]
    decide
  all_goals
    simp only [sized, Result.toState_getReg, size.res, countReg, RegFile.get, E.eval,
      BinOp.eval, ptr, height]
    rcases (show h = 4 ∨ h = 5 ∨ h = 6 by omega) with rfl|rfl|rfl <;> decide

/-- The actual write set consists of field one, fields 4 through 47,
and three words in each of the active row records. -/
def Written (n : Nat) (p : Word) : Prop :=
  (∃ k, Lane k ∧ p = 0x70018 + k) ∨
  (∃ i, i < 44 ∧ ∃ k, Lane k ∧ p = dst .siblings i + k) ∨
  (∃ i, i < n ∧ ∃ k, Lane k ∧ p = dst .labels i + k)

theorem Written.bounds {n : Nat} (cap : n ≤ 512) (w : Written n p) :
    (0x70018 ≤ p.toNat ∧ p.toNat < 0x70030) ∨
    (0x70060 ≤ p.toNat ∧ p.toNat < 0x70480) ∨
    (0x44000 ≤ p.toNat ∧ p.toNat < 0x48000) := by
  rcases w with ⟨k,hk,rfl⟩ | ⟨i,hi,k,hk,rfl⟩ | ⟨i,hi,k,hk,rfl⟩
  · rcases hk with rfl|rfl|rfl <;> decide
  all_goals
    have := hk.bounds
    rw [dst_nat (by omega) hk]
    simp only
    omega

structure Output (s t : MachineState) (h : Nat) : Prop where
  pc : t.pc = 0x6d8c
  state : t.getReg .x2 = 0x18d0
  owners : t.getReg .x26 = word (2^h)
  field : ∀ k, Lane k → t.getMem (0x70018+k) = s.getMem (8192+k)
  sibling : ∀ i, i < 44 → ∀ k, Lane k → t.getMem (dst .siblings i+k) = s.getMem (src 8288 i+k)
  label : ∀ i, i < 8*2^h → ∀ k, Lane k →
    t.getMem (dst .labels i+k) = s.getMem (src (s.getReg .x19).toNat i+k)
  other : ∀ p, ¬ Written (8*2^h) p → t.getMem p = s.getMem p

theorem Output.keep (o : Output s t h) (hi : h ≤ 6) (p : Word)
    (hp : RetryWord p ∨ Bitmap.Region p ∨ p.toNat ≤ 0x1920) :
    t.getMem p = s.getMem p := by
  have cap : 8*2^h ≤ 512 := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hi
    omega
  apply o.other
  intro w
  have hw := w.bounds cap
  rcases hp with (small | high) | bit | low
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact absurd hw (by decide)
  · omega
  · unfold Bitmap.Region at bit
    omega
  · omega

private theorem label_other {n : Nat} (c : Copied .labels a 0 n s t) (cap : n ≤ 512)
    (away : p.toNat < 0x44000 ∨ 0x48000 ≤ p.toNat) : t.getMem p = s.getMem p := by
  apply c.other
  intro j _ hj d hd e
  have := hd.bounds
  rw [e, dst_nat (by omega) hd] at away
  simp only at away
  omega

private theorem sibling_other (c : Copied .siblings 8288 0 44 s t)
    (away : p.toNat < 0x70060 ∨ 0x70480 ≤ p.toNat) : t.getMem p = s.getMem p := by
  apply c.other
  intro j _ hj d hd e
  have := hd.bounds
  rw [e, dst_nat (by omega) hd] at away
  simp only at away
  omega

private theorem setup_other (s : MachineState) (away : p.toNat < 0x70018 ∨ 0x70030 ≤ p.toNat) :
    copy s 8192 0x70018 p = s.getMem p := by
  apply copy_other
  intro d hd e
  rw [e] at away
  rcases hd with rfl|rfl|rfl <;> exact absurd away (by decide)

/-- From `row2` through the exit of `copyrow`. The ordinary ring routine
must leave an aligned source buffer for the active labels in x19. -/
theorem run (pc : s.pc = 0x6cf8) (base : s.getReg .x2 = 0x18d0)
    (height : (s.getMem 4376).toNat = h) (lo : 4 ≤ h) (hi : h ≤ 6)
    (work : 0x80000 ≤ (s.getReg .x19).toNat) (aligned : (s.getReg .x19).toNat % 8 = 0)
    (bound : (s.getReg .x19).toNat + 32*(8*2^h) ≤ 2^24) :
    ∃ t, Steps image s (457+80*2^h) (457+80*2^h) t ∧ Output s t h := by
  let a := (s.getReg .x19).toNat
  obtain ⟨init, cur, first⟩ := start_run pc
  obtain ⟨u, sib, last, written⟩ := walk 44 (show Input 8288 44 .siblings from ⟨rfl, rfl⟩) rfl cur
  have state : u.getReg .x2 = 0x18d0 := (written.regs .x2 (by decide)).trans base
  have srcEq : u.getReg .x19 = word a := by
    rw [written.regs .x19 (by decide), word,
      show a = (s.getReg .x19).toNat from rfl, BitVec.ofNat_toNat]
    rfl
  have hu : (u.getMem 4376).toNat = h := by
    rw [sibling_other (p := 4376) written (by decide), first,
      setup_other (p := 4376) _ (by decide), height]
  obtain ⟨middle, cur', owners⟩ := size_run (last.pc.trans (if_neg (by decide))) state hu lo hi srcEq
  have cap := (height_bounds lo hi).2
  have data : Input a (8*2^h) .labels := ⟨work, aligned, bound, cap⟩
  obtain ⟨t, rows, done, copied⟩ := walk (8*2^h) data (by omega) cur'
  refine ⟨t, (((init.trans sib).trans middle).trans rows).of_eq (by omega) (by omega),
    done.pc.trans (if_neg (by omega)), (copied.regs .x2 (by decide)).trans state,
    (copied.regs .x26 (by decide)).trans owners, ?_, ?_, ?_, ?_⟩
  · intro k hk
    have q : 0x48000 ≤ (0x70018+k).toNat ∧ (0x70018+k).toNat < 0x70060 := by
      rcases hk with rfl|rfl|rfl <;> decide
    rw [label_other copied cap (.inr q.1)]
    change u.getMem (0x70018+k) = _
    rw [sibling_other written (.inl q.2), first, copy_here _ _ _ hk]
  · intro i hi' k hk
    have := hk.bounds
    have q : 0x48000 ≤ (dst .siblings i+k).toNat := by
      rw [dst_nat (by omega) hk]
      simp only
      omega
    rw [label_other copied cap (.inr q)]
    change u.getMem (dst .siblings i+k) = _
    rw [written.value i (by omega) hi' k hk, first, setup_other]
    left
    rw [src_nat (m := .siblings) (a := 8288) (n := 44) ⟨rfl,rfl⟩ hi' hk]
    omega
  · intro i hi' k hk
    have q : 0x80000 ≤ (src a i+k).toNat := by
      rw [src_nat data hi' hk]
      unfold a
      omega
    rw [copied.value i (by omega) hi' k hk]
    change u.getMem (src a i+k) = _
    rw [sibling_other (p := src a i+k) written (.inr (by omega)), first,
      setup_other (p := src a i+k) _ (.inr (by omega))]
  · intro p hp
    rw [copied.other p (fun i _ h' k hk e => hp (.inr (.inr ⟨i,h',k,hk,e⟩)))]
    change u.getMem p = _
    rw [written.other p (fun i _ h' k hk e => hp (.inr (.inl ⟨i,h',k,hk,e⟩))), first]
    exact copy_other _ _ _ _ (fun k hk e => hp (.inl ⟨k,hk,e⟩))

end Alias29.U2752.Signer.Scan.Row2
