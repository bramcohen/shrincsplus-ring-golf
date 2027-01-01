import SignLogHT3WalkInv2752

/-!
The descent event of the HT3 first pass (docs/reduction/HT3FirstPassWalk2752.md, event 2).

* `Heap.congr`, `Records.of_mem` : the heap and record invariants read memory only.
* `OnPath.child`, `Anc.child` : the draw path and the ancestors one level down.
* `Inv.descend` : at `seek k` on a demanding join with room, at most 18 steps reach
  `seek (drawChild k (st k))` with the same counts, STEPs and cursors. `mu` falls by exactly 18.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

variable {im : Image} {b : Word} {r s t : MachineState} {M : Nat → Nat} {c st : Nat → Nat}
  {cur : Nat → Word} {k : Nat}

theorem Heap.congr (h : Heap r s c st cur) (mem : t.mem = s.mem) : Heap r t c st cur := by
  have g (q : Word) : t.getMem q = s.getMem q := by simp only [MachineState.getMem, mem]
  refine ⟨?_, ?_, h.bound, ?_, ?_, ?_⟩
  · intro j a b; simp only [listStart, g]; exact h.start j a b
  · intro j a b; simp only [listEnd, g]; exact h.finish j a b
  · intro j a b; simp only [TopSeek.word, g]; exact h.step j a b
  · intro j a b; simp only [TopSeek.word, g]; exact h.cursor j a b
  · intro q n; rw [g]; exact h.outside q n

theorem Records.of_mem (h : Records s) (mem : t.mem = s.mem) : Records t :=
  Records.congr mem h

theorem div_pow_succ (n i : Nat) : n / 2^(i+1) = n / 2 / 2^i := by
  rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]

theorem child_div (k x : Nat) (i : Nat) : (2*k + x % 2) / 2^(i+1) = k / 2^i := by
  rw [div_pow_succ]
  have : (2*k + x % 2) / 2 = k := by omega
  rw [this]

theorem OnPath.child (h : OnPath st k) :
    OnPath st (drawChild k (st k)) := by
  intro i hi
  cases i with
  | zero =>
    simp only [Nat.pow_zero, Nat.div_one, zero_add, Nat.pow_one] at hi ⊢
    unfold drawChild at hi ⊢
    rw [show (2*k + st k % 2) / 2 = k by omega]
  | succ i =>
    unfold drawChild at hi ⊢
    rw [child_div] at hi ⊢
    rw [child_div]
    exact h i hi

theorem Anc.child {a x : Nat} (lo : 1 ≤ k) (h : Anc a (2*k + x % 2)) : a = k ∨ Anc a k := by
  obtain ⟨i, hi, eq, ha⟩ := h
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rw [child_div] at eq
  cases i with
  | zero => left; simpa using eq
  | succ i => right; exact ⟨i+1, by omega, eq, ha⟩

theorem kept_safe {i : Reg} (h : i ∈ kept) : i ∉ TopSeek.scratch := by
  simp only [kept, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem Inv.descend (inv : Inv b r M (.seek k) s c st cur) (code : CodeAt im b TopSeek.code)
    (lo : 1 ≤ k) (hk : k < 412) (dem : cur k = 0) (room : 2 ≤ k → c k < cap k) :
    ∃ t n, Steps im s n n t ∧ n ≤ 18 ∧
      Inv b r M (.seek (drawChild k (st k))) t c st cur ∧
      mu r (.seek (drawChild k (st k))) c st cur + 18 = mu r (.seek k) c st cur := by
  have fk := frame_nat (j := k) (by omega)
  have ptr : s.getReg .x4 = frame k := inv.ptr
  have span : TopSeek.Span (frame k) 64 := by unfold TopSeek.Span; rw [fk]; unfold MEMORY_BYTES; omega
  have left : TopSeek.word s (frame k) 16 = frame (2*k) := by
    rw [word_lo s _ 16 rfl rfl, lo32,
      inv.heap.static inv.shape lo (by omega) 16 (by decide) (by decide) (by decide) (by decide)]
    have l := inv.shape.left k lo (by omega)
    rw [lo32, if_pos hk] at l; exact l
  have step := inv.heap.step k lo hk
  have cursor : TopSeek.word s (frame k) 28 = 0 := (inv.heap.cursor k lo hk).trans dem
  have x6 : s.getReg .x6 = frame 1 := (inv.regs .x6 (by decide)).trans inv.rootReg
  have stepMod : (BitVec.ofNat 64 (st k)).toNat % 2 = st k % 2 := by
    rw [BitVec.toNat_ofNat]
    by_cases h : st k < 2^64
    · rw [Nat.mod_eq_of_lt h]
    · rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
  -- the run
  obtain ⟨t, n, run, hn, tpc, x4t, keep⟩ :
      ∃ t n, Steps im s n n t ∧ n ≤ 18 ∧ t.pc = b ∧
        t.getReg .x4 = frame (drawChild k (st k)) ∧ TopSeek.Kept s t := by
    by_cases root : k = 1
    · subst root
      obtain ⟨t, run, tpc, x4t, keep⟩ := descend_root code inv.pc ptr x6 inv.mode span left step cursor
      refine ⟨t, 13, run, by decide, tpc, ?_, keep⟩
      rw [x4t, stepMod]; rfl
    · have nr : frame k ≠ s.getReg .x6 := by
        rw [x6]; intro e; have := congrArg BitVec.toNat e
        rw [fk, frame_nat (by decide)] at this; omega
      have space : (TopSeek.word s (frame k) 4).ult (TopSeek.word s (frame k) 8) = true := by
        have endN : (TopSeek.word s (frame k) 4).toNat = listStart r k + 32 * c k := by
          rw [word_hi s _ 4 0 rfl rfl, hi32, BitVec.add_zero, toNat_zext32,
            ← inv.heap.finish k (by omega) (by omega)]; rfl
        have limN : (TopSeek.word s (frame k) 8).toNat = listStart r k + 32 * cap k := by
          rw [word_lo s _ 8 rfl rfl, lo32,
            inv.heap.static inv.shape lo (by omega) 8 (by decide) (by decide) (by decide) (by decide)]
          exact inv.shape.limit k (by omega) (by omega)
        simp only [BitVec.ult, decide_eq_true_eq]; rw [endN, limN]
        have := room (by omega); omega
      obtain ⟨t, run, tpc, x4t, keep⟩ :=
        descend_join code inv.pc ptr nr inv.mode (by omega) span space left step cursor
      refine ⟨t, 18, run, le_rfl, tpc, ?_, keep⟩
      rw [x4t, stepMod]; rfl
  have mem : t.mem = s.mem := keep.mem
  have hchild : drawChild k (st k) < 824 := by unfold drawChild; omega
  refine ⟨t, n, run, hn, ⟨inv.shape, inv.heap.congr mem, ?_, inv.rootReg, inv.ports, ?_, tpc, x4t,
    ⟨by simp only [Point.frame, drawChild]; omega, hchild, (fun _ h => by cases h)⟩, inv.path.child, ?_, inv.fresh,
    (fun j a b' _ => inv.joinOk j a b' (fun _ h => by cases h)), (fun _ h => by cases h),
    inv.records.of_mem mem⟩, ?_⟩
  · intro i hi; rw [keep.regs i (kept_safe hi)]; exact inv.regs i hi
  · rw [keep.regs .x7 (by decide)]; exact inv.mode
  · intro a ha
    rcases Anc.child lo ha with rfl | h
    · exact ⟨dem, room⟩
    · exact inv.above a h
  · have := seekCredit_child lo hk (st k % 2) (Nat.mod_lt _ (by decide))
    simp only [mu, credit, drawChild]
    omega

#print axioms Heap.congr
#print axioms OnPath.child
#print axioms Anc.child
#print axioms Inv.descend

end Alias29.U2752.SignerLog.HT3Walk
