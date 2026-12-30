import SignLogHT3JoinPaths2752

/-!
The range at a join in mode one (docs/reduction/SignLogHT3WalkReturnPlan2752.md,
"Join phase design", events 2 to 4). The range starts at `loc 24` with the partner cursor at
record `p₀ ≤ min (owed x) (c other)`. Here `x` = STEP < `stepCap`, and `m = min (owed x) (c other) - p₀`.

* `JAt.range` : either the row is exhausted and STEP advances (at most `25 + 4m` steps, back at
  the seek with no cursor), or the scan hits at partner `p₀ + i + 1` (`i < m`). In that case
  one pair record is inserted at `f` in one HASH block and at most `15 + 4(i+1) + 73 + 7·c f`
  cycles, and the cursor is saved.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc Span Kept word label)

variable {im : Image} {b : Word} {r q s u : MachineState} {M : Nat → Nat} {f : Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

theorem JAt.range (code : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (h : JAt b r M b f c st cur q s) (keep : Kept s u) (pc : u.pc = loc b 24)
    {p₀ : Nat} (at24 : AtRange q u f (st f) p₀) (lt : st f < stepCap f)
    (hp : p₀ ≤ owed (st f)) (hc : p₀ ≤ c (otherChild f (st f))) (room : c f < cap f)
    (hash : Hash) :
    (∃ t n, Steps im u n n t ∧
        n ≤ 25 + 4 * (min (owed (st f)) (c (otherChild f (st f))) - p₀) ∧
        JAt b r M b f c (Function.update st f (st f + 1)) (Function.update cur f 0) q t) ∨
    (∃ v i kk n, p₀ + i < min (owed (st f)) (c (otherChild f (st f))) ∧ n ≤ 15 + 4 * (i + 1) ∧
        FixedSegment im hash (Eq v) u 1 (n + (5 + (60 + kk))) ∧
        kk ≤ 7 * c f + 8 ∧
        ∃ y : Word, y.toNat = listStart q (otherChild f (st f)) + 32 * (p₀ + i + 1) ∧
        JAt b r M b f (Function.update c f (c f + 1)) st (Function.update cur f y) q v) := by
  have lo := h.lo; have hf := h.hi
  set x := st f with hx
  have hu := h.kept_move keep pc at24.ptr
  have regs : DrawRegs u f x := ⟨at24.drawn, at24.partner, at24.step, at24.side⟩
  have sc : stepCap f ≤ 2*7183+1 := by have := cap_small (2*f); unfold stepCap; omega
  have small : x < 2^32 := by omega
  have d2 : f < drawChild f x := by unfold drawChild; omega
  have d3 : drawChild f x < 824 := by unfold drawChild; omega
  have o2 : f < otherChild f x := by unfold otherChild; omega
  have o3 : otherChild f x < 824 := by unfold otherChild; omega
  have mode : u.getReg .x7 ≠ 0 := by rw [hu.mode]; decide
  have pS : Span (u.getReg .x8) 64 := by rw [at24.partner]; exact frame_span o3
  have dS : Span (u.getReg .x9) 64 := by rw [at24.drawn]; exact frame_span d3
  have oSh := hu.shape
  have olo := oSh.listLo _ (by omega) o3
  have otop := oSh.listTop _ (by omega) o3
  have dlo := oSh.listLo _ (by omega) d3
  have dtop := oSh.listTop _ (by omega) d3
  have oal := oSh.listAlign _ (by omega) o3
  have dal := oSh.listAlign _ (by omega) d3
  have ocap := hu.mem.bound _ o2 o3
  have dcap := hu.mem.bound _ d2 d3
  have mb : (0xff6000 : Nat) ≤ MEMORY_BYTES := by unfold MEMORY_BYTES; omega
  have mb2 : MEMORY_BYTES < 2^64 := by unfold MEMORY_BYTES; omega
  have um : u.mem = u.mem := rfl
  have li := long_iff hu.heap hu.mem hu.shape hu.top um (by omega) hf regs small
  have curN := current_nat hu.heap hu.mem hu.shape hu.top um (by omega) hf regs small
  by_cases lg : TopSeek.long u = true
  · -- the drawn child has no record at x / 2: advance
    obtain ⟨t, run, tpc, keepT, x4, x13⟩ := draw_long code pc mode pS dS lg
    obtain ⟨w, run2, hw⟩ := h.advance code tpc (keep.trans keepT) (by rw [x4, at24.ptr])
      (by rw [x13, at24.step]) lt
    exact .inl ⟨w, 11 + 4, run.trans run2, by omega, hw⟩
  · have short : TopSeek.long u = false := Bool.eq_false_iff.mpr lg
    have hd : x / 2 < c (drawChild f x) := by have := mt li.mpr lg; omega
    have cl := clipped_nat hu.heap hu.mem hu.shape hu.top um (by omega) hf regs small mode short
    have slotN (i : Nat) (hi : p₀ + i ≤ min (owed x) (c (otherChild f x))) :
        (u.getReg .x16 + BitVec.ofNat 64 (32*i)).toNat =
          listStart q (otherChild f x) + 32 * (p₀ + i) := by
      rw [BitVec.toNat_add, at24.cursor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 32*i) (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    obtain ⟨t, k, run, keepT, rc, x4, x13, x14, x20, out⟩ :=
      draw_scan_one code pc mode pS dS short (by unfold Span; rw [curN]; omega) (min (owed x) (c (otherChild f x)) - p₀)
        (by rw [cl, at24.cursor]; omega)
        (fun i hi => by unfold Span; rw [slotN i (by omega)]; omega)
    rcases out with ⟨tpc, hk⟩ | ⟨tpc, i, hi, hk, x16, _, _⟩
    · obtain ⟨w, run2, hw⟩ := h.advance code tpc (keep.trans keepT) (by rw [x4, at24.ptr])
        (by rw [x13, at24.step]) lt
      exact .inl ⟨w, _, run.trans run2, by omega, hw⟩
    · have ht := hu.kept_move keepT tpc (x4.trans at24.ptr)
      have hmi : p₀ + i < min (owed x) (c (otherChild f x)) := by omega
      have hmo := Nat.min_le_left (owed x) (c (otherChild f x))
      have hmc := Nat.min_le_right (owed x) (c (otherChild f x))
      have at43 : MatchAt q t f x (p₀ + i + 1) :=
        ⟨x4.trans at24.ptr, by rw [x14]; exact at24.side,
          by rw [x16, slotN (i+1) (by omega)]; ring, by rw [x20, curN]⟩
      obtain ⟨v, kk, seg, hkk, vpc, vptr, vregs, vheap, vkeep⟩ :=
        match_one code tips twins ht.shape ht.heap ht.mem ht.top ht.portsS ht.x6 ht.mode tpc at43
          lo hf room hd (by omega) (by omega) hash
      have x16N : (t.getReg .x16).toNat = listStart q (otherChild f x) + 32 * (p₀ + i + 1) :=
        at43.cursor
      have hmi : p₀ + i < min (owed x) (c (otherChild f x)) := by omega
      refine .inr ⟨v, i, kk, _, hmi, by omega, FixedSegment.steps run seg, hkk, t.getReg .x16,
        x16N, ?_⟩
      · refine h.move (vpc) vheap ((LazyKeep.of_mem (keep.trans keepT).mem).trans vkeep)
          (fun j hj => by
            have hk := jkept_kept j hj
            rw [vregs j (kept_store hk) (kept_safe hk), keepT.regs j (kept_safe hk),
              keep.regs j (kept_safe hk)])
          (by rw [vregs .x7 (by decide) (by decide), keepT.regs .x7 (by decide),
            keep.regs .x7 (by decide)])
          vptr (fun j hj => Function.update_of_ne (by omega) _ _) h.stepOk (fun j a b' => ?_)
          (fun _ _ => rfl) (fun j e => Function.update_of_ne e _ _)
        by_cases e : j = f
        · rw [e]
          intro _
          rw [← hx]
          refine ⟨lt, p₀ + i + 1, by omega, by omega, ?_, ?_⟩
          · rw [Function.update_of_ne (by omega)]; omega
          · rw [Function.update_self, ← h.start _ (by omega) o3]; exact x16N
        · exact curOk_other (f := f) (h.curOk j a b') (by omega)
            (fun k _ => by by_cases ek : k = f
                           · subst ek; rw [Function.update_self]; omega
                           · rw [Function.update_of_ne ek])
            (fun k hk => Function.update_of_ne (by omega) _ _) rfl (Function.update_of_ne e _ _)

#print axioms JAt.range

end Alias29.U2752.SignerLog.HT3Walk
