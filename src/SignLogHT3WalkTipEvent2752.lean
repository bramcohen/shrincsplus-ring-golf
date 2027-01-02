import SignLogHT3WalkDescendEvent2752

/-!
The tip event of the HT3 first pass (docs/reduction/HT3FirstPassWalk2752.md, event 3).

* `recLeft_update`, `beta_update` : one more record at frame `k` lowers the record part of `mu`
  by `recCost (c k)` and `beta` by one.
* `Store.regs` : an insertion keeps every register outside the seek, hash and twin scratch.
* `Records.after_tip` : a tip insertion keeps the record pointers of every join.
* `Inv.tip` : at `seek k` on a tip with room, one HASH block and at most `85 + 7 c_k + 8`
  ordinary cycles reach `resume k` with `c k + 1`. `mu` falls by at least the cycles, `beta` by
  the block.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

variable {im : Image} {b : Word} {r s t u v : MachineState} {M : Nat → Nat} {c st : Nat → Nat}
  {cur : Nat → Word} {k : Nat}

theorem recLeft_update (c : Nat → Nat) (lo : 2 ≤ k) (hi : k < 824) (room : c k < cap k) :
    (∑ j ∈ nodes, recLeft (cap j) (Function.update c k (c k + 1) j)) + recCost (c k) =
      ∑ j ∈ nodes, recLeft (cap j) (c j) := by
  have mem : k ∈ nodes := Finset.mem_Ico.mpr ⟨lo, hi⟩
  have e := sum_update nodes (fun i x => recLeft (cap i) x) c mem (c k + 1)
  have mono := recSum_mono (Nat.succ_le_of_lt room)
  have split : recLeft (cap k) (c k) = recLeft (cap k) (c k + 1) + recCost (c k) := by
    unfold recLeft
    rw [recSum_succ] at mono ⊢
    omega
  omega

theorem beta_update (c : Nat → Nat) (lo : 2 ≤ k) (hi : k < 824) (room : c k < cap k) :
    beta (Function.update c k (c k + 1)) + 1 = beta c := by
  have mem : k ∈ nodes := Finset.mem_Ico.mpr ⟨lo, hi⟩
  have e := sum_update nodes (fun i x => cap i - x) c mem (c k + 1)
  unfold beta
  omega

/-- The registers an insertion may change. -/
def storeScratch : List Reg := TopSeek.scratch ++ TopHash.clobber ++ [.x8, .x9, .x16, .x19, .x26]

theorem Store.regs (keep : TopSeek.Kept s t) {a : BitVec 256} {l rr : Word} {m : Nat}
    (saved : TopHash.Saved t u a l rr m) {n : Nat} {base : Word} (exit : TopTwins.Exit u v n base)
    (i : Reg) (hi : i ∉ storeScratch) : v.getReg i = s.getReg i := by
  obtain ⟨p, parsed, _, entry⟩ := saved
  simp only [storeScratch, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hi
  rw [exit.regs i (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto),
    entry.kept i (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto),
    parsed.regs i (by tauto), keep.regs i (by tauto)]

theorem kept_store {i : Reg} (h : i ∈ kept) : i ∉ storeScratch := by
  simp only [kept, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem InList.grow {c' : Nat → Nat} (hs : Heap r s c st cur) (hv : Heap r v c' st cur)
    (le : ∀ j, 2 ≤ j → j < 824 → c j ≤ c' j) {j : Nat} {p : Word} (lo : 2 ≤ j) (hj : j < 824)
    (h : InList s j p) : InList v j p := by
  obtain ⟨i, eq, room⟩ := h
  have a := hs.start j (by omega) hj
  have b := hv.start j (by omega) hj
  have e1 := hs.finish j lo hj
  have e2 := hv.finish j lo hj
  have := le j lo hj
  exact ⟨i, by rw [b, ← a]; exact eq, by rw [b, e2]; rw [a, e1] at room; omega⟩

theorem Records.after_tip (rec : Records s) (shape : Shape r M) (hs : Heap r s c st cur)
    (hv : Heap r v (Function.update c k (c k + 1)) st cur) (lo : 412 ≤ k) (hk : k < 824)
    (keep : ∀ q, q ≠ frame k → ¬ portArea q → ¬ listArea r k q → v.getMem q = s.getMem q) :
    Records v := by
  have le : ∀ j, 2 ≤ j → j < 824 → c j ≤ Function.update c k (c k + 1) j := by
    intro j _ _
    by_cases h : j = k
    · subst h; simp
    · rw [Function.update_of_ne h]
  intro j j1 j2 p hp bb hb
  have hp' : InList s j p := by
    obtain ⟨i, eq, room⟩ := hp
    have a := hs.start j (by omega) (by omega)
    have bb' := hv.start j (by omega) (by omega)
    have e1 := hs.finish j j1 (by omega)
    have e2 := hv.finish j j1 (by omega)
    rw [Function.update_of_ne (by omega)] at e2
    exact ⟨i, by rw [a, ← bb']; exact eq, by rw [a, e1]; rw [bb', e2] at room; omega⟩
  obtain ⟨i, eq, room⟩ := hp'
  have llo := shape.listLo j j1 (by omega)
  have ltop := shape.listTop j j1 (by omega)
  have st0 := hs.start j (by omega) (by omega)
  have e1 := hs.finish j j1 (by omega)
  have bnd := hs.bound j j1 (by omega)
  have off : (p+16).toNat = p.toNat + 16 := by
    rw [BitVec.toNat_add, show (16 : Word).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
  have same : v.getMem (p+16) = s.getMem (p+16) := by
    apply keep
    · intro e; have := congrArg BitVec.toNat e
      rw [off, frame_nat (by omega)] at this; omega
    · unfold portArea; omega
    · unfold listArea
      have ap := shape.apart j k j1 (by omega) hk
      rw [st0] at eq
      omega
  rw [same]
  exact InList.grow hs hv le (by omega) (by omega)
    (rec j j1 j2 p ⟨i, eq, room⟩ bb hb)

theorem Inv.tip (inv : Inv b r M (.seek k) s c st cur)
    (seek : CodeAt im b TopSeek.code) (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (lo : 412 ≤ k) (hk : k < 824) (room : c k < cap k) (hash : Hash) :
    ∃ v o, FixedSegment im hash (Eq v) s 1 o ∧ o ≤ 7 * c k + 93 ∧
      Inv b r M (.resume k) v (Function.update c k (c k + 1)) st cur ∧
      o + mu r (.resume k) (Function.update c k (c k + 1)) st cur < mu r (.seek k) c st cur ∧
      1 + beta (Function.update c k (c k + 1)) = beta c := by
  have ports : TopHash.Ports s := by
    obtain ⟨a1, a2, a3, a4, a5⟩ := inv.ports
    exact ⟨(inv.regs .x5 (by decide)).trans a1, (inv.regs .x10 (by decide)).trans a2,
      (inv.regs .x11 (by decide)).trans a3, (inv.regs .x12 (by decide)).trans a4,
      (inv.regs .x27 (by decide)).trans a5⟩
  have ptr : s.getReg .x4 = frame k := inv.ptr
  obtain ⟨span, roomW, tipW, ready, space, fit, modEq, aligned, entries, slotRoom, fa, before⟩ :=
    inv.heap.tip_inputs inv.shape ports ptr lo hk room
  have x6 : s.getReg .x6 = frame 1 := (inv.regs .x6 (by decide)).trans inv.rootReg
  have nr : s.getReg .x4 ≠ s.getReg .x6 := by
    rw [ptr, x6]; intro e; have := congrArg BitVec.toNat e
    rw [frame_nat (by omega), frame_nat (by decide)] at this; omega
  obtain ⟨t, u, v, kk, run, hkk, exit, vpc, keep, x4t, _, _, saved⟩ :=
    tip_event seek tips twins inv.pc nr inv.mode span roomW tipW ready space fit modEq
      aligned entries slotRoom fa before hash
  have store : Store s t u v (c k) (TopSeek.loc b 65 + 308) :=
    ⟨keep.mem, x4t, ⟨_, _, _, _, saved⟩, exit⟩
  have hv := inv.heap.after_store inv.shape ptr (by omega) hk room store
  have memKeep := store_mem inv.heap inv.shape ptr (by omega) hk room store
  have regs (i : Reg) (hi : i ∉ storeScratch) : v.getReg i = s.getReg i :=
    Store.regs keep saved exit i hi
  -- the parent received its drawn record
  have k2 : 2 ≤ k := by omega
  have parentAnc : Anc (k/2) k := ⟨1, le_rfl, by simp, by omega⟩
  obtain ⟨pcur, _⟩ := inv.above (k/2) parentAnc
  have pj := inv.joinOk (k/2) (by omega) (by omega) (fun _ h => by cases h)
  have child : k = drawChild (k/2) (st (k/2)) := by
    have := inv.path 0 (by simp only [Point.frame]; simp; omega)
    simpa [Point.frame] using this
  have ne1 : otherChild (k/2) (st (k/2)) ≠ k := by
    have hc := child; unfold drawChild at hc; unfold otherChild; omega
  refine ⟨v, 6 + (79 + kk), run.fixed, by omega, ⟨inv.shape, hv, ?_, inv.rootReg, inv.ports, ?_, vpc,
    ?_, ⟨by simp only [Point.frame]; omega, hk, fun _ h => by cases h; exact k2⟩, inv.path, ?_, inv.fresh, ?_, ?_,
    ?_⟩, ?_, ?_⟩
  · intro i hi; rw [regs i (kept_store hi)]; exact inv.regs i hi
  · rw [regs .x7 (by decide)]; exact inv.mode
  · simp only [Point.frame]
    rw [exit.regs .x4 (by decide)]
    obtain ⟨p, parsed, _, entry⟩ := saved
    rw [entry.kept .x4 (by decide), parsed.regs .x4 (by decide), x4t, ptr]
  · intro a ha
    simp only [Point.frame] at ha
    obtain ⟨hc, hr⟩ := inv.above a ha
    refine ⟨hc, fun h2 => ?_⟩
    have ne : a ≠ k := by
      obtain ⟨i, hi, eq, _⟩ := ha
      intro e; rw [e] at eq
      have : k / 2^i < k := Nat.div_lt_self (by omega) (Nat.one_lt_two_pow (by omega))
      omega
    rw [Function.update_of_ne ne]; exact hr h2
  · intro j j1 j2 hj
    have h := inv.joinOk j j1 j2 (fun _ h => by cases h)
    have nj : j ≠ k/2 := hj k rfl
    have d1 : drawChild j (st j) ≠ k := by
      intro e; apply nj; unfold drawChild at e; omega
    have d2 : otherChild j (st j) ≠ k := by
      intro e; apply nj; unfold otherChild at e; omega
    exact ⟨by rw [Function.update_of_ne d2]; exact h.other,
      fun z => by rw [Function.update_of_ne d1]; exact h.drawn z,
      fun z => by rw [Function.update_of_ne d1]; exact h.suspended z⟩
  · intro k' hk'
    cases hk'
    refine ⟨by rw [Function.update_of_ne ne1]; exact pj.other, child, ?_, pcur⟩
    rw [Function.update_self]
    have := pj.drawn pcur
    rw [← child] at this
    omega
  · exact Records.after_tip inv.records inv.shape inv.heap hv lo hk memKeep
  · have e := recLeft_update c k2 hk room
    have cr : seekCredit k ≥ 50 := by unfold seekCredit; omega
    simp only [mu, credit, recCost] at e ⊢
    omega
  · have := beta_update c k2 hk room; omega

#print axioms recLeft_update
#print axioms beta_update
#print axioms Store.regs
#print axioms Records.after_tip
#print axioms Inv.tip

end Alias29.U2752.SignerLog.HT3Walk
