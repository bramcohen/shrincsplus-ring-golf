import SignLogHT3WalkAdvance2752
import SignLogHT3WalkDraw2752

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
section
open RiscvZkvm.Rv64
def drawChild (j x : Nat) : Nat := 2*j + x % 2
def otherChild (j x : Nat) : Nat := 2*j + 1 - x % 2
def owed (x : Nat) : Nat := x / 2 + x % 2

def Anc (a k : Nat) : Prop := ∃ i, 1 ≤ i ∧ a = k / 2^i ∧ 1 ≤ a

def OnPath (st : Nat → Nat) (k : Nat) : Prop :=
  ∀ i, 1 ≤ k / 2^(i+1) → k / 2^i = drawChild (k / 2^(i+1)) (st (k / 2^(i+1)))

inductive Point where
  | seek (k : Nat)
  | resume (k : Nat)

def Point.frame : Point → Nat
  | .seek k => k
  | .resume k => k

def pos (r : MachineState) (j x : Nat) (y : Word) : Nat :=
  (y.toNat - listStart r (otherChild j x)) / 32

structure JoinOk (r : MachineState) (c st : Nat → Nat) (cur : Nat → Word) (j : Nat) : Prop where
  other : c (otherChild j (st j)) = owed (st j)
  drawn : cur j = 0 → c (drawChild j (st j)) = st j / 2
  suspended : cur j ≠ 0 → c (drawChild j (st j)) = st j / 2 + 1 ∧
    ∃ i, 1 ≤ i ∧ i ≤ owed (st j) ∧
      (cur j).toNat = listStart r (otherChild j (st j)) + 32 * i

structure Received (c st : Nat → Nat) (cur : Nat → Word) (k : Nat) : Prop where
  other : c (otherChild (k/2) (st (k/2))) = owed (st (k/2))
  child : k = drawChild (k/2) (st (k/2))
  count : c k = st (k/2) / 2 + 1
  fresh : cur (k/2) = 0

def kept : List Reg := [.x2, .x3, .x5, .x6, .x10, .x11, .x12, .x27, .x28]

structure Inv (b : Word) (r : MachineState) (M : Nat → Nat) (p : Point) (s : MachineState)
    (c st : Nat → Nat) (cur : Nat → Word) : Prop where
  shape : Shape r M
  heap : Heap r s c st cur
  regs : ∀ i ∈ kept, s.getReg i = r.getReg i
  rootReg : r.getReg .x6 = frame 1
  ports : TopHash.Ports r
  mode : s.getReg .x7 = 0
  pc : s.pc = (match p with | .seek _ => b | .resume _ => TopSeek.loc b 18)
  ptr : s.getReg .x4 = frame p.frame
  range : 1 ≤ p.frame ∧ p.frame < 824 ∧ (∀ k, p = .resume k → 2 ≤ k)
  path : OnPath st p.frame
  above : ∀ a, Anc a p.frame → cur a = 0 ∧ (2 ≤ a → c a < cap a)
  fresh : cur 1 = 0
  joinOk : ∀ j, 1 ≤ j → j < 412 → (∀ k, p = .resume k → j ≠ k/2) → JoinOk r c st cur j
  received : ∀ k, p = .resume k → Received c st cur k
  records : Records s

def seekCredit (k : Nat) : Nat := 18 * (9 - Nat.log2 k) + 50

def credit : Point → Nat
  | .seek k => seekCredit k
  | .resume _ => 0

def done (st : Nat → Nat) (cur : Nat → Word) (j : Nat) : Nat := st j + if cur j = 0 then 0 else 1

def joinCost (r : MachineState) (j x : Nat) (y : Word) : Nat :=
  stepLeft (stepCap j) (x + if y = 0 then 0 else 1) + 220 * (stepCap j - x) +
    if y = 0 then 0 else 4 * (owed x - pos r j x y)

def mu (r : MachineState) (p : Point) (c st : Nat → Nat) (cur : Nat → Word) : Nat :=
  (∑ j ∈ nodes, recLeft (cap j) (c j)) + (∑ j ∈ joins, joinCost r j (st j) (cur j)) + credit p

def beta (c : Nat → Nat) : Nat := ∑ j ∈ nodes, (cap j - c j)

theorem sum_update' {α : Type} (s : Finset Nat) (f : Nat → α → Nat) (c : Nat → α) {j : Nat}
    (hj : j ∈ s) (v : α) :
    (∑ i ∈ s, f i (Function.update c j v i)) + f j (c j) = (∑ i ∈ s, f i (c i)) + f j v := by
  rw [← Finset.add_sum_erase s _ hj, ← Finset.add_sum_erase s (fun i => f i (c i)) hj]
  have rest : ∑ i ∈ s.erase j, f i (Function.update c j v i) = ∑ i ∈ s.erase j, f i (c i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp only [Function.update_self, rest]
  omega

theorem seekCredit_le (k : Nat) : seekCredit k ≤ 212 := by unfold seekCredit; omega

theorem seekCredit_child {k : Nat} (lo : 1 ≤ k) (hk : k < 412) (b : Nat) (hb : b < 2) :
    seekCredit (2*k + b) + 18 = seekCredit k := by
  unfold seekCredit
  have e : Nat.log2 (2*k + b) = Nat.log2 k + 1 := by
    rw [show 2*k + b = (k*2 + b) by ring]
    rw [Nat.log2_def (k*2+b), if_pos (by omega)]
    rw [show (k*2+b)/2 = k by omega]
  have small : Nat.log2 k < 9 := by
    rw [Nat.log2_lt (by omega)]; omega
  rw [e]; omega
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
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
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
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
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open TopSeek (loc label Span Kept)
variable {im : Image} {b : Word} {r s : MachineState} {M : Nat → Nat} {c st : Nat → Nat}
  {cur : Nat → Word} {j x p : Nat}

structure AtRange (r s : MachineState) (j x p : Nat) : Prop where
  ptr : s.getReg .x4 = frame j
  drawn : s.getReg .x9 = frame (drawChild j x)
  partner : s.getReg .x8 = frame (otherChild j x)
  step : s.getReg .x13 = BitVec.ofNat 64 x
  side : (s.getReg .x14).toNat = x % 2
  cursor : (s.getReg .x16).toNat = listStart r (otherChild j x) + 32 * p

theorem disp_nat (y : Word) (hx : y.toNat < 2^32) :
    ((y >>> (1 : Nat)) <<< (5 : Nat)).toNat = 32 * (y.toNat / 2) := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem side_nat (y : Word) (hy : y.toNat < 2) : (y <<< (5 : Nat)).toNat = 32 * y.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  omega

theorem startAt_nat (heap : Heap r s c st cur) {reg : Reg} {k : Nat} (h : s.getReg reg = frame k)
    (lo : 1 ≤ k) (hk : k < 824) : (TopSeek.startAt s reg).toNat = listStart r k := by
  rw [TopSeek.startAt, TopSeek.first, h, toNat_zext32, ← heap.start k lo hk]; rfl

theorem frame_span {k : Nat} (hk : k < 824) : Span (frame k) 64 := by
  unfold Span; rw [frame_nat (by omega)]; unfold MEMORY_BYTES; omega

def AgreeAt (u : MachineState) : Prop :=
  label u (u.getReg .x16 - 32) = label u (u.getReg .x20)

theorem agreeAt_of_scan {u : MachineState} {i : Nat} (keep : Kept s u)
    (x20 : u.getReg .x20 = TopSeek.current s)
    (x16 : u.getReg .x16 = s.getReg .x16 + BitVec.ofNat 64 (32*(i+1)))
    (same : label s (s.getReg .x16 + BitVec.ofNat 64 (32*i)) = label s (TopSeek.current s)) :
    AgreeAt u := by
  have prev : u.getReg .x16 - 32 = s.getReg .x16 + BitVec.ofNat 64 (32*i) := by
    rw [x16,Nat.mul_succ,BitVec.ofNat_add,← BitVec.add_assoc]
    exact BitVec.add_sub_cancel _ _
  rw [AgreeAt,prev,x20]
  simpa only [label,TopSeek.word,MachineState.getMem,keep.mem] using same

theorem draw_at (code : CodeAt im b TopSeek.code) (heap : Heap r s c st cur) (shape : Shape r M)
    (pc : s.pc = loc b 24) (mode : s.getReg .x7 = 0) (at24 : AtRange r s j x p)
    (lo : 1 ≤ j) (hj : j < 412) (hd : x / 2 < c (drawChild j x))
    (ho : owed x ≤ c (otherChild j x)) (hp : p ≤ owed x) (small : x < 2^32) :
    ∃ t n, Steps im s n n t ∧ Kept s t ∧ t.getReg .x4 = s.getReg .x4 ∧
      t.getReg .x13 = s.getReg .x13 ∧ t.getReg .x14 = s.getReg .x14 ∧
      t.getReg .x20 = TopSeek.current s ∧
      (TopSeek.current s).toNat = listStart r (drawChild j x) + 32 * (x / 2) ∧
      ((t.pc = loc b 51 ∧ n = 11 + 4 * (owed x - p)) ∨
        (t.pc = loc b 43 ∧ ∃ i, p + i < owed x ∧ n = 10 + 4 * (i + 1) ∧
          (t.getReg .x16).toNat = listStart r (otherChild j x) + 32 * (p + i + 1) ∧
          AgreeAt t ∧ label s (s.getReg .x16 + BitVec.ofNat 64 (32*i)) = label s (TopSeek.current s) ∧
          ∀ i', i' < i →
            label s (s.getReg .x16 + BitVec.ofNat 64 (32*i')) ≠ label s (TopSeek.current s))) := by
  have d2 : 2 ≤ drawChild j x := by unfold drawChild; omega
  have d3 : drawChild j x < 824 := by unfold drawChild; omega
  have o2 : 2 ≤ otherChild j x := by unfold otherChild; omega
  have o3 : otherChild j x < 824 := by unfold otherChild; omega
  have dlo := shape.listLo _ d2 d3
  have dal := shape.listAlign _ d2 d3
  have dtop := shape.listTop _ d2 d3
  have dcap := heap.bound _ d2 d3
  have olo := shape.listLo _ o2 o3
  have oal := shape.listAlign _ o2 o3
  have otop := shape.listTop _ o2 o3
  have ocap := heap.bound _ o2 o3
  have mb : (0xff6000 : Nat) ≤ MEMORY_BYTES := by unfold MEMORY_BYTES; omega
  have mb2 : MEMORY_BYTES < 2^64 := by unfold MEMORY_BYTES; omega
  have sd := startAt_nat heap at24.drawn (by omega) d3
  have so := startAt_nat heap at24.partner (by omega) o3
  have xn : (s.getReg .x13).toNat = x := by
    rw [at24.step, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have disp : (TopSeek.displacement s).toNat = 32 * (x / 2) := by
    rw [TopSeek.displacement, disp_nat _ (by rw [xn]; exact small), xn]
  have curN : (TopSeek.current s).toNat = listStart r (drawChild j x) + 32 * (x / 2) := by
    rw [TopSeek.current, BitVec.toNat_add, sd, disp, Nat.mod_eq_of_lt (by omega)]
  have sideN : (s.getReg .x14 <<< (5 : Nat)).toNat = 32 * (x % 2) := by
    rw [side_nat _ (by rw [at24.side]; omega), at24.side]
  have limN : (TopSeek.limit s).toNat = listStart r (otherChild j x) + 32 * owed x := by
    rw [TopSeek.limit, BitVec.toNat_add, BitVec.toNat_add, so, disp, sideN,
      Nat.mod_eq_of_lt (by unfold owed at ho; omega), Nat.mod_eq_of_lt (by unfold owed at ho; omega)]
    unfold owed; omega
  have slotN (i : Nat) (hi : p + i ≤ owed x) :
      (s.getReg .x16 + BitVec.ofNat 64 (32*i)).toNat = listStart r (otherChild j x) + 32 * (p + i) := by
    rw [BitVec.toNat_add, at24.cursor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 32*i) (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨t, k, run, keep, x4, x13, x14, x20, out⟩ :=
    draw_scan code pc mode (by rw [at24.partner]; exact frame_span o3)
      (by rw [at24.drawn]; exact frame_span d3)
      (by unfold Span; rw [curN]; omega) (owed x - p)
      (by rw [limN, at24.cursor]; omega)
      (fun i hi => by unfold Span; rw [slotN i (by omega)]; omega)
  refine ⟨t, 10 + k, run, keep, x4, x13, x14, x20, curN, ?_⟩
  rcases out with ⟨tpc, hk⟩ | ⟨tpc, i, hi, hk, x16, same, before⟩
  · exact .inl ⟨tpc, by omega⟩
  · refine .inr ⟨tpc, i, by omega, by omega, ?_, agreeAt_of_scan keep x20 x16 same, same, before⟩
    rw [x16, slotN (i+1) (by omega)]; ring
end
#print axioms agreeAt_of_scan
#print axioms draw_at
end Alias29.U2752.SignerLog.HT3Walk
