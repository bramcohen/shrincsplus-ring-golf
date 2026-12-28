import Top2752ScanUseLay
import Top2752ScanPairIdx

/-!
# The combine of a join in recovery mode: the state between turns

Status: proves that the combine state of join `P` gives the loop's `Ready` and `Cursor`, and that it
survives the three kinds of turn: no write, an output append, and a new record; not shown: the
turns themselves.

Definitions.
* `CombAt T P F le re lx ly cx cy Lu Ru m es out`: at `m`, x4 = frame `P`, x7 = 2, x28 = frame
  `2P`, x30 = the end of the left child's output; `Env m T (P - 1)` and `Static m P`; frame `P`
  holds
  `es` (`Node`, two capacities), of which `F`, at most one capacity, is the complete prefix
  (`Head m P |F|`); the children are `Kid`s with outputs `Lu`, `Ru`; frame `P`'s output lists the
  records `out`, all below `|es|`, at most one capacity, and USED follows them; the entries of `es`
  have `SmallLR`.

Statements, for `2 ≤ P < 412`.
* `CombAt.ready`, `CombAt.cursor`: the loop invariants of `TopBatch.Next` for
  `gP P |F| |Lu| |Ru|` and `itemsOf m P out`.
* `CombAt.keep`: kept when memory is equal and the registers outside `clob` are kept.
* `CombAt.put2`: after the two stores of an output append of record `l < |es|`, the state holds
  `out ++ [l]`.
* `CombAt.ins`: after an insertion of `e` with small indices, the state holds `es ++ [e]`.
-/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists)
set_option autoImplicit false

structure CombAt (T : Leaves) (P : Nat) (F le re : List Ent) (lx ly : Nat → Ent → Nat × Nat)
    (cx cy : Nat) (Lu Ru : List Nat) (m : MachineState) (es : List Ent) (out : List Nat) :
    Prop where
  frame : m.getReg .x4 = addr P
  mode : m.getReg .x7 = 2
  kids : m.getReg .x28 = TopBatch.w (0x92000 + 128 * P)
  limit : m.getReg .x30 = TopBatch.w (outAt (2 * P) + 4 * Lu.length)
  env : Env m T (P - 1)
  st : Static m P
  node : Node m P es (joinLR P) (2 * HT3.Frames.capacity P)
  pre : F <+: es
  fcap : F.length ≤ HT3.Frames.capacity P
  head : Head m P F.length
  kl : Kid m (2 * P) le lx cx Lu
  kr : Kid m (2 * P + 1) re ly cy Ru
  list : TopBatch.Output m (outAt P) (out.map (ptrP P))
  used : TopBatch.read m (0x92000 + 64 * P + 52) = outAt P + 4 * out.length
  idx : ∀ k ∈ out, k < es.length
  size : out.length ≤ HT3.Frames.capacity P
  small : SmallLR es

variable {T : Leaves} {P : Nat} {F le re : List Ent} {lx ly : Nat → Ent → Nat × Nat} {cx cy : Nat}
  {Lu Ru : List Nat} {m t : MachineState} {es : List Ent} {out : List Nat}

/-! ### Words and reads -/

theorem addr_w {j : Nat} (hj : j < 824) : addr j = TopBatch.w (0x92000 + 64 * j) :=
  BitVec.eq_of_toNat_eq (by rw [addr_nat' hj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])

theorem read_keep {q : Nat} (hq : q % 4 = 0) (hq2 : q + 4 ≤ 2^24)
    (h : t.getMem (TopBatch.w (q - q % 8)) = m.getMem (TopBatch.w (q - q % 8))) :
    TopBatch.read t q = TopBatch.read m q := by
  have e : q = (q - q % 8) + 4 * ((q % 8) / 4) := by omega
  rw [e, read_word t (by omega) (by omega) _ (by omega), read_word m (by omega) (by omega) _
    (by omega), half, half, h]

theorem output_keep {m' : MachineState} :
    ∀ (xs : List Nat) (p : Nat), (∀ i < xs.length, TopBatch.read m' (p + 4 * i) =
      TopBatch.read m (p + 4 * i)) → TopBatch.Output m p xs → TopBatch.Output m' p xs
  | [], _, _, _ => trivial
  | x :: xs, p, h, o => by
    refine ⟨by have := h 0 (by simp); rw [Nat.mul_zero, Nat.add_zero] at this; rw [this]; exact o.1,
      output_keep xs (p + 4) (fun i hi => ?_) o.2⟩
    have := h (i + 1) (by simp; omega)
    rwa [show p + 4 * (i + 1) = p + 4 + 4 * i by omega] at this

theorem output_snoc {m' : MachineState} {x : Nat} :
    ∀ (xs : List Nat) (p : Nat), (∀ i < xs.length, TopBatch.read m' (p + 4 * i) =
      TopBatch.read m (p + 4 * i)) → TopBatch.read m' (p + 4 * xs.length) = x →
      TopBatch.Output m p xs → TopBatch.Output m' p (xs ++ [x])
  | [], p, _, hx, _ => ⟨by simpa using hx, trivial⟩
  | y :: xs, p, h, hx, o => by
    refine ⟨by have := h 0 (by simp); rw [Nat.mul_zero, Nat.add_zero] at this; rw [this]; exact o.1,
      output_snoc xs (p + 4) (fun i hi => ?_) ?_ o.2⟩
    · have := h (i + 1) (by simp; omega)
      rwa [show p + 4 * (i + 1) = p + 4 + 4 * i by omega] at this
    · simp only [List.length_cons] at hx
      rwa [show p + 4 * (xs.length + 1) = p + 4 + 4 * xs.length by omega] at hx

theorem frame_not_writes {i j c off : Nat} (hi : i < 824) (hj : j < 824) (ho : off < 64)
    (ne : i ≠ j ∨ off ≠ 0) : ¬ Writes j c (frameAt i off) := by
  have f := frame_nat hi ho
  have L := (out_facts j hj).2.2.2.2
  rintro (⟨-, h⟩ | e | ⟨h, -⟩)
  · omega
  · have := congrArg BitVec.toNat e
    rw [f, addr_nat' hj] at this
    omega
  · omega

theorem far_not_writes {j c : Nat} (hj : j < 824) {p : Word}
    (h : (lists j).toNat + 32 * c ≤ p.toNat) : ¬ Writes j c p := by
  have L := (out_facts j hj).2.2.2.2
  rintro (⟨-, h1⟩ | e | ⟨-, h2⟩)
  · omega
  · rw [e, addr_nat' hj] at h; omega
  · omega

theorem not_writes_nat {j c : Nat} (hj : j < 824) {p : Word}
    (lo : 0x2060 ≤ p.toNat) (fr : p.toNat ≠ 0x92000 + 64 * j)
    (ls : p.toNat < (lists j).toNat ∨ (lists j).toNat + 32 * c ≤ p.toNat) : ¬ Writes j c p := by
  rintro (⟨-, h⟩ | e | ⟨h1, h2⟩)
  · omega
  · rw [e, addr_nat' hj] at fr; exact fr rfl
  · omega

/-! ### The loop invariants -/

theorem CombAt.ready (hP : 2 ≤ P) (hP2 : P < 412)
    (h : CombAt T P F le re lx ly cx cy Lu Ru m es out) :
    TopBatch.Next.Ready (gP P F.length Lu.length Ru.length hP hP2 (by have := h.fcap; omega)
      h.kl.size h.kr.size) m (itemsOf m P out) := by
  have P8 : P < 824 := by omega
  refine ⟨⟨by rw [h.frame]; exact addr_w P8, ?_, h.mode, h.kids, h.limit⟩,
    data_of hP hP2 _ h.node h.head h.kl h.kr, ?_,
    entries_of hP2 rfl rfl h.node le_rfl out (outAt P) h.list h.idx,
    by show (itemsOf m P out).length ≤ HT3.Frames.capacity P; simpa [itemsOf] using h.size⟩
  · rw [h.frame, h.env.root]
    intro e
    have := congrArg BitVec.toNat e
    rw [addr_nat' P8, addr_nat' (by omega)] at this
    omega
  · show TopBatch.read m (0x92000 + 64 * P + 52) = outAt P + 4 * (itemsOf m P out).length
    rw [h.used]; simp [itemsOf]

theorem CombAt.cursor (hP : 2 ≤ P) (hP2 : P < 412)
    (h : CombAt T P F le re lx ly cx cy Lu Ru m es out) (room : out.length < HT3.Frames.capacity P)
    {i j : Nat} (hi : i < Lu.length) (hj : j ≤ Ru.length)
    (x29 : m.getReg .x29 = TopBatch.w (outAt (2 * P) + 4 * i))
    (x31 : m.getReg .x31 = TopBatch.w (outAt (2 * P + 1) + 4 * j)) :
    TopBatch.Next.Cursor (gP P F.length Lu.length Ru.length hP hP2 (by have := h.fcap; omega)
      h.kl.size h.kr.size) m (itemsOf m P out) i j :=
  ⟨h.ready hP hP2,
    by show (itemsOf m P out).length < HT3.Frames.capacity P; simpa [itemsOf] using room,
    hi, hj, x29, x31⟩

/-! ### Three kinds of turn -/

theorem Kid.keep {j : Nat} {es' : List Ent} {lr : Nat → Ent → Nat × Nat} {c : Nat} {U : List Nat}
    (k : Kid m j es' lr c U) (own : ∀ p, Own j c p → t.getMem p = m.getMem p)
    (w48 : t.getMem (frameAt j 48) = m.getMem (frameAt j 48))
    (rd : ∀ i < U.length, TopBatch.read t (outAt j + 4 * i) = TopBatch.read m (outAt j + 4 * i)) :
    Kid t j es' lr c U :=
  ⟨node_congr own k.node, k.cap, by rw [half, w48]; exact k.out, by rw [half, w48]; exact k.used,
    output_keep _ _ (by simpa using rd) k.list, k.idx, k.size⟩

theorem CombAt.keep (h : CombAt T P F le re lx ly cx cy Lu Ru m es out) (mem : t.mem = m.mem)
    (regs : RegsPreserved TopBatch.Next.clob m t) :
    CombAt T P F le re lx ly cx cy Lu Ru t es out := by
  have g := getMem_of_mem mem
  have r := TopBatch.read_congr mem
  exact ⟨(regs .x4 (by decide)).trans h.frame, (regs .x7 (by decide)).trans h.mode,
    (regs .x28 (by decide)).trans h.kids, (regs .x30 (by decide)).trans h.limit,
    h.env.keep le_rfl (RegsPreserved.ports regs (by decide)) (fun p _ _ => g p)
      (fun _ _ _ _ _ _ => g _) ((g _).trans h.env.tree),
    static_congr (fun _ _ => g _) h.st, node_congr (fun p _ => g p) h.node, h.pre, h.fcap,
    ⟨(r _).trans h.head.comp, (r _).trans h.head.out, (r _).trans h.head.stop,
      (r _).trans h.head.left⟩,
    h.kl.keep (fun p _ => g p) (g _) (fun _ _ => r _), h.kr.keep (fun p _ => g p) (g _)
      (fun _ _ => r _),
    output_keep _ _ (fun _ _ => r _) h.list, (r _).trans h.used, h.idx, h.size, h.small⟩

/-- The words a node of frame `j` reads, two capacities at most. -/
theorem own_far {j c : Nat} (hj : j < 824) (hc : c ≤ 2 * HT3.Frames.capacity j) {p : Word}
    (hp : Own j c p) :
    (p.toNat = 0x92000 + 64 * j ∨ p.toNat = 0x92000 + 64 * j + 24) ∨
      ((lists j).toNat ≤ p.toNat ∧ p.toNat + 8 ≤ (lists j).toNat + 64 * HT3.Frames.capacity j) := by
  have W := wideL j hj
  rcases hp with rfl | rfl | ⟨n, hn, k, hk, rfl⟩
  · exact .inl (.inl (by simpa using frame_nat hj (show 0 < 64 by decide)))
  · exact .inl (.inr (frame_nat hj (show 24 < 64 by decide)))
  · rw [slot_nat (by omega) (by omega)]
    exact .inr ⟨by omega, by omega⟩

theorem CombAt.put2 (hP : 2 ≤ P) (hP2 : P < 412)
    (h : CombAt T P F le re lx ly cx cy Lu Ru m es out) (room : out.length < HT3.Frames.capacity P)
    {l : Nat} (hl : l < es.length)
    (mem : t.mem = (TopBatch.put (TopBatch.put m (outAt P + 4 * out.length) (ptrP P l))
      (0x92000 + 64 * P + 52) (outAt P + 4 * out.length + 4)).mem)
    (regs : RegsPreserved TopBatch.Next.clob m t) :
    CombAt T P F le re lx ly cx cy Lu Ru t es (out ++ [l]) := by
  have P8 : P < 824 := by omega
  obtain ⟨L1, L2, L3, L4, L5, L6, L7, L8, L9, L10⟩ := lay_facts hP2
  have OK := out_kids P hP2
  have OE := out_eq P P8
  have M := lists_mono (show 2 * P < 2 * P + 1 by omega) (by omega)
  have bd := h.node.bound
  have vpos : TopBatch.Valid (outAt P + 4 * out.length) := ⟨by omega, by omega⟩
  have vu : TopBatch.Valid (0x92000 + 64 * P + 52) := ⟨by omega, by omega⟩
  have g (z : Word) (h1 : z.toNat + 8 ≤ outAt P + 4 * out.length ∨
      outAt P + 4 * out.length + 4 ≤ z.toNat)
      (h2 : z.toNat + 8 ≤ 0x92000 + 64 * P + 52 ∨ 0x92000 + 64 * P + 52 + 4 ≤ z.toNat) :
      t.getMem z = m.getMem z := by
    rw [getMem_of_mem mem, TopBatch.mem_other _ _ vu z h2, TopBatch.mem_other _ _ vpos z h1]
  have r (q : Nat) (vq : TopBatch.Valid q) (n1 : q ≠ outAt P + 4 * out.length)
      (n2 : q ≠ 0x92000 + 64 * P + 52) : TopBatch.read t q = TopBatch.read m q := by
    rw [TopBatch.read_congr mem, TopBatch.read_other _ _ vu vq (Ne.symm n2),
      TopBatch.read_other _ _ vpos vq (Ne.symm n1)]
  have kid (j : Nat) (hj : j = 2 * P ∨ j = 2 * P + 1) (c : Nat)
      (hc : c ≤ 2 * HT3.Frames.capacity j) (p : Word) (hp : Own j c p) :
      t.getMem p = m.getMem p := by
    have := own_far (by omega) hc hp
    apply g <;> rcases hj with rfl | rfl <;> omega
  have kidr (j : Nat) (hj : j = 2 * P ∨ j = 2 * P + 1) (U : List Nat)
      (hU : U.length ≤ HT3.Frames.capacity j) (i : Nat) (hi : i < U.length) :
      TopBatch.read t (outAt j + 4 * i) = TopBatch.read m (outAt j + 4 * i) := by
    rcases hj with rfl | rfl
    · exact r _ ⟨by omega, by omega⟩ (by omega) (by omega)
    · exact r _ ⟨by omega, by omega⟩ (by omega) (by omega)
  have k48 (j : Nat) (hj : j = 2 * P ∨ j = 2 * P + 1) :
      t.getMem (frameAt j 48) = m.getMem (frameAt j 48) := by
    have := frame_nat (i := j) (by omega) (show 48 < 64 by decide)
    apply g <;> rcases hj with rfl | rfl <;> omega
  refine ⟨(regs .x4 (by decide)).trans h.frame, (regs .x7 (by decide)).trans h.mode,
    (regs .x28 (by decide)).trans h.kids, (regs .x30 (by decide)).trans h.limit,
    h.env.keep le_rfl (RegsPreserved.ports regs (by decide)) (fun p lo hi => g p (by omega)
      (by omega)) (fun i _ hi h3 off ho => ?_)
      ((g _ (by simp; omega) (by simp; omega)).trans h.env.tree),
    static_congr (fun off ho => ?_) h.st, node_congr (fun p hp => ?_) h.node, h.pre, h.fcap,
    ⟨(r _ ⟨by omega, by omega⟩ (by omega) (by omega)).trans h.head.comp,
      (r _ ⟨by omega, by omega⟩ (by omega) (by omega)).trans h.head.out,
      (r _ ⟨by omega, by omega⟩ (by omega) (by omega)).trans h.head.stop,
      (r _ ⟨by omega, by omega⟩ (by omega) (by omega)).trans h.head.left⟩,
    h.kl.keep (kid _ (.inl rfl) _ h.kl.cap) (k48 _ (.inl rfl)) (kidr _ (.inl rfl) _ h.kl.size),
    h.kr.keep (kid _ (.inr rfl) _ h.kr.cap) (k48 _ (.inr rfl)) (kidr _ (.inr rfl) _ h.kr.size),
    ?_, ?_, ?_, by simp; omega, h.small⟩
  · have o : off ≤ 48 := by simp at ho; omega
    have := frame_nat h3 (show off < 64 by omega)
    exact g _ (by omega) (by omega)
  · have o : off ≤ 40 := by simp at ho; omega
    have := frame_nat P8 (show off < 64 by omega)
    exact g _ (by omega) (by omega)
  · have := own_far P8 le_rfl hp
    exact g _ (by omega) (by omega)
  · rw [List.map_append, List.map_singleton]
    refine output_snoc _ _ (fun i hi => ?_) ?_ h.list
    · simp only [List.length_map] at hi
      exact r _ ⟨by omega, by omega⟩ (by omega) (by omega)
    · rw [List.length_map, TopBatch.read_congr mem, TopBatch.read_other _ _ vu vpos (by omega),
        TopBatch.read_same _ _ (by unfold ptrP; omega)]
  · rw [TopBatch.read_congr mem, TopBatch.read_same _ _ (by omega), List.length_append,
      List.length_singleton]
    omega
  · intro k hk
    rcases List.mem_append.1 hk with hk | hk
    · exact h.idx k hk
    · simp at hk; omega

theorem CombAt.ins (hP : 2 ≤ P) (hP2 : P < 412)
    (h : CombAt T P F le re lx ly cx cy Lu Ru m es out) {e : Ent}
    (ins : Inserted m t P (2 * HT3.Frames.capacity P) (joinLR P) es e) (sl : e.li < 2^32)
    (sr : e.ri < 2^32) :
    CombAt T P F le re lx ly cx cy Lu Ru t (es ++ [e]) out := by
  have P8 : P < 824 := by omega
  obtain ⟨L1, L2, L3, L4, L5, L6, L7, L8, L9, L10⟩ := lay_facts hP2
  have OK := out_kids P hP2
  have OE := out_eq P P8
  have M := lists_mono (show 2 * P < 2 * P + 1 by omega) (by omega)
  have regsV : RegsPreserved visitRegs m t :=
    fun r hr => ins.regs r (fun h => hr (List.mem_append_left _ h))
  have hd (x off k : Nat) (hx : x = 0x92000 + 64 * P + off + 4 * k) (ho : off < 64)
      (al : off % 8 = 0) (o0 : off ≠ 0) (hk : k < 2) : TopBatch.read t x = TopBatch.read m x := by
    rw [frame_read t P8 ho al k hk hx, frame_read m P8 ho al k hk hx, half, half,
      ins.mem _ (frame_not_writes P8 P8 ho (Or.inr o0))]
  have far (q : Nat) (hq : q % 4 = 0) (hq2 : q + 4 ≤ 2^24)
      (lo : outAt P ≤ q - q % 8) : TopBatch.read t q = TopBatch.read m q :=
    read_keep hq hq2 (ins.mem _ (far_not_writes P8 (by rw [TopBatch.small (by omega)]; omega)))
  have kid (j : Nat) (hj : j = 2 * P ∨ j = 2 * P + 1) (c : Nat)
      (hc : c ≤ 2 * HT3.Frames.capacity j) (p : Word) (hp : Own j c p) :
      t.getMem p = m.getMem p := by
    have A := own_far (j := j) (by omega) hc hp
    have L0 := (out_facts P P8).2.2.2.2
    refine ins.mem _ (not_writes_nat P8 ?_ ?_ ?_) <;> rcases hj with rfl | rfl <;> omega
  have kidr (j : Nat) (hj : j = 2 * P ∨ j = 2 * P + 1) (U : List Nat)
      (hU : U.length ≤ HT3.Frames.capacity j) (i : Nat) (hi : i < U.length) :
      TopBatch.read t (outAt j + 4 * i) = TopBatch.read m (outAt j + 4 * i) := by
    have E := out_eq j (by omega)
    have A := (out_facts j (by omega)).1
    rcases hj with rfl | rfl
    · exact far _ (by omega) (by omega) (by omega)
    · exact far _ (by omega) (by omega) (by omega)
  have k48 (j : Nat) (hj : j = 2 * P ∨ j = 2 * P + 1) :
      t.getMem (frameAt j 48) = m.getMem (frameAt j 48) :=
    ins.mem _ (frame_not_writes (by omega) P8 (by decide) (Or.inl (by omega)))
  refine ⟨ins.frame, (ins.regs .x7 (by decide)).trans h.mode,
    (ins.regs .x28 (by decide)).trans h.kids, (ins.regs .x30 (by decide)).trans h.limit,
    h.env.keep le_rfl (RegsPreserved.ports regsV ports_visit)
      (fun p lo hi => ins.mem p (writes_low P8 lo hi))
      (fun i _ _ hi off ho => ins.mem _ (writes_static P8 hi ho)) (ins.tree.trans h.env.tree),
    static_congr (fun off ho => ins.mem _ (writes_static P8 P8 (by simp at ho ⊢; omega))) h.st,
    ins.node, h.pre.trans (List.prefix_append es [e]), h.fcap,
    ⟨(hd _ 40 1 (by omega) (by decide) rfl (by decide) (by decide)).trans h.head.comp,
      (hd _ 48 0 (by omega) (by decide) rfl (by decide) (by decide)).trans h.head.out,
      (hd _ 56 0 (by omega) (by decide) rfl (by decide) (by decide)).trans h.head.stop,
      (hd _ 16 0 (by omega) (by decide) rfl (by decide) (by decide)).trans h.head.left⟩,
    h.kl.keep (kid _ (.inl rfl) _ h.kl.cap) (k48 _ (.inl rfl)) (kidr _ (.inl rfl) _ h.kl.size),
    h.kr.keep (kid _ (.inr rfl) _ h.kr.cap) (k48 _ (.inr rfl)) (kidr _ (.inr rfl) _ h.kr.size),
    output_keep _ _ (fun i hi => ?_) h.list,
    (hd _ 48 1 (by omega) (by decide) rfl (by decide) (by decide)).trans h.used,
    fun k hk => by have := h.idx k hk; simp; omega, h.size, ?_⟩
  · simp only [List.length_map] at hi
    have := h.size
    exact far _ (by omega) (by omega) (by omega)
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h.small x hx
    · simp at hx; subst hx; exact ⟨sl, sr⟩

#print axioms CombAt.ready
#print axioms CombAt.cursor
#print axioms CombAt.keep
#print axioms CombAt.put2
#print axioms CombAt.ins

end Alias29.U2752.Top.Mem
