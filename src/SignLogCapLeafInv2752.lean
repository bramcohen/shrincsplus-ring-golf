import SignLogCapView2752
import SignLogCapGeom2752
import SignLogCapBlocks2752

/-! See docs/reduction/SignLogCapSearch2752.md, "Induction" and "Cut
costs". The state half of the record cut of the capped search: a frame
q that appends one record, writing only the hash buffer, its own frame
word END and its own record list, returns to its parent with the frame
invariant, and both potentials fall by exactly one record's share.
Generic in the layer. -/
namespace Alias29.U2752.LogCap.View
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Attached (Layer)
open LowerFrames (addr count w base addr_nat aligned count_le)
open LogHeap (lists capacity)
open TopSeek (word)
open Tree (used demand cursor slot free partners twinsLeft appends ordinary blocks frames slots done twins)
open Geom (listNat)
set_option autoImplicit false

variable {l : Layer} {s t : MachineState} {q j : Nat}

/-- What a record of frame q may write: the hash buffer, the dword of
its frame holding END, and its own record list. -/
def Touched (l : Layer) (q : Nat) (a : Word) : Prop :=
  a = addr q ∨ ¬ CapEngine.Outside a ∨
    (listNat l q ≤ a.toNat ∧ a.toNat < listNat l q + 72 * capacity l q)

theorem frame_off_nat (hj : j < 1984) {o : Nat} (ho : o < 64) :
    (addr j + BitVec.ofNat 64 o).toNat = base j + o := by
  rw [BitVec.toNat_add, addr_nat (Nat.le_of_lt hj), BitVec.toNat_ofNat]
  unfold base
  omega

/-- A frame dword other than q's END dword is not touched. -/
theorem frame_untouched (hj : j < 1984) (hq : q < 1984) {o : Nat} (ho : o < 64)
    (ne : j ≠ q ∨ 8 ≤ o) : ¬ Touched l q (addr j + BitVec.ofNat 64 o) := by
  have n := frame_off_nat hj ho
  have low := Geom.listNat_low l q
  rintro (e|e|⟨a, _⟩)
  · have := congrArg BitVec.toNat e
    rw [n, addr_nat (Nat.le_of_lt hq)] at this
    unfold base at this
    omega
  · apply e
    unfold CapEngine.Outside
    rw [n]; unfold base; omega
  · rw [n] at a; unfold base at a; omega

/-- A list word of another frame is not touched. -/
theorem list_untouched (hj : j < 1984) (hq : q < 1984) (ne : j ≠ q) {a : Word}
    (lo : listNat l j ≤ a.toNat) (hi : a.toNat < listNat l j + 72 * capacity l j) :
    ¬ Touched l q a := by
  have low := Geom.listNat_low l j
  have hl := Geom.listNat_high l hq
  rintro (e|e|⟨b, c⟩)
  · rw [e, addr_nat (Nat.le_of_lt hq)] at lo; unfold base at lo; omega
  · apply e; unfold CapEngine.Outside; omega
  · rcases Nat.lt_or_gt_of_ne ne with h | h
    · have := Geom.listNat_gap l h; omega
    · have := Geom.listNat_gap l h; omega

theorem frame_lt {j : Nat} (h : Frame l j) : j < 1984 :=
  Nat.lt_of_lt_of_le h.2 (count_le l)

theorem rec_mono {j : Nat} {x : Word} (h : used l s j ≤ used l t j) (r : Rec l j s x) :
    Rec l j t x := by
  obtain ⟨i, hi, e⟩ := r
  exact ⟨i, Nat.lt_of_lt_of_le hi h, e⟩

/-- The path to n survives a write that keeps the cursors and demands of
every frame below n. -/
theorem path_keep (hc : ∀ j, j < q → cursor t j = cursor s j)
    (hd : ∀ j, j < q → demand t j = demand s j) :
    ∀ {n}, Path s n → n ≤ q → Path t n
  | _, .root, _ => .root
  | _, .down n h2 c d p, hn => by
    have lt : n / 2 < q := by omega
    exact .down n h2 (by rw [hc _ lt]; exact c) (by rw [hd _ lt]; exact d) (path_keep hc hd p (by omega))

theorem Path.parent {n : Nat} (p : Path s n) (h : 2 ≤ n) :
    Path s (n/2) ∧ cursor s (n/2) = 0 ∧ demand s (n/2) % 2 = n % 2 := by
  cases p with
  | root => omega
  | down _ _ c d p => exact ⟨p, c, d⟩

theorem regs_keep (r : Regs s)
    (k : ∀ x, x ∈ [Reg.x3, .x6, .x7, .x27, .x28, .x10, .x12, .x11, .x5] → t.getReg x = s.getReg x) :
    Regs t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [k _ (by simp)]; exact r.ctrl
  · rw [k _ (by simp)]; exact r.root
  · rw [k _ (by simp)]; exact r.mode
  · rw [k _ (by simp)]; exact r.modulus
  · rw [k _ (by simp)]; exact r.store
  · rw [k _ (by simp)]; exact r.buffer
  · rw [k _ (by simp)]; exact r.input
  · rw [k _ (by simp)]; exact r.length
  · rw [k _ (by simp)]; exact r.hash

section keep
variable (keep : ∀ a, ¬ Touched l q a → t.getMem a = s.getMem a)
include keep

theorem getWord32_keep {p c : Word} (al : p.toNat % 8 = 0)
    (u : ¬ Touched l q (p + alignToDword c)) : t.getWord32 (p + c) = s.getWord32 (p + c) := by
  rw [WordMem.getWord32_eq, WordMem.getWord32_eq, (aligned_add p c al).1, keep _ u]

theorem word_keep {p : Word} {off : Nat} (u : ¬ Touched l q (p + alignToDword (BitVec.ofNat 64 off))) :
    word t p off = word s p off := by
  unfold word
  rw [keep _ u]

theorem frame_get {c : Word} (hj : j < 1984) (hq : q < 1984) (hc : (alignToDword c).toNat < 64)
    (ne : j ≠ q ∨ 8 ≤ (alignToDword c).toNat) :
    t.getWord32 (addr j + c) = s.getWord32 (addr j + c) := by
  apply getWord32_keep keep (aligned hj rfl)
  have := frame_untouched (l := l) hj hq hc ne
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using this

theorem frame_mem {o : Nat} (hj : j < 1984) (hq : q < 1984) (ho : o < 64) (ne : j ≠ q ∨ 8 ≤ o) :
    t.getMem (addr j + BitVec.ofNat 64 o) = s.getMem (addr j + BitVec.ofNat 64 o) :=
  keep _ (frame_untouched hj hq ho ne)

/-- Word 0 of q's own frame sits in the END dword, in the half the END
update keeps. -/
theorem start_q {v : BitVec 32} (hq : q < 1984)
    (hi : t.getMem (addr q) = replaceWord32 (s.getMem (addr q)) 1 v) :
    t.getWord32 (addr q + 0) = s.getWord32 (addr q + 0) := by
  have a := aligned_add (addr q) 0 (aligned hq rfl)
  rw [WordMem.getWord32_eq, WordMem.getWord32_eq, a.1, a.2,
    show alignToDword (0 : Word) = 0 from rfl, show (addr q + 0 : Word) = addr q by simp, hi,
    show byteOffset (0 : Word) / 4 = 0 from rfl, (WordMem.extractWord32_replaceWord32_other _ _).2]

theorem fixed_keep {v : BitVec 32} (hj : j < 1984) (hq : q < 1984)
    (hi : t.getMem (addr q) = replaceWord32 (s.getMem (addr q)) 1 v) (fx : Fixed l j s) :
    Fixed l j t := by
  have g : ∀ {c : Word}, (alignToDword c).toNat < 64 → 8 ≤ (alignToDword c).toNat →
      t.getWord32 (addr j + c) = s.getWord32 (addr j + c) :=
    fun hc h8 => frame_get keep hj hq hc (Or.inr h8)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases e : j = q
    · subst e; rw [start_q keep hq hi]; exact fx.start
    · rw [frame_get keep hj hq (c := 0) (by decide) (Or.inl e)]; exact fx.start
  · rw [g (by decide) (by decide)]; exact fx.limit
  · rw [g (by decide) (by decide)]; exact fx.modulus
  · rw [g (by decide) (by decide)]; exact fx.left
  · rw [g (by decide) (by decide)]; exact fx.parent
  · exact (frame_mem keep hj hq (o := 32) (by decide) (Or.inr (by decide))).trans fx.header
  · intro h; rw [g (by decide) (by decide)]; exact fx.triple h

theorem demand_keep (hj : j < 1984) (hq : q < 1984) : demand t j = demand s j := by
  unfold demand
  rw [word_keep keep (by
    rw [show alignToDword (BitVec.ofNat 64 24) = BitVec.ofNat 64 24 from rfl]
    exact frame_untouched hj hq (by decide) (Or.inr (by decide)))]

theorem cursor_keep (hj : j < 1984) (hq : q < 1984) : cursor t j = cursor s j := by
  unfold cursor
  rw [word_keep keep (by
    rw [show alignToDword (BitVec.ofNat 64 28) = BitVec.ofNat 64 24 from rfl]
    exact frame_untouched hj hq (by decide) (Or.inr (by decide)))]

theorem used_keep (hj : j < 1984) (hq : q < 1984) (ne : j ≠ q) : used l t j = used l s j := by
  unfold used
  rw [word_keep keep (by
    rw [show alignToDword (BitVec.ofNat 64 4) = BitVec.ofNat 64 0 from rfl]
    exact frame_untouched hj hq (by decide) (Or.inl ne))]

end keep

/-- After the END update, frame q holds one more record. -/
theorem used_q {k : Nat} (hq : q < 1984) (room : k + 1 ≤ capacity l q)
    (hi : t.getMem (addr q) =
      replaceWord32 (s.getMem (addr q)) 1 ((lists l q + w (32*(k+1))).truncate 32)) :
    used l t q = k + 1 := by
  have n := Geom.slot_nat l hq room
  have hl := Geom.listNat_high l hq
  have e := (CapEngine.word_hi hi).1
  rw [CapEngine.zext_trunc (by rw [n]; omega)] at e
  unfold used
  rw [e, n, Geom.lists_nat l q (by omega)]
  omega

theorem count_even (l : Layer) : count l % 2 = 0 := by cases l <;> decide

theorem rec_untouched (hj : j < 1984) (hq : q < 1984) (ne : j ≠ q) {i : Nat}
    (hi : i < capacity l j) {o : Nat} (ho : o < 32) :
    ¬ Touched l q (slot l j i + BitVec.ofNat 64 o) := by
  have n := Geom.slot_nat l hj (Nat.le_of_lt hi)
  have h := Geom.listNat_high l hj
  have e : (slot l j i + BitVec.ofNat 64 o).toNat = listNat l j + 32 * i + o := by
    rw [BitVec.toNat_add, show (slot l j i).toNat = _ from n, BitVec.toNat_ofNat]; omega
  exact list_untouched hj hq ne (by omega) (by omega)

/-! ### The root index lies apart from the frames a cut below the root writes -/

theorem area_ne24 (q2 : 2 ≤ q) (hq : q < 1984) {a : Word} (h : Root.Area l a) : a ≠ addr q + 24 := by
  have aq := addr_nat (Nat.le_of_lt hq)
  unfold base at aq
  have l2 := Geom.listNat_low l 2
  have l3 := Geom.listNat_low l 3
  intro e
  have te := congrArg BitVec.toNat e
  rw [BitVec.toNat_add, aq, show (24 : Word).toNat = 24 from rfl] at te
  rcases h with rfl | rfl | rfl | ⟨lo, hi⟩ | ⟨lo, hi⟩
  · rw [BitVec.toNat_add, addr_nat (by decide), show (24 : Word).toNat = 24 from rfl] at te
    unfold base at te; omega
  · rw [addr_nat (by decide)] at te; unfold base at te; omega
  · rw [addr_nat (by decide)] at te; unfold base at te; omega
  · omega
  · omega

theorem area_untouched (q4 : 4 ≤ q) (hq : q < 1984) {a : Word} (h : Root.Area l a) :
    ¬ Touched l q a := by
  have aq := addr_nat (Nat.le_of_lt hq)
  unfold base at aq
  have l2 := Geom.listNat_low l 2
  have m4 := Geom.listNat_mono l (show 4 ≤ q from q4)
  have e4 : Geom.listNat l 4 = Geom.listNat l 3 + 72 * capacity l 3 := rfl
  have e3 : Geom.listNat l 3 = Geom.listNat l 2 + 72 * capacity l 2 := rfl
  have lo1 : ∀ x : Word, x.toNat < 0xc0000 → 0x2060 ≤ x.toNat → x ≠ addr q → ¬ Touched l q x := by
    intro x h1 h2 h3 t
    rcases t with t | t | ⟨t1, _⟩
    · exact h3 t
    · exact t (Or.inr h2)
    · have := Geom.listNat_low l q; omega
  have hi1 : ∀ x : Word, Geom.listNat l 2 ≤ x.toNat → x.toNat < Geom.listNat l 4 → ¬ Touched l q x := by
    intro x h1 h2 t
    rcases t with t | t | ⟨t1, _⟩
    · rw [t, aq] at h1; omega
    · exact t (Or.inr (by omega))
    · omega
  rcases h with rfl | rfl | rfl | ⟨lo, hi⟩ | ⟨lo, hi⟩
  · have a1 := addr_nat (show 1 ≤ 1984 by decide); unfold base at a1
    apply lo1 <;> (try rw [BitVec.toNat_add, a1, show (24 : Word).toNat = 24 from rfl]) <;> try omega
    intro e; have := congrArg BitVec.toNat e
    rw [BitVec.toNat_add, a1, aq, show (24 : Word).toNat = 24 from rfl] at this; omega
  · have a2 := addr_nat (show 2 ≤ 1984 by decide); unfold base at a2
    apply lo1 <;> (try rw [a2]) <;> try omega
    intro e; have := congrArg BitVec.toNat e; rw [a2, aq] at this; omega
  · have a3 := addr_nat (show 3 ≤ 1984 by decide); unfold base at a3
    apply lo1 <;> (try rw [a3]) <;> try omega
    intro e; have := congrArg BitVec.toNat e; rw [a3, aq] at this; omega
  · exact hi1 _ lo (by omega)
  · exact hi1 _ (by omega) (by omega)

/-- The record cut, state half: a leaf frame q at its seek that appends
one record, touching only `Touched l q`, returns into its parent. -/
theorem ret_of_record (keep : ∀ a, ¬ Touched l q a → t.getMem a = s.getMem a)
    (sk : Seek l q s) (q2 : 2 ≤ q) (lf : count l / 2 ≤ q)
    (room : used l s q + 1 ≤ capacity l q)
    (hi : t.getMem (addr q) =
      replaceWord32 (s.getMem (addr q)) 1 ((lists l q + w (32*(used l s q + 1))).truncate 32))
    (pc : t.pc = LowerFrames.seekPC l + 72) (x4 : t.getReg .x4 = addr q) (rg : Regs t) :
    Ret l (q/2) t := by
  have hq := frame_lt sk.inside
  have ev := count_even l
  have cq := sk.inside.2
  have cl := count_le l
  obtain ⟨pp, pc0, pd⟩ := sk.path.parent q2
  have dk : ∀ j, j < 1984 → demand t j = demand s j := fun j hj => demand_keep keep hj hq
  have ck : ∀ j, j < 1984 → cursor t j = cursor s j := fun j hj => cursor_keep keep hj hq
  have uk : ∀ j, j < 1984 → j ≠ q → used l t j = used l s j := fun j hj ne => used_keep keep hj hq ne
  have uq : used l t q = used l s q + 1 := used_q hq room hi
  have umono : ∀ j, j < 1984 → used l s j ≤ used l t j := by
    intro j hj
    by_cases e : j = q
    · subst e; omega
    · rw [uk j hj e]
  have q1984 : q/2 < 1984 := by omega
  have inner : Inner l (q/2) := ⟨by omega, by omega⟩
  have q4 : 4 ≤ q := by
    have : 8 ≤ count l := by cases l <;> decide
    omega
  have rootT : Root.RootIndex l t := sk.inv.root.frame (sk.inv.filled 2 (frame_two l).1).room
    (sk.inv.filled 3 (frame_two l).2).room (fun a h => keep a (area_untouched q4 hq h))
  refine ⟨pc, ?_, ⟨rg, ?_, ?_, ?_, ?_, ?_, rootT⟩, ?_, inner, ?_⟩
  · rw [dk _ q1984, pd, x4]; congr 1; omega
  · intro j fj; exact fixed_keep keep (frame_lt fj) hq hi (sk.inv.fixed j fj)
  · intro j fj
    have hj := frame_lt fj
    have f := sk.inv.filled j fj
    by_cases e : j = q
    · subst e
      refine ⟨?_, by omega⟩
      have a := aligned_add (addr j) 4 (aligned hj rfl)
      rw [uq, WordMem.getWord32_eq, a.1, a.2, show alignToDword (4 : Word) = 0 from rfl,
        show (addr j + 0 : Word) = addr j by simp, hi, show byteOffset (4 : Word) / 4 = 1 from rfl,
        (WordMem.extractWord32_replaceWord32_same _ _).2]
    · refine ⟨?_, by rw [uk j hj e]; exact f.room⟩
      rw [uk j hj e, frame_get keep hj hq (c := 4) (by decide) (Or.inl e)]
      exact f.finish
  · intro j ij
    have hj : j < 1984 := by have := ij.2; omega
    have c := sk.inv.counts j ij
    have h2 : 2*j < 1984 := by have := ij.2; omega
    have h3 : 2*j+1 < 1984 := by have := ij.2; omega
    by_cases e : j = q/2
    · subst e
      have c' : used l s (2*(q/2)) = (demand s (q/2)+1)/2 ∧
          used l s (2*(q/2)+1) = demand s (q/2)/2 := by
        simpa [Counts, pc0] using c
      obtain ⟨c1, c2⟩ := c'
      simp only [Counts]
      rw [dk _ hj, ck _ hj, pc0]
      rcases Nat.mod_two_eq_zero_or_one q with m | m
      · have e2 : 2*(q/2) = q := by omega
        have dm : demand s (q/2) % 2 = 0 := pd.trans m
        rw [uk _ h3 (by omega), c2, e2, uq]
        rw [e2] at c1
        simp [dm]; omega
      · have e2 : 2*(q/2)+1 = q := by omega
        have dm : demand s (q/2) % 2 = 1 := pd.trans m
        rw [uk _ h2 (by omega), c1, e2, uq]
        rw [e2] at c2
        simp [dm]; omega
    · have n2 : 2*j ≠ q := by omega
      have n3 : 2*j+1 ≠ q := by omega
      simp only [Counts] at c ⊢
      rw [uk _ h2 n2, uk _ h3 n3, dk _ hj, ck _ hj]
      simpa [e] using c
  · intro j j2 ij
    have hj : j < 1984 := by have := ij.2; omega
    have sv := sk.inv.saved j j2 ij
    unfold Saved at sv ⊢
    rw [ck _ hj, dk _ hj]
    exact sv
  · intro j j2 ij x r
    have hj : j < 1984 := by have := ij.2; omega
    have ne : j ≠ q := by have := ij.2; omega
    have h2 : 2*j < 1984 := by have := ij.2; omega
    have h3 : 2*j+1 < 1984 := by have := ij.2; omega
    obtain ⟨i, ii, xe⟩ := r
    rw [uk j hj ne] at ii
    have cap := (sk.inv.filled j ⟨ij.1, by have := ij.2; omega⟩).room
    obtain ⟨a, b⟩ := sk.inv.links j j2 ij x ⟨i, ii, xe⟩
    have w16 : word t x 16 = word s x 16 := word_keep keep (by
      rw [show alignToDword (BitVec.ofNat 64 16) = BitVec.ofNat 64 16 from rfl, xe]
      exact rec_untouched hj hq ne (by omega) (by decide))
    have w20 : word t x 20 = word s x 20 := word_keep keep (by
      rw [show alignToDword (BitVec.ofNat 64 20) = BitVec.ofNat 64 16 from rfl, xe]
      exact rec_untouched hj hq ne (by omega) (by decide))
    rw [w16, w20]
    exact ⟨rec_mono (umono _ h2) a, rec_mono (umono _ h3) b⟩
  · exact path_keep (fun j _ => ck j (by omega)) (fun j _ => dk j (by omega)) pp (by omega)
  · rw [ck _ q1984]; exact pc0

/-! ### Potentials -/

theorem range_sum_eq (f g : Nat → Nat) :
    ∀ a n, (∀ j, a ≤ j → j < a + n → f j = g j) →
      ((List.range' a n).map f).sum = ((List.range' a n).map g).sum
  | _, 0, _ => rfl
  | a, n+1, h => by
    simp only [List.range'_succ, List.map_cons, List.sum_cons]
    rw [h a (Nat.le_refl _) (by omega), range_sum_eq f g (a+1) n (fun j h1 h2 => h j (by omega) (by omega))]

theorem range_sum_one (f g : Nat → Nat) (q : Nat) :
    ∀ a n, (∀ j, a ≤ j → j < a + n → j ≠ q → f j = g j) → a ≤ q → q < a + n →
      ((List.range' a n).map f).sum + g q = ((List.range' a n).map g).sum + f q
  | _, 0, _, h1, h2 => by omega
  | a, n+1, h, h1, h2 => by
    simp only [List.range'_succ, List.map_cons, List.sum_cons]
    by_cases e : a = q
    · subst e
      rw [range_sum_eq f g (a+1) n (fun j h1 h2 => h j (by omega) (by omega) (by omega))]
      omega
    · rw [h a (Nat.le_refl _) (by omega) e]
      have := range_sum_one f g q (a+1) n (fun j h1 h2 => h j (by omega) (by omega)) (by omega) (by omega)
      omega

theorem twins_succ (n : Nat) : twins (n+1) = twins n + n := rfl

/-- The ordinary charge of frame j. -/
def term (l : Layer) (s : MachineState) (j : Nat) : Nat :=
  Tree.linear * free l s j + 4 * partners l s j + 7 * twinsLeft l s j + appends l s j

theorem ordinary_eq : ordinary l s = frames l (term l s) + Tree.resume * slots s := rfl
theorem blocks_eq : blocks l s = frames l (fun j => 2 * free l s j) := rfl

theorem four_le (lf : count l / 2 ≤ q) : 4 ≤ q := by
  have : 8 ≤ count l := by cases l <;> decide
  omega

/-- The leaf record's share of the ordinary potential. -/
theorem term_q (hq : Frame l q) (lf : count l / 2 ≤ q) (room : used l s q + 1 ≤ capacity l q)
    (uq : used l t q = used l s q + 1) :
    term l s q = term l t q + Tree.linear + 7 * used l s q := by
  have ev := count_even l
  have f4 := four_le lf
  have tm := twins_succ (used l s q)
  have mo := Tree.twins_mono room
  have np : ¬ (2 ≤ q ∧ 2*q+1 < count l) := by omega
  unfold term partners twinsLeft appends free
  rw [uq, if_neg np, if_neg np, if_pos f4, if_pos f4, if_neg (by omega), if_neg (by omega), tm]
  rw [tm] at mo
  have : Tree.linear * (capacity l q - used l s q) =
      Tree.linear * (capacity l q - (used l s q + 1)) + Tree.linear := by
    rw [show capacity l q - used l s q = (capacity l q - (used l s q + 1)) + 1 by omega,
      Nat.mul_add, Nat.mul_one]
  omega

section pot
variable (keep : ∀ a, ¬ Touched l q a → t.getMem a = s.getMem a)
include keep

theorem slots_keep (hq : q < 1984) : slots t = slots s := by
  unfold slots Signer.Scan.Stores.UpperOffer.count
  rw [WordMem.getWord32_eq, WordMem.getWord32_eq, keep]
  rw [show alignToDword (0xb2010 : Word) = 0xb2010 from rfl]
  have low := Geom.listNat_low l q
  rintro (e|e|⟨a, _⟩)
  · have := congrArg BitVec.toNat e
    rw [show (0xb2010 : Word).toNat = 0xb2010 from rfl, addr_nat (Nat.le_of_lt hq)] at this
    unfold base at this; omega
  · apply e; unfold CapEngine.Outside; decide
  · rw [show (0xb2010 : Word).toNat = 0xb2010 from rfl] at a; omega

theorem term_keep (hj : j < 1984) (hq : q < 1984) (ne : j ≠ q) : term l t j = term l s j := by
  unfold term partners twinsLeft appends done free
  rw [used_keep keep hj hq ne, demand_keep keep hj hq, cursor_keep keep hj hq]

/-- A leaf record lowers the ordinary potential by its linear charge
plus its twin tests, and the block potential by its two hash blocks. -/
theorem ordinary_record (hq : Frame l q) (lf : count l / 2 ≤ q)
    (room : used l s q + 1 ≤ capacity l q) (uq : used l t q = used l s q + 1) :
    ordinary l t + Tree.linear + 7 * used l s q = ordinary l s := by
  have q1984 := frame_lt hq
  rw [ordinary_eq, ordinary_eq, slots_keep keep q1984]
  unfold frames
  have h := range_sum_one (term l t) (term l s) q 2 (count l - 2)
    (fun j _ b ne => term_keep keep (by have := count_le l; omega) q1984 ne)
    (by have := four_le lf; omega) (by have := hq.2; omega)
  have e := term_q hq lf room uq
  omega

theorem blocks_record (hq : Frame l q) (lf : count l / 2 ≤ q)
    (room : used l s q + 1 ≤ capacity l q) (uq : used l t q = used l s q + 1) :
    blocks l t + 2 = blocks l s := by
  have q1984 := frame_lt hq
  rw [blocks_eq, blocks_eq]
  unfold frames
  have h := range_sum_one (fun j => 2 * free l t j) (fun j => 2 * free l s j) q 2 (count l - 2)
    (fun j _ b ne => by
      show 2 * free l t j = 2 * free l s j
      unfold free; rw [used_keep keep (by have := count_le l; omega) q1984 ne])
    (by have := four_le lf; omega) (by have := hq.2; omega)
  have e : 2 * free l s q = 2 * free l t q + 2 := by unfold free; rw [uq]; omega
  omega

end pot

#print axioms frame_untouched
#print axioms list_untouched
#print axioms getWord32_keep
#print axioms word_keep
#print axioms frame_get
#print axioms start_q
#print axioms fixed_keep
#print axioms demand_keep
#print axioms cursor_keep
#print axioms used_keep
#print axioms used_q
#print axioms ret_of_record
#print axioms slots_keep
#print axioms term_q
#print axioms ordinary_record
#print axioms blocks_record

end Alias29.U2752.LogCap.View
