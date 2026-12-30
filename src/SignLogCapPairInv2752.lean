import SignLogCapLeafInv2752

/-! See docs/reduction/SignLogCapSearch2752.md, "Invariant", "Estimate"
and "Induction". The state half of the scan of the capped search at an
internal nonroot frame q, generic in the layer: the demand counter and
saved cursor of q, the partner-test arithmetic, and the two ends of a
scan, a matched pair record that returns into the parent and an
exhausted range that advances the demand and seeks q again. -/
namespace Alias29.U2752.LogCap.View
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Attached (Layer)
open LowerFrames (addr count w base addr_nat aligned count_le)
open LogHeap (lists capacity)
open TopSeek (word)
open Tree (used demand cursor slot range before free partners twinsLeft appends ordinary blocks
  frames slots done twins)
open Geom (listNat)
set_option autoImplicit false

variable {l : Layer} {s t : MachineState} {q j : Nat}

/-- Sibling frames have the same capacity: every schedule threshold is even. -/
theorem cap_sib (l : Layer) {j : Nat} (hj : j < 992) : capacity l (2*j+1) = capacity l (2*j) := by
  have h : ∀ i : Fin 992, capacity l (2*i.val+1) = capacity l (2*i.val) := by
    cases l <;> decide +kernel
  exact h ⟨j, hj⟩

/-- All partner tests up to demand σ+1 fit in cap², while the
demanded child of σ holds one record past its share. -/
theorem before_fits {c σ : Nat} (h : σ + 1 ≤ 2 * c) : before (σ+1) ≤ c * c := by
  have := Tree.before_mono h
  rw [Tree.before_double] at this
  exact this

theorem range_le (σ : Nat) : range σ ≤ σ + 1 := by unfold range; omega

/-- The partner-test count of a cursor one past record k of the sibling. -/
theorem done_slot (hb : 2*q + 1 < 1984) {k : Nat} (hk : k ≤ capacity l (2*q + (1 - demand s q % 2)))
    (e : cursor s q = slot l (2*q + (1 - demand s q % 2)) k) (nz : cursor s q ≠ 0) :
    done l s q = k := by
  have hb' : 2*q + (1 - demand s q % 2) < 1984 := by omega
  have n := Geom.slot_nat l hb' hk
  unfold done
  rw [if_neg nz, e]
  unfold slot
  rw [n, Geom.lists_nat l _ (by omega)]
  omega

theorem done_zero (z : cursor s q = 0) : done l s q = 0 := by
  unfold done; rw [if_pos z]

/-- The record counts of frame j when its extra record is present. -/
theorem counts_of {p : Bool} (h : (p || cursor s j != 0) = true) (c : Counts l j p s) :
    used l s (2*j) = (demand s j + 1)/2 + (if demand s j % 2 == 0 then 1 else 0) ∧
    used l s (2*j+1) = demand s j / 2 + (if demand s j % 2 == 1 then 1 else 0) := by
  unfold Counts at c
  simp only [h, Bool.true_and] at c
  exact c

theorem counts_mk {p : Bool} (h : (p || cursor s j != 0) = true)
    (e : used l s (2*j) = (demand s j + 1)/2 + (if demand s j % 2 == 0 then 1 else 0) ∧
      used l s (2*j+1) = demand s j / 2 + (if demand s j % 2 == 1 then 1 else 0)) :
    Counts l j p s := by
  unfold Counts
  simp only [h, Bool.true_and]
  exact e

/-- The demanded child of an extra record leaves room for one more test
round: σ + 1 ≤ 2·cap(2j). -/
theorem demand_room {p : Bool} (hj : j < 992) (h : (p || cursor s j != 0) = true)
    (c : Counts l j p s) (r0 : used l s (2*j) ≤ capacity l (2*j))
    (r1 : used l s (2*j+1) ≤ capacity l (2*j+1)) :
    demand s j + 1 ≤ 2 * capacity l (2*j) := by
  obtain ⟨e0, e1⟩ := counts_of h c
  rw [cap_sib l hj] at r1
  rcases Nat.mod_two_eq_zero_or_one (demand s j) with m | m
  · rw [show (demand s j % 2 == 0) = true by simp [m]] at e0; simp at e0; omega
  · rw [show (demand s j % 2 == 1) = true by simp [m]] at e1; simp at e1; omega

/-- A frame dword other than q's END and STEP/CUR dwords is not the
cursor write. -/
theorem frame_ne24 (hj : j < 1984) (hq : q < 1984) {o : Nat} (ho : o < 64)
    (ne : j ≠ q ∨ o ≠ 24) : addr j + BitVec.ofNat 64 o ≠ addr q + 24 := by
  intro e
  have := congrArg BitVec.toNat e
  rw [frame_off_nat hj ho, BitVec.toNat_add, addr_nat (Nat.le_of_lt hq),
    show (24 : Word).toNat = 24 from rfl] at this
  unfold base at this
  omega

theorem list_ne24 (hq : q < 1984) {a : Word} (lo : listNat l j ≤ a.toNat) : a ≠ addr q + 24 := by
  have low := Geom.listNat_low l j
  intro e
  rw [e, BitVec.toNat_add, addr_nat (Nat.le_of_lt hq), show (24 : Word).toNat = 24 from rfl] at lo
  unfold base at lo
  omega

section keepP
variable (keep : ∀ a, ¬ Touched l q a → a ≠ addr q + 24 → t.getMem a = s.getMem a)
include keep

theorem memP (hj : j < 1984) (hq : q < 1984) {o : Nat} (ho : o < 64) (ne : j ≠ q ∨ (8 ≤ o ∧ o ≠ 24)) :
    t.getMem (addr j + BitVec.ofNat 64 o) = s.getMem (addr j + BitVec.ofNat 64 o) :=
  keep _ (frame_untouched hj hq ho (by omega)) (frame_ne24 hj hq ho (by omega))

theorem w32P {c : Word} (hj : j < 1984) (hq : q < 1984) (hc : (alignToDword c).toNat < 64)
    (ne : j ≠ q ∨ (8 ≤ (alignToDword c).toNat ∧ (alignToDword c).toNat ≠ 24)) :
    t.getWord32 (addr j + c) = s.getWord32 (addr j + c) := by
  rw [WordMem.getWord32_eq, WordMem.getWord32_eq, (aligned_add (addr j) c (aligned hj rfl)).1]
  have := memP keep hj hq hc ne
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  rw [this]

theorem wordP (hj : j < 1984) (hq : q < 1984) {o : Nat}
    (hc : (alignToDword (BitVec.ofNat 64 o)).toNat < 64)
    (ne : j ≠ q ∨ (8 ≤ (alignToDword (BitVec.ofNat 64 o)).toNat ∧
      (alignToDword (BitVec.ofNat 64 o)).toNat ≠ 24)) :
    word t (addr j) o = word s (addr j) o := by
  unfold word
  have := memP keep hj hq hc ne
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  rw [this]

theorem demandP (hj : j < 1984) (hq : q < 1984) (ne : j ≠ q) : demand t j = demand s j := by
  unfold demand; rw [wordP keep hj hq (o := 24) (by decide) (Or.inl ne)]

theorem cursorP (hj : j < 1984) (hq : q < 1984) (ne : j ≠ q) : cursor t j = cursor s j := by
  unfold cursor; rw [wordP keep hj hq (o := 28) (by decide) (Or.inl ne)]

theorem usedP (hj : j < 1984) (hq : q < 1984) (ne : j ≠ q) : used l t j = used l s j := by
  unfold used; rw [wordP keep hj hq (o := 4) (by decide) (Or.inl ne)]

theorem fixedP {v : BitVec 32} (hj : j < 1984) (hq : q < 1984)
    (hi : t.getMem (addr q) = replaceWord32 (s.getMem (addr q)) 1 v) (fx : Fixed l j s) :
    Fixed l j t := by
  have g : ∀ {c : Word}, (alignToDword c).toNat < 64 → 8 ≤ (alignToDword c).toNat →
      (alignToDword c).toNat ≠ 24 → t.getWord32 (addr j + c) = s.getWord32 (addr j + c) :=
    fun hc h8 h24 => w32P keep hj hq hc (Or.inr ⟨h8, h24⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases e : j = q
    · subst e
      have a := aligned_add (addr j) 0 (aligned hj rfl)
      rw [WordMem.getWord32_eq, a.1, a.2,
        show alignToDword (0 : Word) = 0 from rfl, show (addr j + 0 : Word) = addr j by simp, hi,
        show byteOffset (0 : Word) / 4 = 0 from rfl, (WordMem.extractWord32_replaceWord32_other _ _).2]
      have st := fx.start
      rw [WordMem.getWord32_eq, a.1, a.2, show alignToDword (0 : Word) = 0 from rfl,
        show (addr j + 0 : Word) = addr j by simp, show byteOffset (0 : Word) / 4 = 0 from rfl] at st
      exact st
    · rw [w32P keep hj hq (c := 0) (by decide) (Or.inl e)]; exact fx.start
  · rw [g (by decide) (by decide) (by decide)]; exact fx.limit
  · rw [g (by decide) (by decide) (by decide)]; exact fx.modulus
  · rw [g (by decide) (by decide) (by decide)]; exact fx.left
  · rw [g (by decide) (by decide) (by decide)]; exact fx.parent
  · exact (memP keep hj hq (o := 32) (by decide) (Or.inr (by decide))).trans fx.header
  · intro h; rw [g (by decide) (by decide) (by decide)]; exact fx.triple h

/-- A record word of another frame is kept. -/
theorem recP (hj : j < 1984) (hq : q < 1984) (ne : j ≠ q) {i : Nat} (hi : i < capacity l j)
    {o : Nat} (ho : o < 32) :
    t.getMem (slot l j i + BitVec.ofNat 64 o) = s.getMem (slot l j i + BitVec.ofNat 64 o) := by
  have n := Geom.slot_nat l hj (Nat.le_of_lt hi)
  have h := Geom.listNat_high l hj
  apply keep _ (rec_untouched hj hq ne hi ho)
  apply list_ne24 (l := l) (j := j) hq
  rw [BitVec.toNat_add, show (slot l j i).toNat = _ from n, BitVec.toNat_ofNat]
  omega

theorem slotsP (hq : q < 1984) : slots t = slots s := by
  unfold slots Signer.Scan.Stores.UpperOffer.count
  rw [WordMem.getWord32_eq, WordMem.getWord32_eq, show alignToDword (0xb2010 : Word) = 0xb2010 from rfl]
  have low := Geom.listNat_low l q
  have aq := addr_nat (Nat.le_of_lt hq)
  unfold base at aq
  rw [keep]
  · rintro (e|e|⟨a, _⟩)
    · have := congrArg BitVec.toNat e
      rw [show (0xb2010 : Word).toNat = 0xb2010 from rfl, aq] at this; omega
    · apply e; unfold CapEngine.Outside; decide
    · rw [show (0xb2010 : Word).toNat = 0xb2010 from rfl] at a; omega
  · intro e
    have := congrArg BitVec.toNat e
    rw [show (0xb2010 : Word).toNat = 0xb2010 from rfl, BitVec.toNat_add, aq,
      show (24 : Word).toNat = 24 from rfl] at this; omega

theorem termP (hj : j < 1984) (hq : q < 1984) (ne : j ≠ q) : term l t j = term l s j := by
  unfold term partners twinsLeft appends done free
  rw [usedP keep hj hq ne, demandP keep hj hq ne, cursorP keep hj hq ne]

/-- The scan at an internal frame q ≥ 4 matched sibling record k-1:
it stored the cursor one past it, appended a pair record linking a
record of each child, and returns into the parent. -/
theorem ret_of_pair {pend : Bool} (inv : Inv l q pend s) (ex : (pend || cursor s q != 0) = true)
    (path : Path s q) (inner : Inner l q) (q2 : 2 ≤ q) (rootI : 4 ≤ q ∨ Root.RootIndex l t)
    (room : used l s q + 1 ≤ capacity l q)
    (hi : t.getMem (addr q) =
      replaceWord32 (s.getMem (addr q)) 1 ((lists l q + w (32*(used l s q + 1))).truncate 32))
    (hdem : demand t q = demand s q)
    {k : Nat} (hk1 : 1 ≤ k) (hk : k ≤ range (demand s q))
    (hcur : cursor t q = slot l (2*q + (1 - demand s q % 2)) k) (hd : done l s q ≤ k)
    {a b : Nat} (ha : a < used l s (2*q)) (hb : b < used l s (2*q+1))
    (lk16 : word t (slot l q (used l s q)) 16 = slot l (2*q) a)
    (lk20 : word t (slot l q (used l s q)) 20 = slot l (2*q+1) b)
    (old : ∀ i, i < used l s q →
      word t (slot l q i) 16 = word s (slot l q i) 16 ∧ word t (slot l q i) 20 = word s (slot l q i) 20)
    (pc : t.pc = LowerFrames.seekPC l + 72) (x4 : t.getReg .x4 = addr q) (rg : Regs t) :
    Ret l (q/2) t ∧
      ordinary l t + Tree.linear + (if 4 ≤ q then 7 * used l s q else 2560) + 4 * k =
        ordinary l s + 4 * done l s q ∧
      blocks l t + 2 = blocks l s := by
  have cl := count_le l
  have ev := count_even l
  have cq := inner.2
  have hq : q < 1984 := by omega
  have q992 : q < 992 := by omega
  have h2 : 2*q < 1984 := by omega
  have h3 : 2*q+1 < 1984 := by omega
  obtain ⟨pp, pc0, pd⟩ := path.parent (by omega)
  have dk : ∀ j, j < 1984 → j ≠ q → demand t j = demand s j := fun j hj ne => demandP keep hj hq ne
  have ck : ∀ j, j < 1984 → j ≠ q → cursor t j = cursor s j := fun j hj ne => cursorP keep hj hq ne
  have uk : ∀ j, j < 1984 → j ≠ q → used l t j = used l s j := fun j hj ne => usedP keep hj hq ne
  have uq : used l t q = used l s q + 1 := used_q hq room hi
  have umono : ∀ j, j < 1984 → used l s j ≤ used l t j := by
    intro j hj
    by_cases e : j = q
    · subst e; omega
    · rw [uk j hj e]
  have frq : Frame l q := ⟨by omega, by omega⟩
  have q1984 : q/2 < 1984 := by omega
  have pinner : Inner l (q/2) := ⟨by omega, by omega⟩
  have cq0 : Counts l q pend s := by
    have := inv.counts q inner; simpa using this
  have nz : cursor t q ≠ 0 := by
    rw [hcur]
    intro e
    have hb' : 2*q + (1 - demand s q % 2) < 1984 := by omega
    have r := (inv.filled _ ⟨by omega, by omega⟩ : Filled l (2*q + (1 - demand s q % 2)) s).room
    have n := Geom.slot_nat l hb' (show k ≤ capacity l _ from by
      have := counts_of ex cq0
      have f0 := (inv.filled (2*q) ⟨by omega, by omega⟩).room
      have f1 := (inv.filled (2*q+1) ⟨by omega, by omega⟩).room
      unfold range at hk
      have cs := cap_sib l q992
      rcases Nat.mod_two_eq_zero_or_one (demand s q) with m | m <;>
        · simp only [m, Nat.sub_zero, Nat.sub_self, Nat.add_zero] at this hk ⊢; simp at this; omega)
    have low := Geom.listNat_low l (2*q + (1 - demand s q % 2))
    have := congrArg BitVec.toNat e
    unfold slot at this
    rw [n] at this
    simp at this
    omega
  have rootT : Root.RootIndex l t := rootI.elim (fun q4 => inv.root.frame (inv.filled 2 (frame_two l).1).room
    (inv.filled 3 (frame_two l).2).room
    (fun a h => keep a (area_untouched q4 (by omega) h) (area_ne24 (by omega) (by omega) h))) id
  refine ⟨⟨pc, ?_, ⟨rg, ?_, ?_, ?_, ?_, ?_, rootT⟩, ?_, pinner, ?_⟩, ?_, ?_⟩
  · rw [dk _ q1984 (by omega), pd, x4]; congr 1; omega
  · intro j fj; exact fixedP keep (frame_lt fj) hq hi (inv.fixed j fj)
  · intro j fj
    have hj := frame_lt fj
    have f := inv.filled j fj
    by_cases e : j = q
    · subst e
      refine ⟨?_, by omega⟩
      have a := aligned_add (addr j) 4 (aligned hj rfl)
      rw [uq, WordMem.getWord32_eq, a.1, a.2, show alignToDword (4 : Word) = 0 from rfl,
        show (addr j + 0 : Word) = addr j by simp, hi, show byteOffset (4 : Word) / 4 = 1 from rfl,
        (WordMem.extractWord32_replaceWord32_same _ _).2]
    · refine ⟨?_, by rw [uk j hj e]; exact f.room⟩
      rw [uk j hj e, w32P keep hj hq (c := 4) (by decide) (Or.inl e)]
      exact f.finish
  · intro j ij
    have hj : j < 1984 := by have := ij.2; omega
    have c := inv.counts j ij
    have j2 : 2*j < 1984 := by have := ij.2; omega
    have j3 : 2*j+1 < 1984 := by have := ij.2; omega
    by_cases e : j = q/2
    · subst e
      have c' : used l s (2*(q/2)) = (demand s (q/2)+1)/2 ∧
          used l s (2*(q/2)+1) = demand s (q/2)/2 := by
        have ne : (q/2 == q) = false := by simp; omega
        simpa [Counts, pc0, ne] using c
      obtain ⟨c1, c2⟩ := c'
      simp only [Counts]
      rw [dk _ hj (by omega), ck _ hj (by omega), pc0]
      rcases Nat.mod_two_eq_zero_or_one q with m | m
      · have e2 : 2*(q/2) = q := by omega
        have dm : demand s (q/2) % 2 = 0 := pd.trans m
        rw [uk _ j3 (by omega), c2, e2, uq]
        rw [e2] at c1
        simp [dm]; omega
      · have e2 : 2*(q/2)+1 = q := by omega
        have dm : demand s (q/2) % 2 = 1 := pd.trans m
        rw [uk _ j2 (by omega), c1, e2, uq]
        rw [e2] at c2
        simp [dm]; omega
    · by_cases eq : j = q
      · subst eq
        apply counts_mk (by rw [Bool.or_eq_true]; right; exact bne_iff_ne.mpr nz)
        rw [uk _ j2 (by omega), uk _ j3 (by omega), hdem]
        exact counts_of ex cq0
      · have n2 : 2*j ≠ q := by omega
        have n3 : 2*j+1 ≠ q := by omega
        simp only [Counts] at c ⊢
        rw [uk _ j2 n2, uk _ j3 n3, dk _ hj eq, ck _ hj eq]
        simpa [e, eq] using c
  · intro j j2 ij
    have hj : j < 1984 := by have := ij.2; omega
    by_cases eq : j = q
    · subst eq
      intro _
      rw [hdem]
      exact ⟨k, hk1, hk, by rw [hcur]⟩
    · have sv := inv.saved j j2 ij
      unfold Saved at sv ⊢
      rw [ck _ hj eq, dk _ hj eq]
      exact sv
  · intro j j2 ij x r
    have hj : j < 1984 := by have := ij.2; omega
    have j2' : 2*j < 1984 := by have := ij.2; omega
    have j3 : 2*j+1 < 1984 := by have := ij.2; omega
    obtain ⟨i, ii, xe⟩ := r
    by_cases eq : j = q
    · subst eq
      rw [uq] at ii
      by_cases last : i = used l s j
      · subst last
        rw [xe, lk16, lk20]
        exact ⟨⟨a, by rw [uk _ j2' (by omega)]; exact ha, rfl⟩,
          ⟨b, by rw [uk _ j3 (by omega)]; exact hb, rfl⟩⟩
      · have i' : i < used l s j := by omega
        obtain ⟨o16, o20⟩ := old i i'
        obtain ⟨r16, r20⟩ := inv.links j j2 ij x ⟨i, i', xe⟩
        rw [xe] at r16 r20 ⊢
        rw [o16, o20]
        exact ⟨rec_mono (umono _ j2') r16, rec_mono (umono _ j3) r20⟩
    · rw [uk j hj eq] at ii
      have cap := (inv.filled j ⟨ij.1, by have := ij.2; omega⟩).room
      obtain ⟨r16, r20⟩ := inv.links j j2 ij x ⟨i, ii, xe⟩
      have w16 : word t x 16 = word s x 16 := by
        unfold word
        rw [show alignToDword (BitVec.ofNat 64 16) = BitVec.ofNat 64 16 from rfl, xe,
          recP keep hj hq eq (by omega) (by decide)]
      have w20 : word t x 20 = word s x 20 := by
        unfold word
        rw [show alignToDword (BitVec.ofNat 64 20) = BitVec.ofNat 64 16 from rfl, xe,
          recP keep hj hq eq (by omega) (by decide)]
      rw [w16, w20]
      exact ⟨rec_mono (umono _ j2') r16, rec_mono (umono _ j3) r20⟩
  · exact path_keep (q := q/2) (fun j h => ck j (by omega) (by omega))
      (fun j h => dk j (by omega) (by omega)) pp (by omega)
  · rw [ck _ q1984 (by omega)]; exact pc0
  · have f0 := (inv.filled (2*q) ⟨by omega, by omega⟩).room
    have f1 := (inv.filled (2*q+1) ⟨by omega, by omega⟩).room
    have dr := demand_room q992 ex cq0 f0 f1
    have bf := before_fits dr
    have bs : before (demand s q + 1) = before (demand s q) + range (demand s q) := rfl
    have hb' : 2*q + (1 - demand s q % 2) < 1984 := by omega
    have dt : done l t q = k := by
      have hcur' : cursor t q = slot l (2*q + (1 - demand t q % 2)) k := by rw [hdem]; exact hcur
      apply done_slot (by omega) _ hcur' nz
      · have := counts_of ex cq0
        unfold range at hk
        rw [hdem]
        have cs := cap_sib l q992
        rcases Nat.mod_two_eq_zero_or_one (demand s q) with m | m <;>
          · simp only [m, Nat.sub_zero, Nat.sub_self, Nat.add_zero] at this hk ⊢; simp at this; omega
    have tq : term l s q + 4 * done l s q =
        term l t q + Tree.linear + (if 4 ≤ q then 7 * used l s q else 2560) + 4 * k := by
      have ip : 2 ≤ q ∧ 2*q+1 < count l := ⟨by omega, by omega⟩
      have : Tree.linear * (capacity l q - used l s q) =
          Tree.linear * (capacity l q - (used l s q + 1)) + Tree.linear := by
        rw [show capacity l q - used l s q = (capacity l q - (used l s q + 1)) + 1 by omega,
          Nat.mul_add, Nat.mul_one]
      have cc : capacity l (2*q) * capacity l (2*q) ≥ before (demand s q) + k := by omega
      by_cases h4 : 4 ≤ q
      · have tm := twins_succ (used l s q)
        have mo := Tree.twins_mono room
        rw [if_pos h4]
        unfold term free partners twinsLeft appends
        rw [uq, if_pos ip, if_pos ip, if_pos h4, if_pos h4,
          if_neg (by omega), if_neg (by omega), tm, hdem, dt]
        rw [tm] at mo
        omega
      · rw [if_neg h4]
        unfold term partners twinsLeft appends free
        rw [uq, if_pos ip, if_pos ip, if_neg h4, if_neg h4,
          if_pos (by omega), if_pos (by omega), hdem, dt]
        have : 2560 * (capacity l q - used l s q) =
            2560 * (capacity l q - (used l s q + 1)) + 2560 := by
          rw [show capacity l q - used l s q = (capacity l q - (used l s q + 1)) + 1 by omega,
            Nat.mul_add, Nat.mul_one]
        omega
    rw [ordinary_eq, ordinary_eq, slotsP keep hq]
    unfold frames
    have h := range_sum_one (term l t) (term l s) q 2 (count l - 2)
      (fun j _ b ne => termP keep (by omega) hq ne) (by omega) (by omega)
    omega
  · rw [blocks_eq, blocks_eq]
    unfold frames
    have h := range_sum_one (fun j => 2 * free l t j) (fun j => 2 * free l s j) q 2 (count l - 2)
      (fun j _ b ne => by
        show 2 * free l t j = 2 * free l s j
        unfold free; rw [usedP keep (by omega) hq ne])
      (by omega) (by omega)
    have e : 2 * free l s q = 2 * free l t q + 2 := by unfold free; rw [uq]; omega
    omega

end keepP



section keepE
variable (keepE : ∀ a, a ≠ addr q + 24 → t.getMem a = s.getMem a)
include keepE

theorem w32E {c : Word} (hj : j < 1984) (hq : q < 1984) (hc : (alignToDword c).toNat < 64)
    (ne : j ≠ q ∨ (alignToDword c).toNat ≠ 24) :
    t.getWord32 (addr j + c) = s.getWord32 (addr j + c) := by
  rw [WordMem.getWord32_eq, WordMem.getWord32_eq, (aligned_add (addr j) c (aligned hj rfl)).1]
  have := keepE _ (frame_ne24 hj hq hc ne)
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  rw [this]

theorem usedE (hj : j < 1984) (hq : q < 1984) : used l t j = used l s j := by
  unfold used word
  have := keepE _ (frame_ne24 hj hq (o := 0) (by decide) (Or.inr (by decide)))
  rw [show alignToDword (BitVec.ofNat 64 4) = BitVec.ofNat 64 0 from rfl, this]

theorem fixedE (hj : j < 1984) (hq : q < 1984) (fx : Fixed l j s) : Fixed l j t := by
  have g : ∀ {c : Word}, (alignToDword c).toNat < 64 → (alignToDword c).toNat ≠ 24 →
      t.getWord32 (addr j + c) = s.getWord32 (addr j + c) :=
    fun hc h24 => w32E keepE hj hq hc (Or.inr h24)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g (c := 0) (by decide) (by decide)]; exact fx.start
  · rw [g (by decide) (by decide)]; exact fx.limit
  · rw [g (by decide) (by decide)]; exact fx.modulus
  · rw [g (by decide) (by decide)]; exact fx.left
  · rw [g (by decide) (by decide)]; exact fx.parent
  · exact (keepE _ (frame_ne24 hj hq (o := 32) (by decide) (Or.inr (by decide)))).trans fx.header
  · intro h; rw [g (by decide) (by decide)]; exact fx.triple h

/-- The scan at an internal nonroot frame q ran out of partners: the
demand advanced, the cursor cleared, and q seeks again. -/
theorem seek_of_exhaust {pend : Bool} (inv : Inv l q pend s) (ex : (pend || cursor s q != 0) = true)
    (path : Path s q) (inner : Inner l q) (q2 : 2 ≤ q)
    (hdem : demand t q = demand s q + 1) (hcur : cursor t q = 0)
    (hd : done l s q ≤ range (demand s q))
    (pc : t.pc = LowerFrames.seekPC l) (x4 : t.getReg .x4 = addr q) (rg : Regs t) :
    Seek l q t ∧
      ordinary l t + 4 * range (demand s q) = ordinary l s + 4 * done l s q ∧
      blocks l t = blocks l s := by
  have keep : ∀ a, ¬ Touched l q a → a ≠ addr q + 24 → t.getMem a = s.getMem a :=
    fun a _ h => keepE a h
  have cl := count_le l
  have ev := count_even l
  have cq := inner.2
  have hq : q < 1984 := by omega
  have q992 : q < 992 := by omega
  have dk : ∀ j, j < 1984 → j ≠ q → demand t j = demand s j := fun j hj ne => demandP keep hj hq ne
  have ck : ∀ j, j < 1984 → j ≠ q → cursor t j = cursor s j := fun j hj ne => cursorP keep hj hq ne
  have uk : ∀ j, j < 1984 → used l t j = used l s j := fun j hj => usedE keepE hj hq
  have cq0 : Counts l q pend s := by
    have := inv.counts q inner; simpa using this
  have rootT : Root.RootIndex l t := inv.root.frame (inv.filled 2 (frame_two l).1).room
    (inv.filled 3 (frame_two l).2).room (fun a h => keepE a (area_ne24 q2 hq h))
  refine ⟨⟨pc, x4, ⟨rg, ?_, ?_, ?_, ?_, ?_, rootT⟩, ?_, ⟨by omega, by omega⟩⟩, ?_, ?_⟩
  · intro j fj; exact fixedE keepE (frame_lt fj) hq (inv.fixed j fj)
  · intro j fj
    have hj := frame_lt fj
    have f := inv.filled j fj
    refine ⟨?_, by rw [uk j hj]; exact f.room⟩
    rw [uk j hj, w32E keepE hj hq (c := 4) (by decide) (Or.inr (by decide))]
    exact f.finish
  · intro j ij
    have hj : j < 1984 := by have := ij.2; omega
    have c := inv.counts j ij
    have j2 : 2*j < 1984 := by have := ij.2; omega
    have j3 : 2*j+1 < 1984 := by have := ij.2; omega
    by_cases eq : j = q
    · subst eq
      obtain ⟨e0, e1⟩ := counts_of ex cq0
      simp only [Counts, Bool.and_true, beq_self_eq_true, Bool.false_and, Bool.false_or, hcur,
        bne_self_eq_false]
      rw [uk _ j2, uk _ j3, hdem, e0, e1]
      simp only [ite_false, Nat.add_zero, Bool.false_eq_true]
      rcases Nat.mod_two_eq_zero_or_one (demand s j) with m | m
      · simp [m]; omega
      · simp [m]; omega
    · simp only [Counts] at c ⊢
      rw [uk _ j2, uk _ j3, dk _ hj eq, ck _ hj eq]
      simpa [eq] using c
  · intro j j2 ij
    have hj : j < 1984 := by have := ij.2; omega
    by_cases eq : j = q
    · subst eq; intro h; exact absurd hcur h
    · have sv := inv.saved j j2 ij
      unfold Saved at sv ⊢
      rw [ck _ hj eq, dk _ hj eq]
      exact sv
  · intro j j2 ij x r
    have hj : j < 1984 := by have := ij.2; omega
    have j2' : 2*j < 1984 := by have := ij.2; omega
    have j3 : 2*j+1 < 1984 := by have := ij.2; omega
    obtain ⟨i, ii, xe⟩ := r
    rw [uk j hj] at ii
    have cap := (inv.filled j ⟨ij.1, by have := ij.2; omega⟩).room
    have n := Geom.slot_nat l hj (show i ≤ capacity l j by omega)
    have hl := Geom.listNat_high l hj
    obtain ⟨r16, r20⟩ := inv.links j j2 ij x ⟨i, ii, xe⟩
    have k16 : t.getMem (x + 16) = s.getMem (x + 16) := by
      apply keepE
      apply list_ne24 (l := l) (j := j) hq
      rw [xe, BitVec.toNat_add, show (slot l j i).toNat = _ from n,
        show (16 : Word).toNat = 16 from rfl]
      omega
    have w16 : word t x 16 = word s x 16 := by
      unfold word
      rw [show alignToDword (BitVec.ofNat 64 16) = 16 from rfl, k16]
    have w20 : word t x 20 = word s x 20 := by
      unfold word
      rw [show alignToDword (BitVec.ofNat 64 20) = 16 from rfl, k16]
    rw [w16, w20]
    exact ⟨⟨r16.choose, by rw [uk _ j2']; exact r16.choose_spec.1, r16.choose_spec.2⟩,
      ⟨r20.choose, by rw [uk _ j3]; exact r20.choose_spec.1, r20.choose_spec.2⟩⟩
  · exact path_keep (q := q) (fun j h => ck j (by omega) (by omega))
      (fun j h => dk j (by omega) (by omega)) path (by omega)
  · have f0 := (inv.filled (2*q) ⟨by omega, by omega⟩).room
    have f1 := (inv.filled (2*q+1) ⟨by omega, by omega⟩).room
    have dr := demand_room q992 ex cq0 f0 f1
    have bf := before_fits dr
    have bs : before (demand s q + 1) = before (demand s q) + range (demand s q) := rfl
    have tq : term l s q + 4 * done l s q = term l t q + 4 * range (demand s q) := by
      have ip : 2 ≤ q ∧ 2*q+1 < count l := ⟨by omega, by omega⟩
      unfold term partners twinsLeft appends free
      rw [uk q hq, if_pos ip, if_pos ip, hdem, done_zero hcur, bs]
      generalize capacity l (2*q) * capacity l (2*q) = C at *
      omega
    have sl : slots t = slots s := by
      unfold slots Signer.Scan.Stores.UpperOffer.count
      rw [WordMem.getWord32_eq, WordMem.getWord32_eq, keepE]
      intro e
      have aq := addr_nat (Nat.le_of_lt hq)
      unfold base at aq
      have := congrArg BitVec.toNat e
      rw [show alignToDword (0xb2010 : Word) = 0xb2010 from rfl,
        show (0xb2010 : Word).toNat = 0xb2010 from rfl, BitVec.toNat_add, aq,
        show (24 : Word).toNat = 24 from rfl] at this
      omega
    rw [ordinary_eq, ordinary_eq, sl]
    unfold frames
    have h := range_sum_one (term l t) (term l s) q 2 (count l - 2)
      (fun j _ b ne => termP keep (by omega) hq ne) (by omega) (by omega)
    omega
  · rw [blocks_eq, blocks_eq]
    unfold frames
    apply range_sum_eq
    intro j _ hj
    unfold free; rw [uk j (by omega)]

end keepE


#print axioms counts_of
#print axioms demand_room
#print axioms frame_ne24
#print axioms fixedP
#print axioms recP
#print axioms ret_of_pair
#print axioms seek_of_exhaust
#print axioms cap_sib
#print axioms before_fits
#print axioms done_slot

end Alias29.U2752.LogCap.View
