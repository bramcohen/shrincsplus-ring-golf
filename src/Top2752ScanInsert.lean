import Top2752ScanSeek
import TopTwinsScan

/-!
# Appending an entry to a represented list

Status: proves the memory side of one insertion (store, twin scan, END update) at the level of
`Mem.Node`; not shown: the code runs that produce these states (the tip and matched parts use
`TopHash.Saved` and `TopTwins.Exit` for that).

Statements, for frame `j` with `n` entries `es` (values `vs`) and a new entry `e`:
* `scan_flags`: let `u` hold the old slots as `Node` describes them and the new slot `n` with TWIN
  0, with x16, x8 at slots 0 and `n` and x13, x15 the words of `e.v`. After any
  `TopTwins.Outcome u t n`, every slot `i ≤ n` has TWIN = `flag (vs ++ [e.v])` of its value and
  its other words unchanged. Also x26 = 1 if `e.v ∈ vs` and is unchanged otherwise, and every
  word that is not a TWIN word of the list is unchanged.
* `node_snoc`: with that and END = START + 32(n+1), `Node t j (es ++ [e]) lr' c` holds, where `lr'`
  agrees with `lr` on the old entries and gives the new entry's stored children.
Values below `131·2^120` (`InMerkle`) are determined by their two low words (`node_eq_of_words`),
so the machine's word comparison is equality of values.
-/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree (nodeLo0 nodeLo1 InMerkle)
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists)
open Alias29.U2752.WordMem
set_option autoImplicit false

/-! ### Values and flags -/

theorem node_eq_of_words {x y : FieldTree.Node} (hx : InMerkle x) (hy : InMerkle y)
    (e0 : nodeLo0 x = nodeLo0 y) (e1 : nodeLo1 x = nodeLo1 y) : x = y := by
  unfold InMerkle at hx hy
  have lx : x.toNat < 2^128 := lt_of_lt_of_le hx (by decide)
  have ly : y.toNat < 2^128 := lt_of_lt_of_le hy (by decide)
  have a := congrArg BitVec.toNat e0
  have b := congrArg BitVec.toNat e1
  simp only [nodeLo0, nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] at a b
  apply BitVec.eq_of_toNat_eq
  have dx := Nat.div_add_mod x.toNat (2^64)
  have dy := Nat.div_add_mod y.toNat (2^64)
  have qx : x.toNat / 2^64 < 2^64 := by omega
  have qy : y.toNat / 2^64 < 2^64 := by omega
  rw [Nat.mod_eq_of_lt qx, Nat.mod_eq_of_lt qy] at b
  omega

theorem flag_new (vs : List FieldTree.Node) (v : FieldTree.Node) : flag (vs ++ [v]) v = if v ∈ vs then 1 else 0 := by
  unfold flag
  rw [List.count_append, List.count_singleton_self]
  by_cases h : v ∈ vs
  · have := List.count_pos_iff.mpr h
    rw [if_pos (by omega), if_pos h]
  · rw [List.count_eq_zero_of_not_mem h, if_neg (by omega), if_neg h]

theorem flag_ne (vs : List FieldTree.Node) {v x : FieldTree.Node} (h : x ≠ v) : flag (vs ++ [v]) x = flag vs x := by
  unfold flag
  have z : List.count x [v] = 0 := List.count_eq_zero_of_not_mem (by simpa using h)
  rw [List.count_append, z, Nat.add_zero]

theorem flag_mem (vs : List FieldTree.Node) {v : FieldTree.Node} (h : v ∈ vs) : flag (vs ++ [v]) v = 1 := by
  rw [flag_new, if_pos h]

theorem flag_dup {vs : List FieldTree.Node} {i k : Nat} (hik : i < k) (hk : k < vs.length)
    (e : vs[i] = vs[k]) : flag vs vs[k] = 1 := by
  unfold flag
  rw [if_pos]
  rw [← List.duplicate_iff_two_le_count, List.duplicate_iff_exists_distinct_get]
  exact ⟨⟨i, by omega⟩, ⟨k, hk⟩, hik, e.symm, rfl⟩

/-! ### Slot addresses -/

theorem slot_nat {j i d : Nat} (hb : (lists j).toNat + 32 * i + 32 ≤ 2^32) (hd : d < 32) :
    (slotAt j i + BitVec.ofNat 64 d).toNat = (lists j).toNat + 32 * i + d := by
  rw [slotAt, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : (lists j).toNat + 32 * i < 2^64),
    Nat.mod_eq_of_lt (by omega : d < 2^64), Nat.mod_eq_of_lt (by omega)]

theorem slot_ne {j i k d d' : Nat} (hi : (lists j).toNat + 32 * i + 32 ≤ 2^32)
    (hk : (lists j).toNat + 32 * k + 32 ≤ 2^32) (hd : d < 32) (hd' : d' < 32)
    (ne : i ≠ k ∨ d ≠ d') : slotAt j i + BitVec.ofNat 64 d ≠ slotAt j k + BitVec.ofNat 64 d' := by
  intro e
  have := congrArg BitVec.toNat e
  rw [slot_nat hi hd, slot_nat hk hd'] at this
  omega

theorem twin_slot {j : Nat} (x16 : Word) (h : x16 = slotAt j 0) (i : Nat) :
    x16 + BitVec.ofNat 64 (32 * i) = slotAt j i := by
  rw [h]
  apply BitVec.eq_of_toNat_eq
  simp only [slotAt, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mul_zero, Nat.add_zero,
    Nat.mod_mod, Nat.add_mod]

/-! ### The twin scan on a represented list -/

variable {u t : MachineState} {j n md : Nat} {es : List Ent} {e : Ent}
  {lr : Nat → Ent → Nat × Nat} {l r : Nat}

/-- Words of a slot other than TWIN, and the TWIN half. -/
structure Kept (u t : MachineState) (p : Word) : Prop where
  w0 : t.getMem p = u.getMem p
  w8 : t.getMem (p + 8) = u.getMem (p + 8)
  w16 : t.getMem (p + 16) = u.getMem (p + 16)
  label : half t (p + 24) 0 = half u (p + 24) 0

theorem slot_of_kept {p : Word} {e : Ent} {l r tw tw' : Nat} (k : Kept u t p)
    (h : Slot u p md e l r tw) (tw1 : half t (p + 24) 1 = tw') : Slot t p md e l r tw' :=
  ⟨k.w0.trans h.lo, k.w8.trans h.hi, by rw [half, k.w16]; exact h.left,
    by rw [half, k.w16]; exact h.right, k.label.trans h.label, tw1⟩

theorem scan_flags (hn : (lists j).toNat + 32 * n + 32 ≤ 2^32) (len : es.length = n)
    (small : ∀ x ∈ es, InMerkle x.v) (hv : InMerkle e.v)
    (old : ∀ i (h : i < es.length), Slot u (slotAt j i) md es[i] (lr i es[i]).1 (lr i es[i]).2
      (flag (es.map Ent.v) es[i].v))
    (new : Slot u (slotAt j n) md e l r 0)
    (x16 : u.getReg .x16 = slotAt j 0) (x8 : u.getReg .x8 = slotAt j n)
    (x13 : u.getReg .x13 = nodeLo0 e.v) (x15 : u.getReg .x15 = nodeLo1 e.v)
    (out : TopTwins.Outcome u t n) :
    (∀ i (h : i < es.length), Slot t (slotAt j i) md es[i] (lr i es[i]).1 (lr i es[i]).2
      (flag (es.map Ent.v ++ [e.v]) es[i].v)) ∧
    Slot t (slotAt j n) md e l r (flag (es.map Ent.v ++ [e.v]) e.v) ∧
    t.getReg .x26 = (if e.v ∈ es.map Ent.v then 1 else u.getReg .x26) ∧
    (∀ p, (∀ i ≤ n, p ≠ slotAt j i + 24) → t.getMem p = u.getMem p) := by
  have bnd (i : Nat) (hi : i ≤ n) : (lists j).toNat + 32 * i + 32 ≤ 2^32 := by omega
  have tw (i : Nat) (hi : i < n) : TopTwins.Twin u (TopTwins.slot u i) ↔ es[i].v = e.v := by
    rw [TopTwins.Twin, TopTwins.slot, twin_slot _ x16, x13, x15]
    have o := old i (by omega)
    rw [o.lo, show (slotAt j i + 8) = slotAt j i + 8 from rfl, o.hi]
    constructor
    · rintro ⟨a, b⟩
      exact node_eq_of_words (small _ (List.getElem_mem _)) hv a b
    · intro h; rw [h]; exact ⟨rfl, rfl⟩
  have map_get (i : Nat) (hi : i < es.length) : (es.map Ent.v)[i]'(by simpa using hi) = es[i].v :=
    List.getElem_map _
  rcases out with ⟨miss, reg, mem⟩ | ⟨i, hi, miss, hit, mark⟩
  · have notin : e.v ∉ es.map Ent.v := by
      intro hm
      obtain ⟨k, hk, ek⟩ := List.getElem_of_mem hm
      rw [List.length_map] at hk
      rw [map_get k hk] at ek
      exact miss k (by omega) ((tw k (by omega)).mpr ek)
    have kp (p : Word) : Kept u t p :=
      ⟨mem _, mem _, mem _, by rw [half, half, mem]⟩
    refine ⟨fun k hk => slot_of_kept (kp _) (old k hk) ?_, slot_of_kept (kp _) new ?_,
      by rw [reg, if_neg notin], fun p _ => mem p⟩
    · rw [half, mem, ← half, (old k hk).twin, flag_ne]
      intro ek
      exact notin (ek ▸ List.mem_map_of_mem (List.getElem_mem hk))
    · rw [half, mem, ← half, new.twin, flag_new, if_neg notin]
  · obtain ⟨x26, mem⟩ := mark
    have vi : es[i].v = e.v := (tw i hi).mp hit
    have inv : e.v ∈ es.map Ent.v := vi ▸ List.mem_map_of_mem (List.getElem_mem _)
    rw [TopTwins.slot, twin_slot _ x16, x8] at mem
    have ne24 (k : Nat) (hk : k ≤ n) (d : Nat) (hd : d < 24) (k' : Nat) (hk' : k' ≤ n) :
        slotAt j k + BitVec.ofNat 64 d ≠ slotAt j k' + 24 :=
      slot_ne (d := d) (d' := 24) (bnd k hk) (bnd k' hk') (show d < 32 by omega) (by decide)
        (Or.inr (show d ≠ 24 by omega))
    have same (k : Nat) (hk : k ≤ n) (d : Nat) (hd : d < 24) :
        t.getMem (slotAt j k + BitVec.ofNat 64 d) = u.getMem (slotAt j k + BitVec.ofNat 64 d) := by
      rw [mem, if_neg (ne24 k hk d hd n le_rfl), if_neg (ne24 k hk d hd i (by omega))]
    have kp (k : Nat) (hk : k ≤ n) : Kept u t (slotAt j k) := by
      refine ⟨by simpa using same k hk 0 (by decide), same k hk 8 (by decide),
        same k hk 16 (by decide), ?_⟩
      rw [half, half, mem]
      split_ifs with h1 h2
      · rw [(TopTwins.flag_halves _).1, h1]
      · rw [(TopTwins.flag_halves _).1, h2]
      · rfl
    refine ⟨fun k hk => slot_of_kept (kp k (le_of_lt (len ▸ hk))) (old k hk) ?_,
      slot_of_kept (kp n le_rfl) new ?_, by rw [x26, if_pos inv], fun p hp => ?_⟩
    · rw [half, mem]
      by_cases kn : k = n
      · omega
      have a1 : slotAt j k + 24 ≠ slotAt j n + 24 :=
        slot_ne (bnd k (by omega)) (bnd n le_rfl) (by decide) (by decide) (.inl kn)
      rw [if_neg a1]
      by_cases ki : k = i
      · subst ki
        rw [if_pos rfl, (TopTwins.flag_halves _).2, vi, flag_mem _ inv]
        rfl
      · have a2 : slotAt j k + 24 ≠ slotAt j i + 24 :=
          slot_ne (bnd k (by omega)) (bnd i (by omega)) (by decide) (by decide) (.inl ki)
        rw [if_neg a2, ← half, (old k hk).twin]
        by_cases ek : es[k].v = e.v
        · -- a later copy of the first match: flagged when it was inserted
          have ik : i < k := by
            rcases Nat.lt_or_gt_of_ne ki with h | h
            · exact absurd ((tw k (by omega)).mpr ek) (miss k h)
            · exact h
          have d := flag_dup (vs := es.map Ent.v) (i := i) (k := k) ik (by simpa using hk)
            (by rw [map_get i (by omega), map_get k hk, vi, ek])
          rw [map_get k hk] at d
          rw [d, ek, flag_mem _ inv]
        · rw [flag_ne _ ek]
    · rw [half, mem, if_pos rfl, (TopTwins.flag_halves _).2, flag_mem _ inv]
      rfl
    · rw [mem, if_neg (hp n le_rfl), if_neg (hp i (by omega))]

/-- The list with the new entry, once END has moved. -/
theorem node_snoc {m : MachineState} {c : Nat} (h : Node m j es lr c) (hc : es.length < c)
    (hv : InMerkle e.v)
    (lr' : Nat → Ent → Nat × Nat) (agree : ∀ i (hi : i < es.length), lr' i es[i] = lr i es[i])
    (st : startOf t j = (lists j).toNat) (fin : endOf t j = (lists j).toNat + 32 * (es.length + 1))
    (slots : (∀ i (hi : i < es.length), Slot t (slotAt j i) (modulus (j / 2)) es[i]
      (lr i es[i]).1 (lr i es[i]).2 (flag (es.map Ent.v ++ [e.v]) es[i].v)) ∧
      Slot t (slotAt j es.length) (modulus (j / 2)) e (lr' es.length e).1 (lr' es.length e).2
        (flag (es.map Ent.v ++ [e.v]) e.v)) :
    Node t j (es ++ [e]) lr' c := by
  refine ⟨st, by rw [fin, List.length_append, List.length_singleton], by
    rw [List.length_append, List.length_singleton]; omega, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.small x hx
    · rw [List.mem_singleton.mp hx]; exact hv
  · intro i hi
    rw [List.length_append, List.length_singleton] at hi
    rw [List.map_append, List.map_singleton]
    by_cases hlt : i < es.length
    · rw [List.getElem_append_left hlt, agree i hlt]
      exact slots.1 i hlt
    · have : i = es.length := by omega
      subst this
      rw [List.getElem_append_right (by omega)]
      simpa using slots.2

end Alias29.U2752.Top.Mem
