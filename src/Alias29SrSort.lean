import Alias29TreeChain
/- Adapted from 2756 Match search routines. -/
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
section E1SrSort

/-!
# Tree search: the sort of `ms_twins`, without the machine

Lists of entry numbers, compared by a key. `Runs key w l`: the runs of length `w` of `l` are sorted. A pass of the bottom-up sort turns `Runs key w` into
`Runs key (2 w)`. `tw key l j`: `j` has an equal neighbour in `l`. In a sorted list without repeats that means: another number has the same key (`tw_iff`).
-/

namespace Alias29.Images.FieldTree.Sr

/-- `l` is sorted by `key`. -/
def Srt (key : Nat → Nat) (l : List Nat) : Prop := l.Pairwise fun x y => key x ≤ key y

/-- The merge of the program: the left head, unless the right one is smaller. -/
abbrev mrg (key : Nat → Nat) (l r : List Nat) : List Nat := List.merge l r fun x y => decide (key x ≤ key y)

theorem mrg_nil_left (key : Nat → Nat) (r : List Nat) : mrg key [] r = r := by simp [mrg]
theorem mrg_nil_right (key : Nat → Nat) (l : List Nat) : mrg key l [] = l := by simp [mrg]
theorem mrg_cons (key : Nat → Nat) (x y : Nat) (l r : List Nat) :
    mrg key (x :: l) (y :: r) = if key x ≤ key y then x :: mrg key l (y :: r) else y :: mrg key (x :: l) r := by
  simp [mrg, List.cons_merge_cons]

theorem mrg_perm (key : Nat → Nat) (l r : List Nat) : (mrg key l r).Perm (l ++ r) := List.merge_perm_append _
theorem mrg_length (key : Nat → Nat) (l r : List Nat) : (mrg key l r).length = l.length + r.length := by
  rw [(mrg_perm key l r).length_eq, List.length_append]

theorem mrg_srt {key : Nat → Nat} {l r : List Nat} (hl : Srt key l) (hr : Srt key r) : Srt key (mrg key l r) := by
  have h := List.pairwise_merge (le := fun x y => decide (key x ≤ key y)) (fun a b c => by simp; omega) (fun a b => by simp; omega) l r
    (by simpa [Srt] using hl) (by simpa [Srt] using hr)
  simpa [Srt] using h

/-- Every run of length `w` is sorted. -/
def Runs (key : Nat → Nat) (w : Nat) (l : List Nat) : Prop := ∀ k, Srt key ((l.drop (k * w)).take w)

theorem runs_one (key : Nat → Nat) (l : List Nat) : Runs key 1 l := fun k => by
  rcases h : l.drop (k * 1) with _ | ⟨x, t⟩ <;> simp [Srt]

theorem Runs.srt {key : Nat → Nat} {w : Nat} {l : List Nat} (h : Runs key w l) (hw : l.length ≤ w) : Srt key l := by
  simpa [List.take_of_length_le hw] using h 0

theorem Runs.fst {key : Nat → Nat} {w : Nat} {l : List Nat} (h : Runs key w l) : Srt key (l.take w) := by simpa using h 0
theorem Runs.snd {key : Nat → Nat} {w : Nat} {l : List Nat} (h : Runs key w l) : Srt key ((l.drop w).take w) := by simpa using h 1
theorem Runs.rest {key : Nat → Nat} {w : Nat} {l : List Nat} (h : Runs key w l) : Runs key w (l.drop (2 * w)) := fun k => by
  have := h (k + 2)
  rwa [List.drop_drop, show 2 * w + k * w = (k + 2) * w by ring]

/-- One merged run in front: full, or the last one. -/
theorem Runs.cons {key : Nat → Nat} {w : Nat} {m r : List Nat} (hm : Srt key m) (hr : Runs key w r) (h : m.length = w ∨ m.length ≤ w ∧ r = []) :
    Runs key w (m ++ r) := fun k => by
  rcases h with h | ⟨h, rfl⟩
  · cases k with
    | zero => simpa [← h] using hm
    | succ k =>
      have e : (m ++ r).drop ((k + 1) * w) = r.drop (k * w) := by
        rw [List.drop_append, List.drop_eq_nil_of_le (by rw [h, Nat.add_mul]; omega), h, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]; rfl
      rw [e]; exact hr k
  · rw [List.append_nil]
    exact hm.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _))

/-! ### Twins -/

/-- `j` has an equal neighbour in `l`. -/
def tw (key : Nat → Nat) : List Nat → Nat → Prop
  | x :: y :: r, j => (key x = key y ∧ (j = x ∨ j = y)) ∨ tw key (y :: r) j
  | _, _ => False

instance decTw (key : Nat → Nat) : ∀ l j, Decidable (tw key l j)
  | [], _ => isFalse id
  | [_], _ => isFalse id
  | x :: y :: r, j => by
      have := decTw key (y :: r) j
      unfold tw; infer_instance

theorem tw_mem {key : Nat → Nat} : ∀ {l : List Nat} {j : Nat}, tw key l j → j ∈ l
  | [], _, h => h.elim
  | [_], _, h => h.elim
  | x :: y :: r, j, h => by
      rcases h with ⟨-, rfl | rfl⟩ | h
      · simp
      · simp
      · exact List.mem_cons_of_mem _ (tw_mem h)

/-- **A mark exactly where a value occurs twice.** -/
theorem tw_iff {key : Nat → Nat} : ∀ {l : List Nat}, Srt key l → l.Nodup → ∀ j, tw key l j ↔ j ∈ l ∧ ∃ i ∈ l, i ≠ j ∧ key i = key j
  | [], _, _, j => by simp [tw]
  | [x], _, _, j => by
      simp only [tw, List.mem_singleton, false_iff]
      rintro ⟨rfl, i, rfl, h, -⟩; exact h rfl
  | x :: y :: r, hs, hn, j => by
      have hs' := List.pairwise_cons.mp hs
      have hn' := List.nodup_cons.mp hn
      have ih := tw_iff hs'.2 hn'.2 j
      have hxy : x ≠ y := fun h => hn'.1 (by simp [h])
      -- an entry with the key of `x` forces `y` to have it too
      have hy : ∀ i ∈ y :: r, key i = key x → key y = key x := fun i hi h => by
        have h1 := hs'.1 y (by simp)
        have h2 : key y ≤ key i := by
          rcases List.mem_cons.mp hi with rfl | hi
          · exact le_rfl
          · exact (List.pairwise_cons.mp hs'.2).1 i hi
        omega
      unfold tw
      constructor
      · rintro (⟨h, rfl | rfl⟩ | h)
        · exact ⟨by simp, y, by simp, hxy.symm, h.symm⟩
        · exact ⟨by simp, x, by simp, hxy, h⟩
        · obtain ⟨h1, i, hi, h2, h3⟩ := ih.mp h
          exact ⟨List.mem_cons_of_mem _ h1, i, List.mem_cons_of_mem _ hi, h2, h3⟩
      · rintro ⟨hj, i, hi, hne, hk⟩
        rcases List.mem_cons.mp hj with rfl | hj2
        · have hi' : i ∈ y :: r := (List.mem_cons.mp hi).resolve_left hne
          exact Or.inl ⟨(hy i hi' hk).symm, Or.inl rfl⟩
        · rcases List.mem_cons.mp hi with rfl | hi
          · by_cases h : j = y
            · exact Or.inl ⟨by rw [hk, h], Or.inr h⟩
            · exact Or.inr (ih.mpr ⟨hj2, y, by simp, fun e => h e.symm, (hy j hj2 hk.symm).trans hk⟩)
          · exact Or.inr (ih.mpr ⟨hj2, i, hi, hne, hk⟩)

/-- Another of the numbers below `n` has the key of `j`. -/
def Dup (key : Nat → Nat) (n j : Nat) : Prop := ∃ i < n, i ≠ j ∧ key i = key j

instance (key : Nat → Nat) (n j : Nat) : Decidable (Dup key n j) := by unfold Dup; infer_instance

theorem tw_iff_dup {key : Nat → Nat} {n : Nat} {l : List Nat} (hp : l.Perm (List.range n)) (hs : Srt key l) (j : Nat) :
    tw key l j ↔ j < n ∧ Dup key n j := by
  rw [tw_iff hs (hp.nodup_iff.mpr List.nodup_range)]
  simp only [hp.mem_iff, List.mem_range, Dup]

/-- The same in the words of `SearchP.loneP`: the value of `j` does not occur exactly once. -/
theorem dup_iff_count {α : Type} [DecidableEq α] {key : Nat → Nat} {vs : List α} (hk : ∀ i (hi : i < vs.length) j (hj : j < vs.length), key i = key j ↔ vs[i] = vs[j])
    {j : Nat} (hj : j < vs.length) : Dup key vs.length j ↔ vs.count vs[j] ≠ 1 := by
  have h1 : 1 ≤ vs.count vs[j] := List.count_pos_iff.mpr (List.getElem_mem hj)
  have h2 : 2 ≤ vs.count vs[j] ↔ Dup key vs.length j := by
    rw [← List.duplicate_iff_two_le_count, List.duplicate_iff_exists_distinct_get]
    constructor
    · rintro ⟨a, b, hab, ha, hb⟩
      simp only [List.get_eq_getElem] at ha hb
      by_cases h : a.1 = j
      · exact ⟨b.1, b.2, fun e => by have : a.1 < b.1 := hab; omega, (hk _ b.2 _ hj).mpr hb.symm⟩
      · exact ⟨a.1, a.2, h, (hk _ a.2 _ hj).mpr ha.symm⟩
    · rintro ⟨i, hi, hne, hkk⟩
      have e := (hk i hi j hj).mp hkk
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact ⟨⟨i, hi⟩, ⟨j, hj⟩, h, e.symm, rfl⟩
      · exact ⟨⟨j, hj⟩, ⟨i, hi⟩, h, rfl, e.symm⟩
  rw [← h2]; omega

/-- Some value occurs twice: the list of values is not `Nodup` (`PSt.twins`). -/
theorem exists_dup_iff {α : Type} [DecidableEq α] {key : Nat → Nat} {vs : List α} (hk : ∀ i (hi : i < vs.length) j (hj : j < vs.length), key i = key j ↔ vs[i] = vs[j]) :
    (∃ j < vs.length, Dup key vs.length j) ↔ ¬ vs.Nodup := by
  constructor
  · rintro ⟨j, hj, i, hi, hne, h⟩ hn
    exact hne ((hn.getElem_inj_iff).mp ((hk i hi j hj).mp h))
  · intro h
    by_contra hc
    apply h
    rw [List.nodup_iff_injective_get]
    intro a b hab
    by_contra hne
    exact hc ⟨b.1, b.2, a.1, a.2, fun e => hne (Fin.ext e), (hk _ a.2 _ b.2).mpr hab⟩

end Alias29.Images.FieldTree.Sr

end E1SrSort

section E1SrBase

/-!
# Tree search `ms_search` (`match.s`): proof plan and shared predicates

**Goal.** For every table `T` of a tree, `ms_search` simulates `SearchP.searchP`: same hash calls in the same order, same result (a0 = 1 and the chosen tree in
the heap, or a0 = 0), within the own cycles counted by `bound.py`.

**Memory** (node `i` of the heap, 1 = root; depth `d` has row `d` of the table)
* state of `i`, 4 words at `MS_STATE + 32 i`: entries, half-steps made, last read entry, waiting partner + 1 (0: none). Second phase: word 1 = length of the complete list;
* entry `j` of `i`, 3 words at `ebase i + 24 j`: value, value, then four 16-bit fields: left index, right index, `nx` (next + 1 in its bucket), `us` (next + 1
  among the usable entries; a twin has bit 48);
* bucket `x` of `i`, 1 word: first + 1 (low half), last + 1 (high half). Lazy buckets (`nx`) and usable buckets (`us`) are two separate tables;
* `MS_ES`: indices of the used entries. `MS_HL`, `MS_HN`: complete list by left index. `MS_MARK`: known pairs of one left entry. `MS_SA`, `MS_SB`: sort arrays.

**Shared predicates**
* `EntAt s eb j e w`: entry `j` at base `eb` has value `e.v` and last word `w`, with `w % 2^32 = e.li + 2^16 e.ri`;
* `Chain f s eb l`: the field at bit `f` (32 or 48) of the entries in `l` leads through `l` in order and ends with 0. `Bkt f s a eb l`: the bucket word at `a` holds
  first and last of `l`;
* `LazyAt T s i st` for `st : PSt`: entries, counters, the buckets of the entries that the parent has read, and the waiting pairs `q` (the chain from word 3);
  then the same for both children;
* `DoneAt T s i es nF us`: entries `es`, complete length `nF`, and the usable list `us` in the usable buckets of `i`.

**Parts and loop invariants**
1. `ms_twins`. `SrSort` (pure), `SrSortBlk` (blocks), `SrSortRun` (loops). `so_step`: the rest of the output is the merge of the rests of two runs. `so_run`:
   output so far is a permutation with sorted runs of length `2 w`. `so_pass`: `Runs key w` of a permutation, the arrays swapped. `so_twin`: marks of a suffix.
2. Chains. `ms_link` = append to a `Bkt`; walk = `Chain` tail; `ms_base`, `ms_kids`, `ms_append`, `ms_pair`, `ms_next_pair` without its hash, `ms_read`
   (`newP` = the chain of the sibling bucket), `ms_mark` (loop over `MS_HN`).
3. Hash. `ms_hjoin` = `askP`, `ms_htip` = `tipP`, over `hash_merge_m` and `hout_nodem`.
4. Lazy phase. No stack: a node that has made an entry goes on as its parent (`ms_read` halves s0). So the statement is about `m1_look`, by induction on the tree:
   from `m1_look` at node `i` with `LazyAt i`, `SimRun` of `fillP` ends at `m1_pair` of `i` with a waiting pair, or at `m2_start`, with `LazyAt` of the new state.
   Nodes outside `i` unchanged, except that a failed node may stop anywhere below.
5. Second phase at one node. `m2_more` = `moreP`; `m2_x`, `m2_y` = `useP` over `pairsP` (invariant: rest of the left chain, rest of the right chain, `MS_ES` holds
   `out`); `ms_twins` and `m2_use` = `loneP`. Then the walk over the tree: from `m2_down` at `i` to `m2_next` at `i` is `batchP`, by induction on the tree.
6. Frame: `ms_search` entry, clearing loops, `m1_found` (twins of all nodes), `m2_root`, `ms_pick` (parents before children), `ms_ret`.

**Parallel work.** After 1 and 2: prover A takes 3 and 4, prover B takes 5, prover C takes 6. They meet in two statements about the same `LazyAt` and `DoneAt`:
* A to C and B: `SimRun` from `m1_look` at the root with `LazyAt 1 (init)` to `fillP ..`, ending at `m1_found` or `m2_start` with `LazyAt` of both children;
* B to C: `SimRun` from `m2_down` at node `i` with `LazyAt i st` to `batchP c tr k i st`, ending at `m2_next` with `DoneAt i`, children included.
B needs `ms_hjoin` and `ms_htip` only as statements, so A states part 3 first.

All statements are for any image and any base address with `CodeAt image base CODE`. The addresses in `lui` and the targets of calls come with the final images.
-/

namespace Alias29.Images.FieldTree.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Images.Dp
open ShrincsGolfCandidate.S2795.Machine.Base

/-- `ms_twins` from `slli a2,s9,3` to its return. Labels: `so_fill` 4, `so_pass` 9, `so_run` 11, `so_mid` 14, `so_end` 17, `so_step` 24, `so_left` 35, `so_right` 38,
`so_put` 40, `so_sorted` 48, `so_twin` 53, `so_ret` 71. -/
def CODE_sort : List (BitVec 32) := [
  0x003c9613#32, 0x10060c63#32, 0x00050293#32, 0x00c50333#32, 0x00d2b023#32, 0x01868693#32, 0x00828293#32, 0xfe62eae3#32, 0x00800713#32, 0x08c77e63#32, 0x00000293#32, 0x00e287b3#32,
  0x00c7e463#32, 0x00060793#32, 0x00e78833#32, 0x00c86463#32, 0x00060813#32, 0x00550333#32, 0x00558e33#32, 0x00080293#32, 0x010586b3#32, 0x00f503b3#32, 0x00038793#32, 0x01050833#32,
  0x00033e83#32, 0x0003bf03#32, 0x02f37863#32, 0x0303f063#32, 0x000eb883#32, 0x000f3f83#32, 0x01f8ea63#32, 0x01f89e63#32, 0x008eb883#32, 0x008f3f83#32, 0x011fe863#32, 0x01de3023#32,
  0x00830313#32, 0x00c0006f#32, 0x01ee3023#32, 0x00838393#32, 0x008e0e13#32, 0xfade6ee3#32, 0xf8c2e2e3#32, 0x00050293#32, 0x00058513#32, 0x00028593#32, 0x00171713#32, 0xf69ff06f#32,
  0x00000893#32, 0x00c50633#32, 0xff860613#32, 0x00100f93#32, 0x030f9f93#32, 0x04c57463#32, 0x00053e83#32, 0x00853f03#32, 0x00850513#32, 0x000eb283#32, 0x000f3303#32, 0xfe6294e3#32,
  0x008eb283#32, 0x008f3303#32, 0xfc629ee3#32, 0x00100893#32, 0x010eb283#32, 0x01f2e2b3#32, 0x005eb823#32, 0x010f3283#32, 0x01f2e2b3#32, 0x005f3823#32, 0xfbdff06f#32, 0x00008067#32]

/-- Address of instruction `i` of a routine at `b`. -/
abbrev ad (b : Word) (i : Nat) : Word := b + BitVec.ofNat 64 (4 * i)

/-- The words at `a`, `a + 8`, .. are the numbers `ps`. -/
def Arr (s : MachineState) (a : Nat) (ps : List Nat) : Prop := ∀ i (h : i < ps.length), s.getMem (BitVec.ofNat 64 (a + 8 * i)) = BitVec.ofNat 64 ps[i]

/-- Value of the 24-byte entry `j` at base `eb` as one number: word 0 first, as the sort compares. -/
def keyAt (s : MachineState) (eb j : Nat) : Nat :=
  (s.getMem (BitVec.ofNat 64 (eb + 24 * j))).toNat * 2 ^ 64 + (s.getMem (BitVec.ofNat 64 (eb + 24 * j + 8))).toNat

end Alias29.Images.FieldTree.Sr

end E1SrBase

section E1SrSortBlk

/-! # Tree search: straight-line blocks of the sort in `ms_twins` -/

namespace Alias29.Images.FieldTree.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Images.Dp
open ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 8000

abbrev ss (i n : Nat) : List (BitVec 32) := (CODE_sort.drop i).take n

abbrev bA.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x25) (.c 3#64))
  ⟨⟨{ RegFile.init with r12 := e0 }, [], []⟩, (.ite .eq e0 (.c 0#64) (.c 0x111c#64) (.c 0x1008#64)), .branch, 2, 2⟩
theorem bA : (symRun {} (ss 0 2) 0x1000#64 9) = some bA.res := by rfl
abbrev bB.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r5 := (.reg .x10), r6 := (.bin .add (.reg .x10) (.reg .x12)) }, [], []⟩, (.c 0x1008#64), .fuel, 2, 2⟩
theorem bB : (symRun {} (ss 2 2) 0x1000#64 2) = some bB.res := by rfl
abbrev bF.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x5) (.c 8#64))
  ⟨⟨{ RegFile.init with r5 := e0, r13 := (.bin .add (.reg .x13) (.c 24#64)) }, [(⟨(some (.reg .x5)), 0#64⟩, (.reg .x13))], [.valid ⟨(some (.reg .x5)), 0#64⟩ 8]⟩, (.ite .ltu e0 (.reg .x6) (.c 0x1000#64) (.c 0x1010#64)), .branch, 4, 4⟩
theorem bF : (symRun {} (ss 4 4) 0x1000#64 9) = some bF.res := by rfl
abbrev bG.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r14 := (.c 8#64) }, [], []⟩, (.c 0x1004#64), .fuel, 1, 1⟩
theorem bG : (symRun {} (ss 8 1) 0x1000#64 1) = some bG.res := by rfl
abbrev bP.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .geu (.reg .x14) (.reg .x12) (.c 0x109c#64) (.c 0x1004#64)), .branch, 1, 1⟩
theorem bP : (symRun {} (ss 9 1) 0x1000#64 9) = some bP.res := by rfl
abbrev bP2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r5 := (.c 0#64) }, [], []⟩, (.c 0x1004#64), .fuel, 1, 1⟩
theorem bP2 : (symRun {} (ss 10 1) 0x1000#64 1) = some bP2.res := by rfl
abbrev bR1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x5) (.reg .x14))
  ⟨⟨{ RegFile.init with r15 := e0 }, [], []⟩, (.ite .ltu e0 (.reg .x12) (.c 0x100c#64) (.c 0x1008#64)), .branch, 2, 2⟩
theorem bR1 : (symRun {} (ss 11 2) 0x1000#64 9) = some bR1.res := by rfl
abbrev bR2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r15 := (.reg .x12) }, [], []⟩, (.c 0x1004#64), .fuel, 1, 1⟩
theorem bR2 : (symRun {} (ss 13 1) 0x1000#64 1) = some bR2.res := by rfl
abbrev bR3.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x15) (.reg .x14))
  ⟨⟨{ RegFile.init with r16 := e0 }, [], []⟩, (.ite .ltu e0 (.reg .x12) (.c 0x100c#64) (.c 0x1008#64)), .branch, 2, 2⟩
theorem bR3 : (symRun {} (ss 14 2) 0x1000#64 9) = some bR3.res := by rfl
abbrev bR4.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r16 := (.reg .x12) }, [], []⟩, (.c 0x1004#64), .fuel, 1, 1⟩
theorem bR4 : (symRun {} (ss 16 1) 0x1000#64 1) = some bR4.res := by rfl
abbrev bR5.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x10) (.reg .x15))
  ⟨⟨{ RegFile.init with r5 := (.reg .x16), r6 := (.bin .add (.reg .x10) (.reg .x5)), r7 := e0, r13 := (.bin .add (.reg .x11) (.reg .x16)), r15 := e0, r16 := (.bin .add (.reg .x10) (.reg .x16)), r28 := (.bin .add (.reg .x11) (.reg .x5)) }, [], []⟩, (.c 0x101c#64), .fuel, 7, 7⟩
theorem bR5 : (symRun {} (ss 17 7) 0x1000#64 7) = some bR5.res := by rfl
abbrev bS1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r29 := (.ld (.reg .x6)), r30 := (.ld (.reg .x7)) }, [], [.valid ⟨(some (.reg .x7)), 0#64⟩ 8, .valid ⟨(some (.reg .x6)), 0#64⟩ 8]⟩, (.ite .geu (.reg .x6) (.reg .x15) (.c 0x1038#64) (.c 0x100c#64)), .branch, 3, 3⟩
theorem bS1 : (symRun {} (ss 24 3) 0x1000#64 9) = some bS1.res := by rfl
abbrev bS2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .geu (.reg .x7) (.reg .x16) (.c 0x1020#64) (.c 0x1004#64)), .branch, 1, 1⟩
theorem bS2 : (symRun {} (ss 27 1) 0x1000#64 9) = some bS2.res := by rfl
abbrev bS3.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.reg .x29))
  let e1 : E := (.ld (.reg .x30))
  ⟨⟨{ RegFile.init with r17 := e0, r31 := e1 }, [], [.valid ⟨(some (.reg .x30)), 0#64⟩ 8, .valid ⟨(some (.reg .x29)), 0#64⟩ 8]⟩, (.ite .ltu e0 e1 (.c 0x101c#64) (.c 0x100c#64)), .branch, 3, 3⟩
theorem bS3 : (symRun {} (ss 28 3) 0x1000#64 9) = some bS3.res := by rfl
abbrev bS4.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .ne (.reg .x17) (.reg .x31) (.c 0x101c#64) (.c 0x1004#64)), .branch, 1, 1⟩
theorem bS4 : (symRun {} (ss 31 1) 0x1000#64 9) = some bS4.res := by rfl
abbrev bS5.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x29) (.c 8#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .add (.reg .x30) (.c 8#64))
  let e3 : E := (.ld e2)
  ⟨⟨{ RegFile.init with r17 := e1, r31 := e3 }, [], [.valid ⟨(some (.reg .x30)), 8#64⟩ 8, .valid ⟨(some (.reg .x29)), 8#64⟩ 8]⟩, (.ite .ltu e3 e1 (.c 0x1018#64) (.c 0x100c#64)), .branch, 3, 3⟩
theorem bS5 : (symRun {} (ss 32 3) 0x1000#64 9) = some bS5.res := by rfl
abbrev bL.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r6 := (.bin .add (.reg .x6) (.c 8#64)) }, [(⟨(some (.reg .x28)), 0#64⟩, (.reg .x29))], [.valid ⟨(some (.reg .x28)), 0#64⟩ 8]⟩, (.c 0x1014#64), .jump, 3, 3⟩
theorem bL : (symRun {} (ss 35 3) 0x1000#64 3) = some bL.res := by rfl
abbrev bQ.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x28) (.c 8#64))
  ⟨⟨{ RegFile.init with r28 := e0 }, [], []⟩, (.ite .ltu e0 (.reg .x13) (.c 0xfc0#64) (.c 0x1008#64)), .branch, 2, 2⟩
theorem bQ : (symRun {} (ss 40 2) 0x1000#64 9) = some bQ.res := by rfl
abbrev bRt.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x28) (.c 8#64))
  ⟨⟨{ RegFile.init with r7 := (.bin .add (.reg .x7) (.c 8#64)), r28 := e0 }, [(⟨(some (.reg .x28)), 0#64⟩, (.reg .x30))], [.valid ⟨(some (.reg .x28)), 0#64⟩ 8]⟩, (.ite .ltu e0 (.reg .x13) (.c 0xfc8#64) (.c 0x1010#64)), .branch, 4, 4⟩
theorem bRt : (symRun {} (ss 38 4) 0x1000#64 9) = some bRt.res := by rfl
abbrev bE.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .ltu (.reg .x5) (.reg .x12) (.c 0xf84#64) (.c 0x1004#64)), .branch, 1, 1⟩
theorem bE : (symRun {} (ss 42 1) 0x1000#64 9) = some bE.res := by rfl
abbrev bW.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r5 := (.reg .x10), r10 := (.reg .x11), r11 := (.reg .x10), r14 := (.bin .sll (.reg .x14) (.c 1#64)) }, [], []⟩, (.c 0xf78#64), .jump, 5, 5⟩
theorem bW : (symRun {} (ss 43 5) 0x1000#64 5) = some bW.res := by rfl
abbrev bT0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r12 := (.bin .add (.bin .add (.reg .x10) (.reg .x12)) (.c 0xfffffffffffffff8#64)), r17 := (.c 0#64), r31 := (.c 0x1000000000000#64) }, [], []⟩, (.c 0x1014#64), .fuel, 5, 5⟩
theorem bT0 : (symRun {} (ss 48 5) 0x1000#64 5) = some bT0.res := by rfl
abbrev bT1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .geu (.reg .x10) (.reg .x12) (.c 0x1048#64) (.c 0x1004#64)), .branch, 1, 1⟩
theorem bT1 : (symRun {} (ss 53 1) 0x1000#64 9) = some bT1.res := by rfl
abbrev bT2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.reg .x10))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .add (.reg .x10) (.c 8#64))
  let e3 : E := (.ld e2)
  let e4 : E := (.ld e3)
  ⟨⟨{ RegFile.init with r5 := e1, r6 := e4, r10 := e2, r29 := e0, r30 := e3 }, [], [.valid ⟨(some e3), 0#64⟩ 8, .valid ⟨(some e0), 0#64⟩ 8, .valid ⟨(some (.reg .x10)), 8#64⟩ 8, .valid ⟨(some (.reg .x10)), 0#64⟩ 8]⟩, (.ite .ne e1 e4 (.c 0xffc#64) (.c 0x1018#64)), .branch, 6, 6⟩
theorem bT2 : (symRun {} (ss 54 6) 0x1000#64 9) = some bT2.res := by rfl
abbrev bT3.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x29) (.c 8#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .add (.reg .x30) (.c 8#64))
  let e3 : E := (.ld e2)
  ⟨⟨{ RegFile.init with r5 := e1, r6 := e3 }, [], [.valid ⟨(some (.reg .x30)), 8#64⟩ 8, .valid ⟨(some (.reg .x29)), 8#64⟩ 8]⟩, (.ite .ne e1 e3 (.c 0xfe4#64) (.c 0x100c#64)), .branch, 3, 3⟩
theorem bT3 : (symRun {} (ss 60 3) 0x1000#64 9) = some bT3.res := by rfl
abbrev bT4.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x30) (.c 16#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .or e1 (.reg .x31))
  ⟨⟨{ RegFile.init with r5 := e2, r17 := (.c 1#64) }, [(⟨(some (.reg .x30)), 16#64⟩, e2), (⟨(some (.reg .x29)), 16#64⟩, (.bin .or (.ld (.bin .add (.reg .x29) (.c 16#64))) (.reg .x31)))], [.ne ⟨(some (.reg .x30)), 16#64⟩ ⟨(some (.reg .x29)), 16#64⟩, .valid ⟨(some (.reg .x30)), 16#64⟩ 8, .valid ⟨(some (.reg .x29)), 16#64⟩ 8]⟩, (.c 0xfd8#64), .jump, 8, 8⟩
theorem bT4 : (symRun { noAlias := true } (ss 63 8) 0x1000#64 8) = some bT4.res := by rfl

variable {image : Image} {b : Word}

/-- `t` follows `s` after `n` cycles at instruction `p`; only the registers `cl` changed. -/
structure Stp (image : Image) (b : Word) (n p : Nat) (cl : List Reg) (s t : MachineState) : Prop where
  run : Steps image s n n t
  pc : t.pc = ad b p
  regs : RegsPreserved cl s t

/-- The address is a word of memory. -/
abbrev Ok (a : Word) : Prop := accessValid a 8 = true

theorem pcT {b off x y : Word} {c : Bool} {P : Prop} [Decidable P] {p q : Nat} (h : c = true ↔ P) (hx : off + (x - 0x1000#64) = BitVec.ofNat 64 (4 * p))
    (hy : off + (y - 0x1000#64) = BitVec.ofNat 64 (4 * q)) : (if c = true then x else y) + (b + off - 0x1000#64) = ad b (if P then p else q) := by
  by_cases hp : P
  · rw [if_pos (h.mpr hp), if_pos hp]; exact bv_reloc_off _ _ _ _ hx
  · rw [if_neg (fun e => hp (h.mp e)), if_neg hp]; exact bv_reloc_off _ _ _ _ hy

theorem pcF {b off x y : Word} {c : Bool} {P : Prop} [Decidable P] {p q : Nat} (h : c = true ↔ ¬ P) (hx : off + (x - 0x1000#64) = BitVec.ofNat 64 (4 * q))
    (hy : off + (y - 0x1000#64) = BitVec.ofNat 64 (4 * p)) : (if c = true then x else y) + (b + off - 0x1000#64) = ad b (if P then p else q) := by
  by_cases hp : P
  · rw [if_neg (fun e => h.mp e hp), if_pos hp]; exact bv_reloc_off _ _ _ _ hy
  · rw [if_pos (h.mpr hp), if_neg hp]; exact bv_reloc_off _ _ _ _ hx

theorem cU (x y : Word) : x.ult y = true ↔ x.toNat < y.toNat := by simp [BitVec.ult]
theorem cV (x y : Word) : (!x.ult y) = true ↔ ¬ x.toNat < y.toNat := by simp [BitVec.ult]
theorem cE (x y : Word) : (x == y) = true ↔ x = y := by simp
theorem cN (x y : Word) : (x != y) = true ↔ ¬ x = y := by simp

theorem sA (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 0) :
    ∃ t, Stp image b 2 (if s.getReg .x25 <<< 3 = 0#64 then 71 else 2) [.x12] s t ∧
      t.getReg .x12 = s.getReg .x25 <<< 3 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bA rfl (CodeAt.sub hc 0 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bA.res, E.eval]; exact pcT (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem sB (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 2) :
    ∃ t, Stp image b 2 4 [.x5, .x6] s t ∧
      t.getReg .x5 = s.getReg .x10 ∧
      t.getReg .x6 = s.getReg .x10 + s.getReg .x12 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bB rfl (CodeAt.sub hc 2 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bB.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sF (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 4) (h : Ok (s.getReg .x5)) :
    ∃ t, Stp image b 4 (if (s.getReg .x5 + 8#64).toNat < (s.getReg .x6).toNat then 4 else 8) [.x5, .x13] s t ∧
      t.getReg .x5 = s.getReg .x5 + 8#64 ∧
      t.getReg .x13 = s.getReg .x13 + 24#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x5 then s.getReg .x13 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bF rfl (CodeAt.sub hc 4 4 (by decide)) s hpc (by simp only [Result.obligs, bF.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact h), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), fun a => by simp only [SymState.toState_getMem, bF.res, memEval, Addr.eval, E.eval, BitVec.add_zero]⟩
  rw [SymState.toState_pc]; dsimp only [bF.res, E.eval]; exact pcT (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem sG (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 8) :
    ∃ t, Stp image b 1 9 [.x14] s t ∧
      t.getReg .x14 = 8#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bG rfl (CodeAt.sub hc 8 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bG.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sP (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 9) :
    ∃ t, Stp image b 1 (if (s.getReg .x14).toNat < (s.getReg .x12).toNat then 10 else 48) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bP rfl (CodeAt.sub hc 9 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bP.res, E.eval]; exact pcF (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem sP2 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 10) :
    ∃ t, Stp image b 1 11 [.x5] s t ∧
      t.getReg .x5 = 0#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bP2 rfl (CodeAt.sub hc 10 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bP2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sR1 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 11) :
    ∃ t, Stp image b 2 (if (s.getReg .x5 + s.getReg .x14).toNat < (s.getReg .x12).toNat then 14 else 13) [.x15] s t ∧
      t.getReg .x15 = s.getReg .x5 + s.getReg .x14 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bR1 rfl (CodeAt.sub hc 11 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bR1.res, E.eval]; exact pcT (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem sR2 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 13) :
    ∃ t, Stp image b 1 14 [.x15] s t ∧
      t.getReg .x15 = s.getReg .x12 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bR2 rfl (CodeAt.sub hc 13 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bR2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sR3 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 14) :
    ∃ t, Stp image b 2 (if (s.getReg .x15 + s.getReg .x14).toNat < (s.getReg .x12).toNat then 17 else 16) [.x16] s t ∧
      t.getReg .x16 = s.getReg .x15 + s.getReg .x14 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bR3 rfl (CodeAt.sub hc 14 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bR3.res, E.eval]; exact pcT (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem sR4 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 16) :
    ∃ t, Stp image b 1 17 [.x16] s t ∧
      t.getReg .x16 = s.getReg .x12 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bR4 rfl (CodeAt.sub hc 16 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bR4.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sR5 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 17) :
    ∃ t, Stp image b 7 24 [.x5, .x6, .x7, .x13, .x15, .x16, .x28] s t ∧
      t.getReg .x5 = s.getReg .x16 ∧
      t.getReg .x6 = s.getReg .x10 + s.getReg .x5 ∧
      t.getReg .x7 = s.getReg .x10 + s.getReg .x15 ∧
      t.getReg .x13 = s.getReg .x11 + s.getReg .x16 ∧
      t.getReg .x15 = s.getReg .x10 + s.getReg .x15 ∧
      t.getReg .x16 = s.getReg .x10 + s.getReg .x16 ∧
      t.getReg .x28 = s.getReg .x11 + s.getReg .x5 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bR5 rfl (CodeAt.sub hc 17 7 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bR5.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sS1 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 24) (h1 : Ok (s.getReg .x6)) (h2 : Ok (s.getReg .x7)) :
    ∃ t, Stp image b 3 (if (s.getReg .x6).toNat < (s.getReg .x15).toNat then 27 else 38) [.x29, .x30] s t ∧
      t.getReg .x29 = s.getMem (s.getReg .x6) ∧
      t.getReg .x30 = s.getMem (s.getReg .x7) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bS1 rfl (CodeAt.sub hc 24 3 (by decide)) s hpc (by simp only [Result.obligs, bS1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bS1.res, E.eval]; exact pcF (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem sS2 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 27) :
    ∃ t, Stp image b 1 (if (s.getReg .x7).toNat < (s.getReg .x16).toNat then 28 else 35) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bS2 rfl (CodeAt.sub hc 27 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bS2.res, E.eval]; exact pcF (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem sS3 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 28) (h1 : Ok (s.getReg .x29)) (h2 : Ok (s.getReg .x30)) :
    ∃ t, Stp image b 3 (if (s.getMem (s.getReg .x29)).toNat < (s.getMem (s.getReg .x30)).toNat then 35 else 31) [.x17, .x31] s t ∧
      t.getReg .x17 = s.getMem (s.getReg .x29) ∧
      t.getReg .x31 = s.getMem (s.getReg .x30) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bS3 rfl (CodeAt.sub hc 28 3 (by decide)) s hpc (by simp only [Result.obligs, bS3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bS3.res, E.eval]; exact pcT (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem sS4 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 31) :
    ∃ t, Stp image b 1 (if s.getReg .x17 = s.getReg .x31 then 32 else 38) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bS4 rfl (CodeAt.sub hc 31 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bS4.res, E.eval]; exact pcF (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem sS5 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 32) (h1 : Ok (s.getReg .x29 + 8#64)) (h2 : Ok (s.getReg .x30 + 8#64)) :
    ∃ t, Stp image b 3 (if (s.getMem (s.getReg .x30 + 8#64)).toNat < (s.getMem (s.getReg .x29 + 8#64)).toNat then 38 else 35) [.x17, .x31] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bS5 rfl (CodeAt.sub hc 32 3 (by decide)) s hpc (by simp only [Result.obligs, bS5.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bS5.res, E.eval]; exact pcT (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem sL (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 35) (h : Ok (s.getReg .x28)) :
    ∃ t, Stp image b 3 40 [.x6] s t ∧
      t.getReg .x6 = s.getReg .x6 + 8#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x28 then s.getReg .x29 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bL rfl (CodeAt.sub hc 35 3 (by decide)) s hpc (by simp only [Result.obligs, bL.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact h), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), fun a => by simp only [SymState.toState_getMem, bL.res, memEval, Addr.eval, E.eval, BitVec.add_zero]⟩
  rw [SymState.toState_pc]; dsimp only [bL.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sRt (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 38) (h : Ok (s.getReg .x28)) :
    ∃ t, Stp image b 4 (if (s.getReg .x28 + 8#64).toNat < (s.getReg .x13).toNat then 24 else 42) [.x7, .x28] s t ∧
      t.getReg .x7 = s.getReg .x7 + 8#64 ∧
      t.getReg .x28 = s.getReg .x28 + 8#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x28 then s.getReg .x30 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bRt rfl (CodeAt.sub hc 38 4 (by decide)) s hpc (by simp only [Result.obligs, bRt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact h), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), fun a => by simp only [SymState.toState_getMem, bRt.res, memEval, Addr.eval, E.eval, BitVec.add_zero]⟩
  rw [SymState.toState_pc]; dsimp only [bRt.res, E.eval]; exact pcT (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem sQ (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 40) :
    ∃ t, Stp image b 2 (if (s.getReg .x28 + 8#64).toNat < (s.getReg .x13).toNat then 24 else 42) [.x28] s t ∧
      t.getReg .x28 = s.getReg .x28 + 8#64 ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bQ rfl (CodeAt.sub hc 40 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bQ.res, E.eval]; exact pcT (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem sE (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 42) :
    ∃ t, Stp image b 1 (if (s.getReg .x5).toNat < (s.getReg .x12).toNat then 11 else 43) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bE rfl (CodeAt.sub hc 42 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bE.res, E.eval]; exact pcT (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem sW (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 43) :
    ∃ t, Stp image b 5 9 [.x5, .x10, .x11, .x14] s t ∧
      t.getReg .x10 = s.getReg .x11 ∧
      t.getReg .x11 = s.getReg .x10 ∧
      t.getReg .x14 = s.getReg .x14 <<< 1 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bW rfl (CodeAt.sub hc 43 5 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bW.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sT0 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 48) :
    ∃ t, Stp image b 5 53 [.x12, .x17, .x31] s t ∧
      t.getReg .x12 = s.getReg .x10 + s.getReg .x12 + 18446744073709551608#64 ∧
      t.getReg .x17 = 0#64 ∧
      t.getReg .x31 = 1#64 <<< 48 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bT0 rfl (CodeAt.sub hc 48 5 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bT0.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem sT1 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 53) :
    ∃ t, Stp image b 1 (if (s.getReg .x10).toNat < (s.getReg .x12).toNat then 54 else 71) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bT1 rfl (CodeAt.sub hc 53 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bT1.res, E.eval]; exact pcF (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem sT2 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 54)
    (h1 : Ok (s.getReg .x10)) (h2 : Ok (s.getReg .x10 + 8#64)) (h3 : Ok (s.getMem (s.getReg .x10))) (h4 : Ok (s.getMem (s.getReg .x10 + 8#64))) :
    ∃ t, Stp image b 6 (if s.getMem (s.getMem (s.getReg .x10)) = s.getMem (s.getMem (s.getReg .x10 + 8#64)) then 60 else 53) [.x5, .x6, .x10, .x29, .x30] s t ∧
      t.getReg .x10 = s.getReg .x10 + 8#64 ∧
      t.getReg .x29 = s.getMem (s.getReg .x10) ∧
      t.getReg .x30 = s.getMem (s.getReg .x10 + 8#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bT2 rfl (CodeAt.sub hc 54 6 (by decide)) s hpc (by simp only [Result.obligs, bT2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h4, h3, h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bT2.res, E.eval]; exact pcF (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem sT3 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 60) (h1 : Ok (s.getReg .x29 + 8#64)) (h2 : Ok (s.getReg .x30 + 8#64)) :
    ∃ t, Stp image b 3 (if s.getMem (s.getReg .x29 + 8#64) = s.getMem (s.getReg .x30 + 8#64) then 63 else 53) [.x5, .x6] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bT3 rfl (CodeAt.sub hc 60 3 (by decide)) s hpc (by simp only [Result.obligs, bT3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [bT3.res, E.eval]; exact pcF (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem sT4 (hc : CodeAt image b CODE_sort) (s : MachineState) (hpc : s.pc = ad b 63)
    (h1 : Ok (s.getReg .x29 + 16#64)) (h2 : Ok (s.getReg .x30 + 16#64)) (hn : s.getReg .x30 + 16#64 ≠ s.getReg .x29 + 16#64) :
    ∃ t, Stp image b 8 53 [.x5, .x17] s t ∧
      t.getReg .x17 = 1#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x30 + 16#64 then s.getMem (s.getReg .x30 + 16#64) ||| s.getReg .x31 else if a = s.getReg .x29 + 16#64 then s.getMem (s.getReg .x29 + 16#64) ||| s.getReg .x31 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc bT4 rfl (CodeAt.sub hc 63 8 (by decide)) s hpc (by simp only [Result.obligs, bT4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]; exact ⟨hn, h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), fun a => by simp only [SymState.toState_getMem, bT4.res, memEval, Addr.eval, E.eval, BinOp.eval]; rfl⟩
  rw [SymState.toState_pc]; dsimp only [bT4.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

end Alias29.Images.FieldTree.Sr

end E1SrSortBlk

