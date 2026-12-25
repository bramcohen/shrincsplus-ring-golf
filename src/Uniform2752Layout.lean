import Uniform2752SignerTree
import Alias29SrShared
import Alias29Cycles

/-! Statement and proofs; built by the lead before landing.

The memory layout of the tree search (`ms_search`, `Alias29SrSpec` constants) against what the three
2,752 candidate trees `signerTree 0 / 1 / 2` (`Uniform2752.SignerTree`) need.

Regions (`regions`, ascending, pairwise disjoint, each inside `[0, 2^24)`; the part from `0x110000`
(`work`) is contiguous and covers `[0x110000, 2^24)`; the bytes between the first two regions and
`0x110000` are not listed and are as on main). Sizes on main, in bytes:
hash buffer 96; search scratch `0x50040..0x53380` 13120 (the top pair is written at `0x50040`); node
states `MS_STATE` 32768 (1024 nodes of 32 bytes); `MS_HL` 49152 and `MS_MARK` 49152 (6144 entries each);
`MS_ES` 90112 (11264); `MS_SA` 180224 (22528 pointers); `MS_HN` 122880 (15360); entries `MS_ENT..MS_SB`
4177920; `MS_SB` 180224 (22528); buckets `[0x5b8000, 0xdd3000)` 8499200; gap `0xdd3000..0xde0000` 53248
(`TabOK.tb` needs 640 bytes outside `[0x110000, 0xdd3000)`; its place is not fixed on main); leaf cache
`0xde0000..0xfcfb00` 2030336 (`412 * 22 * 224`); top zone `0xfcfb00..2^24` 197888 (stack frame, meta,
image data from `dataBase`).

Needs of a tree `t` (heap root `1`, children `2 i`, `2 i + 1`; nodes `i` with `2 ≤ i`, as `Tab.Nd`):
* node states: `32 * (maxIdx t 1 + 1)` (the heap is indexed, a short branch does not shorten it);
* `MS_HL`, `MS_MARK`: `8 * maxRoom 4 t 1` (`Lim.kid`: `room i ≤ 6144` for `4 ≤ i`);
* `MS_ES` (and `MS_HN`, taken equal: `Lim` has no field for `MS_HN`, only its comment): `8 * maxCap 2 t 1`
  (`Lim.cap`: `cap i ≤ 11264` for the joins);
* `MS_SA`, `MS_SB`: `8 * maxRoom 2 t 1` (`SrCall`: at most `22528` pointers);
* entries: `SignerTree.entryBytes`;
* buckets: `bucketBytes bt t = 8 * (tables * 2^bt)` summed over the nodes (one table per node at depth
  1, two below, tips two tables of `2^0`); the match bits `bt d` of depth `d` are the bits of
  `Alias29.Cycles.bits` row `i` for the depths of the old tree and the PARAMETER `x` for the one new
  depth (`btWith i x`). The need is `A + 16 * c * 2^x` (theorems `bucket_*`), and the largest `x` with
  the bucket region holding is `10` for all three trees (a parameter, not a derived number).

`totalNeed`: `0x110000` (everything below, as on main) plus the needs plus `640` plus `2030336` plus
`197888` (leaf cache and top zone as on main). It is a sum, not a fit of the fixed windows: the entries
alone exceed their region for all three trees.

Cost rows (`Alias29.Cycles.aux`, second conjunct of `Cycles.tables`): `auxNew` mirrors `aux` and
`auxLevel` node by node with the caps of the signer tree; the depth range is the whole tree (levels
`0..8` for trees 0, 2 and `0..9` for tree 1, one more than `h = 8, 9, 8` on main), the match bits of the
new level are the parameter `x`; `tail`, `srt` are those of main; `nonce` is the tip width. Old
values `78818400, 96467182, 94139314`; new `C + 384 * 2^x`, `C + 720 * 2^x`, `C + 384 * 2^x`.

`sum_room_le`: for ANY `Tab` with `TabOK`, the entries of the nodes `Nd i` take at most `0x58c000 - 0x190000`
bytes in total (disjoint intervals `[eb i, eb i + 24 room i)` by `TabOK.sep`, inside the entry region by
`TabOK.eb`). Nothing beyond `TabOK` is used.

Notes on the bucket bits, the entry bridge and the heap inputs (nothing below changes a declaration):
* Match bits are keyed by heap depth (`bt d`). In tree 1 the short branch puts depth-mates in different
  width layers (the right-right-right-right path skips a layer, `capsPath_one_short`), so the bucket
  bit parameter `x` at the new depth is not a single value for tree 1: nodes of one heap depth do not
  all sit in the same width layer, and `btWith 1 x` (one `x` per depth) is a model, not a derived table.
* `sum_room_le` is stated for a `Tab` with `TabOK`. For tree 1 no `Tab` of main's kind exists
  (`TabOK.tip0 ≤ 512`, a perfect heap `Nd i` for `i < 2 * tip0`; tree 1 has 992 tips and an index up to
  1983), so the bridge from `sum_room_le` to `entryBytes` (`row_entries`) needs a new table model for
  tree 1. It holds for trees 0 and 2 only through a `Tab`.
* Heap inputs: `TabOK.hp` gives `hp + 128 * tip0 ≤ 0x110000` and `TabOK.hpo` gives `0x1060 ≤ hp`; the
  heap-input region is `[hp, hp + 128 * tip0)` (`Env.inp`: `hp + 64 * i`, `i < 2 * tip0`, two nodes of
  32 bytes). `totalNeed` does not add these bytes (`total_one` and the others count `0x110000` as one
  block, as on main). `heapNeed`, `heapStartMax`: `128 * tips` bytes, tips `512, 992, 512`, so
  `65536, 126976, 65536` bytes (about double for tree 1), largest start `0x110000 - 128 * tips`
  (`heap_need`).
* Sources: the scratch region `0x50040..0x53380` is the literals `327744` and `340864` of
  `Alias29SrOuter` line 13 (`Safe`, the range outside which memory is unchanged); what it is for is not
  stated there; `Alias29StartMarks` line 16 (`pairAt`) reads words at `327744` and `327752`. The bound of
  `22528` pointers is `Alias29SrCall` line 96, `sort_geo` (`MS_SA + 8 * 22528 ≤ MS_HN`,
  `MS_SB + 8 * 22528 = srTabLo`, hypothesis `hm' : m ≤ 22528`); `22528 * 8 = 180224 = 0x2c000`. -/

set_option autoImplicit false

namespace Uniform2752.Layout

open Alias29.Images.FieldTree.Sr
open Uniform2752.SignerTree

/-! ### Regions -/

abbrev Reg := ℕ × ℕ

def regSize (r : Reg) : ℕ := r.2 - r.1

def lowRegs : List Reg := [(0x1000, 0x1060), (0x50040, 0x53380)]

def workRegs : List Reg :=
  [(0x110000, 0x118000), (0x118000, 0x124000), (0x124000, 0x130000), (0x130000, 0x146000),
   (0x146000, 0x172000), (0x172000, 0x190000), (0x190000, 0x58c000), (0x58c000, 0x5b8000),
   (0x5b8000, 0xdd3000), (0xdd3000, 0xde0000), (0xde0000, 0xfcfb00), (0xfcfb00, 2 ^ 24)]

def regions : List Reg := lowRegs ++ workRegs

theorem regions_disjoint : regions.Pairwise (fun a b => a.2 ≤ b.1) := by decide +kernel

theorem regions_inside : ∀ r ∈ regions, r.1 < r.2 ∧ r.2 ≤ 2 ^ 24 := by decide +kernel

theorem regions_sizes : regions.map regSize =
    [96, 13120, 32768, 49152, 49152, 90112, 180224, 122880, 4177920, 180224, 8499200, 53248,
      2030336, 197888] := by decide +kernel

def chained : ℕ → List Reg → Bool
  | _, [] => true
  | s, r :: rs => r.1 == s && chained r.2 rs

def endOf : ℕ → List Reg → ℕ
  | s, [] => s
  | _, r :: rs => endOf r.2 rs

theorem cover_aux : ∀ (L : List Reg) (s : ℕ), chained s L = true → ∀ a, s ≤ a → a < endOf s L →
    ∃ r ∈ L, r.1 ≤ a ∧ a < r.2
  | [], s, _, a, h1, h2 => by
    have : a < s := h2
    omega
  | r :: rs, s, hc, a, h1, h2 => by
    have hc' : (r.1 == s && chained r.2 rs) = true := hc
    rw [Bool.and_eq_true, beq_iff_eq] at hc'
    obtain ⟨hc1, hc2⟩ := hc'
    by_cases ha : a < r.2
    · exact ⟨r, by simp, by omega, ha⟩
    · obtain ⟨r', hr', h3⟩ := cover_aux rs r.2 hc2 a (by omega) h2
      exact ⟨r', by simp [hr'], h3⟩

theorem work_chain : chained 0x110000 workRegs = true ∧ endOf 0x110000 workRegs = 2 ^ 24 := by
  decide +kernel

theorem work_cover : ∀ a, 0x110000 ≤ a → a < 2 ^ 24 → ∃ r ∈ workRegs, r.1 ≤ a ∧ a < r.2 :=
  fun a h1 h2 => cover_aux workRegs 0x110000 work_chain.1 a h1 (by rw [work_chain.2]; exact h2)

/-! ### Needs of a tree -/

def maxIdx : Tr → ℕ → ℕ
  | .tip _, i => i
  | .join _ _ l r, i => max (maxIdx l (2 * i)) (maxIdx r (2 * i + 1))

def maxRoom (lo : ℕ) : Tr → ℕ → ℕ
  | .tip r, i => if lo ≤ i then r else 0
  | .join _ n l r, i =>
    max (if lo ≤ i then 2 * n else 0) (max (maxRoom lo l (2 * i)) (maxRoom lo r (2 * i + 1)))

def maxCap (lo : ℕ) : Tr → ℕ → ℕ
  | .tip _, _ => 0
  | .join _ n l r, i =>
    max (if lo ≤ i then n else 0) (max (maxCap lo l (2 * i)) (maxCap lo r (2 * i + 1)))

def stateNeed (t : Tr) : ℕ := 32 * (maxIdx t 1 + 1)
def hlNeed (t : Tr) : ℕ := 8 * maxRoom 4 t 1
def esNeed (t : Tr) : ℕ := 8 * maxCap 2 t 1
def saNeed (t : Tr) : ℕ := 8 * maxRoom 2 t 1

def joinsAt : ℕ → Tr → ℕ
  | 0, .join _ _ _ _ => 1
  | 0, .tip _ => 0
  | _ + 1, .tip _ => 0
  | d + 1, .join _ _ l r => joinsAt d l + joinsAt d r

def tipsAt : ℕ → Tr → ℕ
  | 0, .join _ _ _ _ => 0
  | 0, .tip _ => 1
  | _ + 1, .tip _ => 0
  | d + 1, .join _ _ l r => tipsAt d l + tipsAt d r

def tipTotal : Tr → ℕ
  | .tip _ => 1
  | .join _ _ l r => tipTotal l + tipTotal r

def joinSlots (bt : ℕ → ℕ) (t : Tr) : ℕ :=
  ((List.range 12).map fun d =>
    (if d = 0 then 0 else if d = 1 then 1 else 2) * joinsAt d t * 2 ^ bt d).sum

def tipSlots (t : Tr) : ℕ := ((List.range 12).map fun d => 2 * tipsAt d t).sum

def bucketBytes (bt : ℕ → ℕ) (t : Tr) : ℕ := 8 * (joinSlots bt t + tipSlots t)

/-- Match bits at heap depth `d` for tree `i`: the row `i` of `Alias29.Cycles.bits` where main has it,
the parameter `x` below. -/
def btWith (i x d : ℕ) : ℕ :=
  if d ≤ (Alias29.Cycles.bits.getD i []).length then (Alias29.Cycles.bits.getD i []).getD (d - 1) 0
  else x

def totalNeed (t : Tr) (bt : ℕ → ℕ) : ℕ :=
  0x110000 + stateNeed t + 2 * hlNeed t + 2 * esNeed t + 2 * saNeed t + entryBytes t +
    bucketBytes bt t + 640 + 2030336 + 197888

/-! ### Rows: node states -/

theorem row_state :
    stateNeed (signerTree 0) = 32768 ∧ stateNeed (signerTree 1) = 63488 ∧
    stateNeed (signerTree 2) = 32768 ∧ maxIdx (signerTree 0) 1 = 1023 ∧
    maxIdx (signerTree 1) 1 = 1983 ∧ maxIdx (signerTree 2) 1 = 1023 ∧
    32768 = 32768 + 0 ∧ 63488 = 32768 + 30720 := by decide +kernel

/-! ### Rows: `MS_HL`, `MS_MARK` (each), `MS_ES`, `MS_HN`, `MS_SA`, `MS_SB` -/

theorem row_hl :
    hlNeed (signerTree 0) = 38880 ∧ hlNeed (signerTree 1) = 36528 ∧ hlNeed (signerTree 2) = 39712 ∧
    49152 = 38880 + 10272 ∧ 49152 = 36528 + 12624 ∧ 49152 = 39712 + 9440 := by decide +kernel

theorem row_es :
    esNeed (signerTree 0) = 84888 ∧ esNeed (signerTree 1) = 74160 ∧ esNeed (signerTree 2) = 87904 ∧
    90112 = 84888 + 5224 ∧ 90112 = 74160 + 15952 ∧ 90112 = 87904 + 2208 := by decide +kernel

theorem row_hn :
    122880 = 84888 + 37992 ∧ 122880 = 74160 + 48720 ∧ 122880 = 87904 + 34976 := by decide

theorem row_sa :
    saNeed (signerTree 0) = 169776 ∧ saNeed (signerTree 1) = 148320 ∧
    saNeed (signerTree 2) = 175808 ∧ maxRoom 2 (signerTree 0) 1 = 21222 ∧
    maxRoom 2 (signerTree 1) 1 = 18540 ∧ maxRoom 2 (signerTree 2) 1 = 21976 ∧
    180224 = 169776 + 10448 ∧ 180224 = 148320 + 31904 ∧ 180224 = 175808 + 4416 := by
  decide +kernel

/-! ### Rows: entries -/

theorem row_entries :
    entryBytes (signerTree 0) = 4177920 + 303264 ∧ entryBytes (signerTree 1) = 4177920 + 623616 ∧
    entryBytes (signerTree 2) = 4177920 + 574848 := by decide +kernel

/-! ### Rows: buckets (the match bits `x` of the new depth are a parameter) -/

theorem bucket_zero : ∀ x < 21,
    bucketBytes (btWith 0 x) (signerTree 0) = 254976 + 4096 * 2 ^ x ∧
    (bucketBytes (btWith 0 x) (signerTree 0) ≤ 8499200 ↔ x ≤ 10) := by decide +kernel

theorem bucket_one : ∀ x < 21,
    bucketBytes (btWith 1 x) (signerTree 1) = 295424 + 7680 * 2 ^ x ∧
    (bucketBytes (btWith 1 x) (signerTree 1) ≤ 8499200 ↔ x ≤ 10) := by decide +kernel

theorem bucket_two : ∀ x < 21,
    bucketBytes (btWith 2 x) (signerTree 2) = 271360 + 4096 * 2 ^ x ∧
    (bucketBytes (btWith 2 x) (signerTree 2) ≤ 8499200 ↔ x ≤ 10) := by decide +kernel

/-- Slack at `x = 10` and excess at `x = 11`. -/
theorem bucket_edges :
    8499200 = (254976 + 4096 * 2 ^ 10) + 4049920 ∧ 254976 + 4096 * 2 ^ 11 = 8499200 + 144384 ∧
    8499200 = (295424 + 7680 * 2 ^ 10) + 339456 ∧ 295424 + 7680 * 2 ^ 11 = 8499200 + 7524864 ∧
    8499200 = (271360 + 4096 * 2 ^ 10) + 4033536 ∧ 271360 + 4096 * 2 ^ 11 = 8499200 + 160768 := by
  decide

/-! ### Rows: unchanged regions -/

theorem row_fixed :
    (0x1060 - 0x1000 : ℕ) = 96 ∧ (0x53380 - 0x50040 : ℕ) = 13120 ∧ 640 + 52608 = 53248 ∧
    412 * 22 * 224 = 2030336 ∧ (0xfcfb00 - 0xde0000 : ℕ) = 2030336 ∧
    2 ^ 24 - 0xfcfb00 = 197888 := by decide

/-! ### Total against `2^24` -/

theorem total_zero :
    totalNeed (signerTree 0) (btWith 0 0) = 8703088 ∧
    totalNeed (signerTree 0) (btWith 0 10) = 12893296 ∧ 12893296 + 3883920 = 2 ^ 24 := by
  decide +kernel

theorem total_one :
    totalNeed (signerTree 1) (btWith 1 0) = 9029120 ∧
    totalNeed (signerTree 1) (btWith 1 10) = 16885760 ∧ 16885760 = 2 ^ 24 + 108544 := by
  decide +kernel

theorem total_two :
    totalNeed (signerTree 2) (btWith 2 0) = 9010816 ∧
    totalNeed (signerTree 2) (btWith 2 10) = 13201024 ∧ 13201024 + 3576192 = 2 ^ 24 := by
  decide +kernel

/-- Tree 1 at `x = 9` (the new depth's match bits): the total need is `12953600`, below `2^24`. -/
theorem total_one_x9 :
    totalNeed (signerTree 1) (btWith 1 9) = 12953600 ∧ 12953600 + 3823616 = 2 ^ 24 ∧
    12953600 ≤ 2 ^ 24 := by
  decide +kernel

/-! ### Heap inputs (`TabOK.hp`, `TabOK.hpo`); not part of `totalNeed` -/

/-- Bytes of the heap inputs: `128` per tip (`TabOK.hp`: `hp + 128 * tip0 ≤ 0x110000`). -/
def heapNeed (t : Tr) : ℕ := 128 * tipTotal t

/-- Largest start `hp` of the heap-input region with `hp + 128 * tips ≤ 0x110000`. -/
def heapStartMax (t : Tr) : ℕ := 0x110000 - heapNeed t

theorem heap_need :
    tipTotal (signerTree 0) = 512 ∧ tipTotal (signerTree 1) = 992 ∧ tipTotal (signerTree 2) = 512 ∧
    heapNeed (signerTree 0) = 65536 ∧ heapNeed (signerTree 1) = 126976 ∧
    heapNeed (signerTree 2) = 65536 ∧
    heapStartMax (signerTree 0) = 0x100000 ∧ heapStartMax (signerTree 1) = 0xf1000 ∧
    heapStartMax (signerTree 2) = 0x100000 ∧
    0x1060 ≤ heapStartMax (signerTree 0) ∧ 0x1060 ≤ heapStartMax (signerTree 1) ∧
    0x1060 ≤ heapStartMax (signerTree 2) := by
  decide +kernel

/-- A heap start allowed by `TabOK` (`hpo`, `hp`) for a table with `tip0` the number of tips of `t`
is at most `heapStartMax t`, and at least `0x1060`. -/
theorem heap_start_range (T : Tab) (h : TabOK T) (t : Tr) (ht : T.tip0 = tipTotal t) :
    0x1060 ≤ T.hp ∧ T.hp ≤ heapStartMax t := by
  refine ⟨h.hpo, ?_⟩
  have := h.hp.2
  unfold heapStartMax heapNeed
  omega


/-! ### Cost rows: `Alias29.Cycles.aux` with the caps of the signer trees -/

def isJoinT : Tr → Bool
  | .tip _ => false
  | .join _ _ _ _ => true

/-- Mirror of `auxLevel`, node by node: the node at heap depth `d` carries the `z` term of its
children level, and (below the root) the terms of its own list of width `n`. -/
def auxNode (bt : ℕ → ℕ) : Tr → ℕ → ℕ
  | .tip _, _ => 0
  | .join _ n l r, d =>
    (if isJoinT l then 3 * (1 + 2 ^ bt (d + 1)) else 6) +
    (if d = 0 then 0 else
      130 * 2 * n + 110 * n + Alias29.Cycles.tail (2 * n) n + 120 + 15 + Alias29.Cycles.srt n + 28 +
        (110 * 2 + 140) * l.cap) +
    auxNode bt l (d + 1) + auxNode bt r (d + 1)

def rootKidCap : Tr → ℕ
  | .tip r => r
  | .join _ _ l _ => l.cap

/-- Mirror of `Alias29.Cycles.aux`: tip width `r`, `cap i 0` is the width of the root's child. -/
def auxNew (bt : ℕ → ℕ) (t : Tr) : ℕ :=
  1377181 + 126 + auxNode bt t 0 +
    tipTotal t * (130 * tipWidthLeft t + 4 * tipWidthLeft t +
      Alias29.Cycles.tail (tipWidthLeft t) (tipWidthLeft t) + 20 + 1 +
      Alias29.Cycles.srt (tipWidthLeft t) + 28 + 74) +
    76 * 2 * rootKidCap t + 43 * rootKidCap t + 72 + 4000000

theorem aux_old :
    Alias29.Cycles.aux 0 = 78818400 ∧ Alias29.Cycles.aux 1 = 96467182 ∧
    Alias29.Cycles.aux 2 = 94139314 := by decide +kernel

theorem aux_zero : ∀ x < 21, auxNew (btWith 0 x) (signerTree 0) = 117038233 + 384 * 2 ^ x := by
  decide +kernel

theorem aux_one : ∀ x < 21, auxNew (btWith 1 x) (signerTree 1) = 124675010 + 720 * 2 ^ x := by
  decide +kernel

theorem aux_two : ∀ x < 21, auxNew (btWith 2 x) (signerTree 2) = 123437956 + 384 * 2 ^ x := by
  decide +kernel

/-! ### Bridge for an abstract `Tab`: the entries fit the entry region -/

/-- The entry interval of node `i`. -/
def entryIv (T : Tab) (i : ℕ) : Finset ℕ := Finset.Ico (T.eb i) (T.eb i + 24 * T.room i)

theorem sum_room_le (T : Tab) (h : TabOK T) :
    ∑ i ∈ Finset.Ico 2 (2 * T.tip0), 24 * T.room i ≤ 0x58c000 - 0x190000 := by
  have hNd : ∀ i ∈ Finset.Ico 2 (2 * T.tip0), 2 ≤ i ∧ i < 2 * T.tip0 := fun i hi => by
    rw [Finset.mem_Ico] at hi
    exact hi
  have hA : ∀ i ∈ Finset.Ico 2 (2 * T.tip0), ∀ j ∈ Finset.Ico 2 (2 * T.tip0), i ≠ j →
      Disjoint (entryIv T i) (entryIv T j) := by
    intro i hi j hj hne
    rw [Finset.disjoint_left]
    intro a ha hb
    have hi' := hNd i hi
    have hj' := hNd j hj
    unfold entryIv at ha hb
    rw [Finset.mem_Ico] at ha hb
    apply hne
    have h1 : 1 ≤ i := by have := hi'.1; omega
    have h2 : i < 2 * T.tip0 := hi'.2
    have h3 : 1 ≤ j := by have := hj'.1; omega
    have h4 : j < 2 * T.tip0 := hj'.2
    exact h.sep i j a h1 h2 h3 h4 (by unfold Own; exact Or.inr ⟨hi', Or.inl ha⟩)
      (by unfold Own; exact Or.inr ⟨hj', Or.inl hb⟩)
  have hP : (↑(Finset.Ico 2 (2 * T.tip0)) : Set ℕ).PairwiseDisjoint (entryIv T) :=
    fun i hi j hj hne => hA i hi j hj hne
  have hcard : ((Finset.Ico 2 (2 * T.tip0)).biUnion (entryIv T)).card =
      ∑ i ∈ Finset.Ico 2 (2 * T.tip0), (entryIv T i).card := by
    first
      | exact Finset.card_biUnion hA
      | exact Finset.card_biUnion hP
  have hsub : (Finset.Ico 2 (2 * T.tip0)).biUnion (entryIv T) ⊆ Finset.Ico 0x190000 0x58c000 := by
    intro a ha
    rw [Finset.mem_biUnion] at ha
    obtain ⟨i, hi, hai⟩ := ha
    unfold entryIv at hai
    rw [Finset.mem_Ico] at hai ⊢
    obtain ⟨_, _, h1, h2⟩ := h.eb i (hNd i hi)
    omega
  have hle : ((Finset.Ico 2 (2 * T.tip0)).biUnion (entryIv T)).card ≤ (Finset.Ico 0x190000 0x58c000).card := by
    first
      | exact Finset.card_le_card hsub
      | exact Finset.card_le_of_subset hsub
  have hsum : ∑ i ∈ Finset.Ico 2 (2 * T.tip0), (entryIv T i).card =
      ∑ i ∈ Finset.Ico 2 (2 * T.tip0), 24 * T.room i := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    unfold entryIv
    rw [Nat.card_Ico]
    omega
  rw [hcard, hsum, Nat.card_Ico] at hle
  exact hle

#print axioms regions_disjoint
#print axioms regions_inside
#print axioms regions_sizes
#print axioms cover_aux
#print axioms work_chain
#print axioms work_cover
#print axioms row_state
#print axioms row_hl
#print axioms row_es
#print axioms row_hn
#print axioms row_sa
#print axioms row_entries
#print axioms bucket_zero
#print axioms bucket_one
#print axioms bucket_two
#print axioms bucket_edges
#print axioms row_fixed
#print axioms total_zero
#print axioms total_one
#print axioms total_two
#print axioms total_one_x9
#print axioms heap_need
#print axioms heap_start_range
#print axioms aux_old
#print axioms aux_zero
#print axioms aux_one
#print axioms aux_two
#print axioms sum_room_le

end Uniform2752.Layout
