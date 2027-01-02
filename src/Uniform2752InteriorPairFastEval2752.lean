import Uniform2752InteriorPairBridge2752
import Uniform2752InteriorJointWordTable
import Uniform2752S1bCheckFast

/-! # Fast kernel evaluator for `fastJointKernel` (`L.3.4.1`)

Eliminates the three kernel-reduction bottlenecks of `pairY fastJointKernel k q` without
embedding large generated data literals:
1. **`fastBookProfiles`**: replaces `bookProfiles b` (`2025 × 2025 × 16 × 5` ops at `b = 8`)
   by the exact 16-comparison-mask histogram factorization (`≤ 375` distinct 16-bit words),
   proved equal under `Core.masks` via `Exact.rankTable` + `Exact.wordTable`.
2. **`maskBook0/1/2/8` & `sieveCache`**: shares the `4 × 16 × 5` `MaskTab` lookup tables
   and per-load `sieveRef` table as top-level constants cached by the kernel, and skips
   `sieveTable` computation on non-first blocks (`b ≠ c.2.2 / 4`).
3. **`pairYList`**: rewrites `Finset.sum` over `cases selected k q` and `Finset.sup` in
   `previous` to pure `List` sums/folds.
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Bands.Boundary
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch
open Uniform2752InteriorBandCore
open Uniform2752InteriorBandCore.Exact
open Uniform2752InteriorBandSieveUpperRef
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

/-! ### 1. Generic deduplicated word histogram -/

def insertWord (w : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(w, 1)]
  | (k, m) :: rest => if k = w then (k, m + 1) :: rest else (k, m) :: insertWord w rest

def buildHist {α : Type} (f : α → ℕ) : List α → List (ℕ × ℕ)
  | [] => []
  | x :: xs => insertWord (f x) (buildHist f xs)

private theorem insertWord_nodup (w : ℕ) :
    ∀ {h : List (ℕ × ℕ)}, (h.map Prod.fst).Nodup → ((insertWord w h).map Prod.fst).Nodup
  | [], _ => List.nodup_singleton w
  | (k, m) :: rest, hnd => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      unfold insertWord
      split_ifs with hkw
      · simp only [List.map_cons, List.nodup_cons]
        exact hnd
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, insertWord_nodup w hnd.2⟩
        intro hmem
        have := (List.mem_map.mp hmem)
        obtain ⟨⟨k', m'⟩, hmem', rfl⟩ := this
        have hsub : ∀ {l : List (ℕ × ℕ)}, (k', m') ∈ insertWord w l →
            k' = w ∨ k' ∈ l.map Prod.fst := by
          intro l
          induction l with
          | nil =>
              intro hm; simp [insertWord] at hm; exact Or.inl hm.1
          | cons p ps ih =>
              rcases p with ⟨a, b⟩
              intro hm
              unfold insertWord at hm
              split_ifs at hm with haw
              · rcases List.mem_cons.mp hm with heq | htail
                · cases heq; exact Or.inl haw
                · exact Or.inr (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, htail, rfl⟩))
              · rcases List.mem_cons.mp hm with heq | htail
                · cases heq; exact Or.inr (List.mem_cons_self _ _)
                · rcases ih htail with rfl | hprev
                  · exact Or.inl rfl
                  · exact Or.inr (List.mem_cons_of_mem _ hprev)
        rcases hsub hmem' with rfl | hprev
        · exact hkw rfl
        · exact hnd.1 hprev

private theorem insertWord_mem_fst (w k : ℕ) :
    ∀ (h : List (ℕ × ℕ)), k ∈ (insertWord w h).map Prod.fst ↔ k = w ∨ k ∈ h.map Prod.fst
  | [] => by simp [insertWord]
  | (a, m) :: rest => by
      unfold insertWord
      split_ifs with haw
      · subst haw; simp [or_left_comm, or_comm]
      · simp only [List.map_cons, List.mem_cons, insertWord_mem_fst w k rest]
        tauto

private theorem buildHist_nodup {α : Type} (f : α → ℕ) (xs : List α) :
    ((buildHist f xs).map Prod.fst).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih => exact insertWord_nodup (f x) ih

private theorem buildHist_mem_fst {α : Type} (f : α → ℕ) (xs : List α) (k : ℕ) :
    k ∈ (buildHist f xs).map Prod.fst ↔ ∃ x ∈ xs, f x = k := by
  induction xs with
  | nil => simp [buildHist]
  | cons x xs ih =>
      simp only [buildHist, insertWord_mem_fst, ih, List.mem_cons]
      constructor
      · rintro (rfl | ⟨y, hy, rfl⟩)
        · exact ⟨x, Or.inl rfl, rfl⟩
        · exact ⟨y, Or.inr hy, rfl⟩
      · rintro ⟨y, rfl | hy, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨y, hy, rfl⟩

private theorem insertWord_count {α : Type} (f : α → ℕ) (x : α) (xs : List α) :
    ∀ {h : List (ℕ × ℕ)},
      (h.map Prod.fst).Nodup →
      (∀ y ∈ xs, f y ∈ h.map Prod.fst) →
      (∀ p ∈ h, (xs.filter (fun y => f y == p.1)).length = p.2) →
      ∀ p ∈ insertWord (f x) h, ((x :: xs).filter (fun y => f y == p.1)).length = p.2
  | [], _, hcov, _, p, hp => by
      simp only [insertWord, List.mem_singleton] at hp
      subst hp
      have hnil : xs.filter (fun y => f y == f x) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        exact absurd (hcov y hy) (by simp)
      simp [List.filter_cons, hnil]
  | (a, m) :: rest, hnd, hcov, hcnt, p, hp => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      unfold insertWord at hp
      split_ifs at hp with hax
      · rcases List.mem_cons.mp hp with rfl | htail
        · have hprev := hcnt (a, m) (List.mem_cons_self _ _)
          simp only [List.filter_cons, hax, beq_self_eq_true, ↓reduceIte, List.length_cons, hprev]
        · have hprev := hcnt p (List.mem_cons_of_mem _ htail)
          have hne : (f x == p.1) = false := by
            rw [beq_eq_false_iff_ne]
            intro heq
            rw [← hax, heq] at hnd
            exact hnd.1 (List.mem_map.mpr ⟨p, htail, rfl⟩)
          simp only [List.filter_cons, hne, Bool.false_eq_true, ↓reduceIte, hprev]
      · rcases List.mem_cons.mp hp with rfl | htail
        · have hprev := hcnt (a, m) (List.mem_cons_self _ _)
          have hne : (f x == a) = false := by
            rw [beq_eq_false_iff_ne]
            exact Ne.symm hax
          simp only [List.filter_cons, hne, Bool.false_eq_true, ↓reduceIte, hprev]
        · have hxs' : ∀ y ∈ xs.filter (fun y => !(f y == a)), f y ∈ rest.map Prod.fst := by
            intro y hy
            rw [List.mem_filter] at hy
            have hm := hcov y hy.1
            simp only [List.map_cons, List.mem_cons] at hm
            rcases hm with heq | hrest
            · simp [heq] at hy
            · exact hrest
          have hcnt' : ∀ q ∈ rest, ((xs.filter (fun y => !(f y == a))).filter (fun y => f y == q.1)).length = q.2 := by
            intro q hq
            have hqne : q.1 ≠ a := fun heq => hnd.1 (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
            have hfeq : (xs.filter (fun y => !(f y == a))).filter (fun y => f y == q.1) =
                xs.filter (fun y => f y == q.1) := by
              rw [List.filter_filter]
              apply List.filter_congr
              intro y _
              by_cases hy : f y = q.1
              · simp [hy, hqne]
              · simp [hy]
            rw [hfeq]
            exact hcnt q (List.mem_cons_of_mem _ hq)
          have hrec := insertWord_count f x (xs.filter (fun y => !(f y == a))) hnd.2 hxs' hcnt' p htail
          have hpne : p.1 ≠ a := by
            intro heq
            have hmf := (insertWord_mem_fst (f x) p.1 rest).mp (List.mem_map.mpr ⟨p, htail, rfl⟩)
            rcases hmf with h1 | h2
            · exact hax (heq.symm.trans h1).symm
            · exact hnd.1 (heq ▸ h2)
          have hfeq2 : ((x :: xs.filter (fun y => !(f y == a))).filter (fun y => f y == p.1)) =
              ((x :: xs).filter (fun y => f y == p.1)) := by
            simp only [List.filter_cons]
            have htl : (xs.filter (fun y => !(f y == a))).filter (fun y => f y == p.1) =
                xs.filter (fun y => f y == p.1) := by
              rw [List.filter_filter]
              apply List.filter_congr
              intro y _
              by_cases hy : f y = p.1
              · simp [hy, hpne]
              · simp [hy]
            rw [htl]
          rw [← hfeq2]
          exact hrec

private theorem buildHist_count {α : Type} (f : α → ℕ) (xs : List α) :
    ∀ p ∈ buildHist f xs, (xs.filter (fun y => f y == p.1)).length = p.2 := by
  induction xs with
  | nil => intro p hp; simp [buildHist] at hp
  | cons x xs ih =>
      exact insertWord_count f x xs (buildHist_nodup f xs)
        (fun y hy => (buildHist_mem_fst f xs (f y)).mpr ⟨y, hy, rfl⟩) ih

private theorem perm_filter_partition {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p ++ xs.filter (fun x => !p x)).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl []
  | cons x xs ih =>
      cases hpx : p x
      · simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        exact (List.perm_middle).trans (List.Perm.cons x ih)
      · simp only [List.filter_cons, hpx, ↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
        exact List.Perm.cons x ih

private theorem perm_flatMap_filter {α : Type} (f : α → ℕ) :
    ∀ (ks : List ℕ) (xs : List α),
      ks.Nodup → (∀ x ∈ xs, f x ∈ ks) →
      (ks.flatMap fun k => xs.filter (fun x => f x == k)).Perm xs
  | [], xs, _, hcov => by
      cases xs with
      | nil => exact List.Perm.refl []
      | cons x _ => exact absurd (hcov x (List.mem_cons_self _ _)) (by simp)
  | k :: ks, xs, hnd, hcov => by
      simp only [List.nodup_cons] at hnd
      rw [List.flatMap_cons]
      have hrest : ∀ x ∈ xs.filter (fun x => !(f x == k)), f x ∈ ks := by
        intro x hx
        rw [List.mem_filter] at hx
        rcases List.mem_cons.mp (hcov x hx.1) with heq | hmem
        · simp [heq] at hx
        · exact hmem
      have hsub : (ks.flatMap fun k' => xs.filter (fun x => f x == k')) =
          (ks.flatMap fun k' => (xs.filter (fun x => !(f x == k))).filter (fun x => f x == k')) := by
        apply List.flatMap_congr
        intro k' hk'
        have hne : k' ≠ k := fun heq => hnd.1 (heq ▸ hk')
        rw [List.filter_filter]
        apply List.filter_congr
        intro x _
        by_cases hx : f x = k'
        · simp [hx, hne]
        · simp [hx]
      rw [hsub]
      exact (List.Perm.append_left _ (perm_flatMap_filter f ks _ hnd.2 hrest)).trans
        (perm_filter_partition (fun x => f x == k) xs)

/-! ### 2. 16-comparison-mask factorization of `rankToken` and `bookProfiles` -/

private theorem fourBit' : ∀ (a b c d : Bool) (j : Fin 4),
    (four a b c d).val.testBit j.val =
      (if j.val = 0 then a else if j.val = 1 then b else if j.val = 2 then c else d) := by
  decide +kernel

def cmpMask (wa wy : ℕ) : Fin 16 :=
  four (decide (digit wy 0 < digit wa 0))
       (decide (digit wy 1 < digit wa 1))
       (decide (digit wy 2 < digit wa 2))
       (decide (digit wy 3 < digit wa 3))

def unresolvedOfMask (c : Fin 16) (r : ℕ) (u : Fin 16) (j : ℕ) : Bool :=
  !live r u j || (!u.val.testBit j && c.val.testBit j)

def rankAtomOfMask (c : Fin 16) (r : ℕ) (u : Fin 16) : Atom :=
  let f := unresolvedOfMask c r u
  (four (f 0) (f 1) (f 2) (f 3), (live r u 4).toNat, 1)

private theorem unresolved_eq_ofMask (b : ℕ) (a y : Fin (radix b)) (r : ℕ) (u : Fin 16)
    (j : ℕ) (hj : j < 4) :
    unresolved b a y r u j =
      unresolvedOfMask (cmpMask (word (lookup b) a.val) (word (lookup b) y.val)) r u j := by
  unfold unresolved unresolvedOfMask digitAt cmpMask
  have hmod : (4 * b + j) % 4 = j := by omega
  rw [hmod]
  have hbit := fourBit'
    (decide (digit (word (lookup b) y.val) 0 < digit (word (lookup b) a.val) 0))
    (decide (digit (word (lookup b) y.val) 1 < digit (word (lookup b) a.val) 1))
    (decide (digit (word (lookup b) y.val) 2 < digit (word (lookup b) a.val) 2))
    (decide (digit (word (lookup b) y.val) 3 < digit (word (lookup b) a.val) 3))
    ⟨j, hj⟩
  dsimp only [] at hbit
  rw [hbit]
  interval_cases j <;> rfl

theorem rankAtom_eq_ofMask (b : ℕ) (a y : Fin (radix b)) (r : ℕ) (u : Fin 16) :
    rankAtom b a y r u =
      rankAtomOfMask (cmpMask (word (lookup b) a.val) (word (lookup b) y.val)) r u := by
  unfold rankAtom rankAtomOfMask
  simp only [unresolved_eq_ofMask b a y r u 0 (by decide),
    unresolved_eq_ofMask b a y r u 1 (by decide),
    unresolved_eq_ofMask b a y r u 2 (by decide),
    unresolved_eq_ofMask b a y r u 3 (by decide)]

def atomPair (c : Fin 16) (r i : ℕ) : ℕ × ℕ :=
  pairAt ((List.finRange 16).map (rankAtomOfMask c r)) i

def wordHist (b : ℕ) : List (ℕ × ℕ) :=
  buildHist (fun y : Fin (radix b) => word (lookup b) y.val) (List.finRange (radix b))

def cmpCounts (hist : List (ℕ × ℕ)) (wa : ℕ) : List ℕ :=
  (List.finRange 16).map fun c =>
    hist.foldl (fun s p => if cmpMask wa p.1 = c then s + p.2 else s) 0

def pairFromCounts (cnts : List ℕ) (r i : ℕ) : ℕ × ℕ :=
  (List.finRange 16).foldl (fun acc c =>
    let cnt := cnts.getD c.val 0
    let ap := atomPair c r i
    (acc.1 + cnt * ap.1, acc.2 + cnt * ap.2)) (0, 0)

def fastProfileFromCounts (cnts : List ℕ) (w i : ℕ) : Profile :=
  ((List.range 5).map fun r => pairFromCounts cnts r i, w)

def fastBookProfiles (b : ℕ) : Profiles :=
  let hist := wordHist b
  let pre := hist.map fun wm => (cmpCounts hist wm.1, wm.2)
  (List.range 16).map fun i => pre.map fun cm => fastProfileFromCounts cm.1 cm.2 i

private theorem mass_append (xs ys : List (Fin 16 × ℕ)) (d i : ℕ) :
    mass (xs ++ ys) d i = mass xs d i + mass ys d i := by
  simp [mass, List.map_append, List.sum_append]

private theorem mass_perm {xs ys : List (Fin 16 × ℕ)} (h : xs.Perm ys) (d i : ℕ) :
    mass xs d i = mass ys d i := by
  unfold mass
  exact (h.map _).sum_eq

private theorem pairAt_append (xs ys : List Atom) (i : ℕ) :
    pairAt (xs ++ ys) i = ((pairAt xs i).1 + (pairAt ys i).1, (pairAt xs i).2 + (pairAt ys i).2) := by
  simp [pairAt, counts, List.map_append, mass_append]

private theorem pairAt_perm {xs ys : List Atom} (h : xs.Perm ys) (i : ℕ) :
    pairAt xs i = pairAt ys i := by
  unfold pairAt counts
  rw [mass_perm (h.map _), mass_perm (h.map _)]

private theorem pairAt_flatMap_const {α : Type} (l : List α) (f : α → List Atom)
    (v : ℕ × ℕ) (i : ℕ) (h : ∀ x ∈ l, pairAt (f x) i = v) :
    pairAt (l.flatMap f) i = (l.length * v.1, l.length * v.2) := by
  induction l with
  | nil => simp [pairAt, counts, mass]
  | cons x xs ih =>
      rw [List.flatMap_cons, pairAt_append, h x (List.mem_cons_self _ _),
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
      simp [Nat.succ_mul, Nat.add_comm]

private theorem foldl_add_mul_pair {α : Type} (l : List α) (f : α → ℕ × ℕ) (init : ℕ × ℕ) :
    l.foldl (fun acc x => (acc.1 + (f x).1, acc.2 + (f x).2)) init =
      (init.1 + (l.map fun x => (f x).1).sum, init.2 + (l.map fun x => (f x).2).sum) := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
      rw [List.foldl_cons, ih, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      ext <;> dsimp only [] <;> omega

private theorem foldl_sum_if {α : Type} (l : List α) (p : α → Bool) (w : α → ℕ) (init : ℕ) :
    l.foldl (fun s x => if p x then s + w x else s) init =
      init + ((l.filter p).map w).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
      cases hpx : p x
      · simp [List.foldl_cons, List.filter_cons, hpx, ih]
      · simp only [List.foldl_cons, List.filter_cons, hpx, ↓reduceIte, List.map_cons, List.sum_cons, ih]
        omega

private theorem pairFromCounts_eq_pairAt (b : ℕ) (a : Fin (radix b)) (r i : ℕ) :
    pairFromCounts (cmpCounts (wordHist b) (word (lookup b) a.val)) r i =
      pairAt (rankToken b a r) i := by
  let wa := word (lookup b) a.val
  let hist := wordHist b
  let allY := List.finRange (radix b)
  have hpermY : (hist.flatMap fun wm => allY.filter (fun y => word (lookup b) y.val == wm.1)).Perm allY := by
    have hp := perm_flatMap_filter (fun y : Fin (radix b) => word (lookup b) y.val)
      (hist.map Prod.fst) allY (buildHist_nodup _ _)
      (fun y hy => (buildHist_mem_fst _ _ _).mpr ⟨y, hy, rfl⟩)
    rwa [List.flatMap_map] at hp
  have hpermC : ((List.finRange 16).flatMap fun c : Fin 16 =>
      allY.filter (fun y => cmpMask wa (word (lookup b) y.val) == c)).Perm allY := by
    have hp := perm_flatMap_filter (fun y : Fin (radix b) => (cmpMask wa (word (lookup b) y.val)).val)
      ((List.finRange 16).map Fin.val) allY
      (by rw [List.map_val_finRange]; exact List.nodup_range)
      (fun y _ => by rw [List.map_val_finRange]; exact List.mem_range.mpr (cmpMask wa _).isLt)
    rw [List.flatMap_map] at hp
    have hcongr : ((List.finRange 16).flatMap fun c : Fin 16 =>
        allY.filter (fun y => (cmpMask wa (word (lookup b) y.val)).val == c.val)) =
      ((List.finRange 16).flatMap fun c : Fin 16 =>
        allY.filter (fun y => cmpMask wa (word (lookup b) y.val) == c)) := by
      apply List.flatMap_congr
      intro c _
      apply List.filter_congr
      intro y _
      simp [Fin.ext_iff]
    rwa [← hcongr]
  have hcnt_eq : ∀ c : Fin 16,
      (cmpCounts hist wa).getD c.val 0 =
        (allY.filter (fun y => cmpMask wa (word (lookup b) y.val) == c)).length := by
    intro c
    have hlt : c.val < (cmpCounts hist wa).length := by simp [cmpCounts]
    rw [List.getD_eq_getElem _ _ hlt]
    simp only [cmpCounts, List.getElem_map, List.getElem_finRange]
    have hfold : hist.foldl (fun s p => if cmpMask wa p.1 = c then s + p.2 else s) 0 =
        ((hist.filter (fun p => decide (cmpMask wa p.1 = c))).map Prod.snd).sum := by
      simpa using foldl_sum_if hist (fun p => decide (cmpMask wa p.1 = c)) Prod.snd 0
    rw [hfold]
    have hpf := hpermY.filter (fun y => cmpMask wa (word (lookup b) y.val) == c)
    rw [← hpf.length_eq, List.filter_flatMap, List.length_flatMap]
    have hstep : (hist.map fun wm =>
        ((allY.filter (fun y => word (lookup b) y.val == wm.1)).filter
          (fun y => cmpMask wa (word (lookup b) y.val) == c)).length).sum =
        ((hist.filter (fun p => decide (cmpMask wa p.1 = c))).map Prod.snd).sum := by
      have hterm : ∀ wm ∈ hist,
          ((allY.filter (fun y => word (lookup b) y.val == wm.1)).filter
            (fun y => cmpMask wa (word (lookup b) y.val) == c)).length =
          if decide (cmpMask wa wm.1 = c) then wm.2 else 0 := by
        intro wm hwm
        have hlen := buildHist_count (fun y : Fin (radix b) => word (lookup b) y.val) allY wm hwm
        by_cases hmc : cmpMask wa wm.1 = c
        · simp only [hmc, decide_true, ↓reduceIte]
          have hfeq : (allY.filter (fun y => word (lookup b) y.val == wm.1)).filter
              (fun y => cmpMask wa (word (lookup b) y.val) == c) =
              allY.filter (fun y => word (lookup b) y.val == wm.1) := by
            rw [List.filter_eq_self]
            intro y hy
            rw [List.mem_filter] at hy
            have heq : word (lookup b) y.val = wm.1 := beq_iff_eq.mp hy.2
            simp [heq, hmc]
          rw [hfeq, hlen]
        · simp only [hmc, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro y hy
          rw [List.mem_filter] at hy
          have heq : word (lookup b) y.val = wm.1 := beq_iff_eq.mp hy.2
          simp [heq, hmc]
      have hmap : hist.map (fun wm =>
          ((allY.filter (fun y => word (lookup b) y.val == wm.1)).filter
            (fun y => cmpMask wa (word (lookup b) y.val) == c)).length) =
          hist.map (fun wm => if decide (cmpMask wa wm.1 = c) then wm.2 else 0) :=
        List.map_congr_left hterm
      rw [hmap]
      clear hterm hmap hpf
      induction hist with
      | nil => simp
      | cons wm rest ih =>
          cases hdec : decide (cmpMask wa wm.1 = c)
          · simp [List.filter_cons, hdec, ih]
          · simp [List.filter_cons, hdec, ih]
    exact hstep.symm
  -- Rewrite RHS `rankToken b a r` via `hpermC`
  unfold rankToken
  rw [← pairAt_perm (hpermC.flatMap _) i]
  rw [List.flatMap_flatMap]
  have hrhs : ∀ (cs : List (Fin 16)),
      pairAt (cs.flatMap fun c =>
        (allY.filter (fun y => cmpMask wa (word (lookup b) y.val) == c)).flatMap fun y =>
          (List.finRange 16).map (rankAtom b a y r)) i =
      ((cs.map fun c => (allY.filter (fun y => cmpMask wa (word (lookup b) y.val) == c)).length * (atomPair c r i).1).sum,
       (cs.map fun c => (allY.filter (fun y => cmpMask wa (word (lookup b) y.val) == c)).length * (atomPair c r i).2).sum) := by
    intro cs
    induction cs with
    | nil => simp [pairAt, counts, mass]
    | cons c cs ih =>
        rw [List.flatMap_cons, pairAt_append, ih]
        have hconst : pairAt ((allY.filter (fun y => cmpMask wa (word (lookup b) y.val) == c)).flatMap
            fun y => (List.finRange 16).map (rankAtom b a y r)) i =
            ((allY.filter (fun y => cmpMask wa (word (lookup b) y.val) == c)).length * (atomPair c r i).1,
             (allY.filter (fun y => cmpMask wa (word (lookup b) y.val) == c)).length * (atomPair c r i).2) := by
          apply pairAt_flatMap_const
          intro y hy
          rw [List.mem_filter] at hy
          have hmc : cmpMask wa (word (lookup b) y.val) = c := beq_iff_eq.mp hy.2
          unfold atomPair
          congr 1
          apply List.map_congr_left
          intro u _
          rw [rankAtom_eq_ofMask, hmc]
        rw [hconst]
        simp [List.map_cons, List.sum_cons]
  rw [hrhs (List.finRange 16)]
  unfold pairFromCounts
  rw [foldl_add_mul_pair (List.finRange 16) (fun c =>
    ((cmpCounts hist wa).getD c.val 0 * (atomPair c r i).1,
     (cmpCounts hist wa).getD c.val 0 * (atomPair c r i).2)) (0, 0)]
  simp only [Nat.zero_add]
  ext
  · dsimp only []; congr 1; apply List.map_congr_left; intro c _; rw [hcnt_eq c]
  · dsimp only []; congr 1; apply List.map_congr_left; intro c _; rw [hcnt_eq c]

private theorem rankToken_congr (b : ℕ) (a₁ a₂ : Fin (radix b))
    (h : word (lookup b) a₁.val = word (lookup b) a₂.val) (r : ℕ) :
    rankToken b a₁ r = rankToken b a₂ r := by
  unfold rankToken
  apply List.flatMap_congr
  intro y _
  apply List.map_congr_left
  intro u _
  rw [rankAtom_eq_ofMask, rankAtom_eq_ofMask, h]

private theorem mass_emit_append (B : ℕ) (xs ys : List Atom) (d i : ℕ) :
    mass (emit B (xs ++ ys)) d i = mass (emit B xs) d i + mass (emit B ys) d i := by
  simp [emit, List.map_append, mass_append]

private theorem mass_emit_flatMap_const {α : Type} (B : ℕ) (l : List α)
    (f : α → List Atom) (v : ℕ) (d i : ℕ) (h : ∀ x ∈ l, mass (emit B (f x)) d i = v) :
    mass (emit B (l.flatMap f)) d i = l.length * v := by
  induction l with
  | nil => simp [emit, mass]
  | cons x xs ih =>
      rw [List.flatMap_cons, mass_emit_append, h x (List.mem_cons_self _ _),
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
      simp [Nat.succ_mul, Nat.add_comm]

theorem masks_bookProfiles_eq (b : ℕ) (K : Consts) (M : MaskIn)
    (hn : M.n = radix b) (hk : 0 < M.k) (hs : 0 < size K M)
    (ha : 0 < M.after) (hf : M.force ≤ 4) :
    masks K (bookProfiles b) M = masks K (fastBookProfiles b) M := by
  unfold bookProfiles
  rw [rankTable b K M hn hk hs ha hf]
  let hist := wordHist b
  let allA := List.finRange (radix b)
  let ids : ℕ → List (ℕ × ℕ) := fun _ => hist
  let prof : ℕ → (ℕ × ℕ) → Profile := fun i wm =>
    fastProfileFromCounts (cmpCounts hist wm.1) wm.2 i
  have hfast : fastBookProfiles b = groups ids prof := by
    unfold fastBookProfiles groups ids prof
    apply List.map_congr_left
    intro i _
    simp [List.map_map, Function.comp_def]
  rw [hfast]
  have hpermA : (hist.flatMap fun wm => allA.filter (fun a => word (lookup b) a.val == wm.1)).Perm allA := by
    have hp := perm_flatMap_filter (fun a : Fin (radix b) => word (lookup b) a.val)
      (hist.map Prod.fst) allA (buildHist_nodup _ _)
      (fun a ha => (buildHist_mem_fst _ _ _).mpr ⟨a, ha, rfl⟩)
    rwa [List.flatMap_map] at hp
  have hwit : ∀ wm ∈ hist, ∃ a : Fin (radix b), word (lookup b) a.val = wm.1 := by
    intro wm hwm
    have := (buildHist_mem_fst (fun a : Fin (radix b) => word (lookup b) a.val) allA wm.1).mp
      (List.mem_map.mpr ⟨wm, hwm, rfl⟩)
    obtain ⟨a, _, ha⟩ := this
    exact ⟨a, ha⟩
  have hprof_eq : ∀ (i : ℕ) (wm : ℕ × ℕ) (a : Fin (radix b)),
      word (lookup b) a.val = wm.1 →
      prof i wm = profile (rankToken b a) wm.2 i := by
    intro i wm a ha
    unfold prof fastProfileFromCounts profile
    congr 1
    apply List.map_congr_left
    intro r _
    rw [← ha, pairFromCounts_eq_pairAt]
  have hrt := rankTokens b M hn
  symm
  refine wordTable K M ids prof
    (fun c m => allA.flatMap (fun a => block M (rankToken b a) 1 c m))
    (fun _ c m wm => (allA.filter (fun a => word (lookup b) a.val == wm.1)).flatMap
      (fun a => block M (rankToken b a) 1 c m)) ?_
  refine ⟨by rw [hn]; exact (limits b).1, hk, hs, ha, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _ wm hwm
    have hlen := buildHist_count (fun a : Fin (radix b) => word (lookup b) a.val) allA wm hwm
    change wm.2 ≤ M.n
    rw [← hlen, hn]
    exact (List.length_filter_le _ _).trans (by simp [allA])
  · intro i _ wm hwm _
    obtain ⟨a, ha⟩ := hwit wm hwm
    rw [hprof_eq i wm a ha]
    exact (profileSize (rankToken b a) wm.2 i M.force hf
      (hrt.binary a (List.mem_finRange a) M.force hf)).trans
      (hrt.capacity a (List.mem_finRange a) M.force hf)
  · intro c _ m _
    have hsum : ∀ (l : List (Fin (radix b))),
        weight (l.flatMap (fun a => block M (rankToken b a) 1 c m)) ≤
          l.length * (16 * M.n) ^ (c + m + forced M) * 4 ^ m := by
      intro l
      induction l with
      | nil => simp [weight]
      | cons a l ih =>
          have hadd : ∀ xs ys : List Atom, weight (xs ++ ys) = weight xs + weight ys := by
            intro xs ys; simp [weight]
          rw [List.flatMap_cons, hadd, List.length_cons, Nat.succ_mul, Nat.add_mul]
          rw [Nat.add_comm]
          apply Nat.add_le_add ih
          have hbw := blockWeight M (rankToken b a) 1 c m
            (fun r hr => hrt.capacity a (List.mem_finRange a) r (by omega))
          simpa using hbw
    have hle := hsum allA
    simpa [allA, hn, volume] using hle
  · intro c _ m _ i _
    have := hpermA.flatMap (fun a => block M (rankToken b a) 1 c m)
    rwa [List.flatMap_flatMap] at this
  · intro c _ m _ i hi wm hwm
    obtain ⟨a0, ha0⟩ := hwit wm hwm
    have hlen := buildHist_count (fun a : Fin (radix b) => word (lookup b) a.val) allA wm hwm
    have hconst : ∀ a ∈ allA.filter (fun a => word (lookup b) a.val == wm.1),
        mass (emit (2 ^ stride K M) (block M (rankToken b a) 1 c m)) 0 i =
          seed K M (profile (rankToken b a0) 1 i) *
            factor K M (profile (rankToken b a0) 1 i) 0 ^ c *
            arrival K M (profile (rankToken b a0) 1 i) ^ m := by
      intro a ha
      rw [List.mem_filter] at ha
      have heq : word (lookup b) a.val = word (lookup b) a0.val :=
        (beq_iff_eq.mp ha.2).trans ha0.symm
      have htk : rankToken b a = rankToken b a0 := funext (rankToken_congr b a a0 heq)
      rw [htk]
      exact blockEval K M (rankToken b a0) (profile (rankToken b a0) 1 i) i 1 c m hi rfl
        (fun r hr => profileFactor K M (rankToken b a0) 1 i r (by omega)
          (hrt.binary a0 (List.mem_finRange a0) r (by omega)))
    rw [mass_emit_flatMap_const (2 ^ stride K M) _ _ _ 0 i hconst, hlen, hprof_eq i wm a0 ha0]
    simp only [seed, factor, arrival, profile, Nat.one_mul, Nat.mul_assoc]

/-! ### 3. Shared top-level `MaskTab` and per-load `sieveCache` tables -/

def profFast0 : Profiles := fastBookProfiles 0
def profFast1 : Profiles := fastBookProfiles 1
def profFast2 : Profiles := fastBookProfiles 2
def profFast8 : Profiles := fastBookProfiles 8

def maskBook0 : List (List MaskTab) :=
  (List.range 16).map fun sup => (List.range 5).map fun d =>
    (masks coreK profFast0 (buildMaskIn 0 sup d)).getD []

def maskBook1 : List (List MaskTab) :=
  (List.range 16).map fun sup => (List.range 5).map fun d =>
    (masks coreK profFast1 (buildMaskIn 1 sup d)).getD []

def maskBook2 : List (List MaskTab) :=
  (List.range 16).map fun sup => (List.range 5).map fun d =>
    (masks coreK profFast2 (buildMaskIn 2 sup d)).getD []

def maskBook8 : List (List MaskTab) :=
  (List.range 16).map fun sup => (List.range 5).map fun d =>
    (masks coreK profFast8 (buildMaskIn 8 sup d)).getD []

def lookupMaskTab (b sup d : ℕ) : MaskTab :=
  if sup < 16 ∧ d < 5 then
    let tbl :=
      if b = 0 then maskBook0
      else if b = 1 then maskBook1
      else if b < 8 then maskBook2
      else maskBook8
    (tbl.getD sup []).getD d []
  else
    (masks coreK (bookProfiles (bookOf b)) (buildMaskIn b sup d)).getD []

private theorem buildMaskIn_bookOf (b sup d : ℕ) :
    buildMaskIn b sup d = buildMaskIn (bookOf b) sup d := by
  unfold buildMaskIn bookOf bookK bookAfter Boundary.centers
  by_cases h0 : b = 0
  · subst h0; rfl
  · by_cases h1 : b = 1
    · subst h1; rfl
    · by_cases h8 : b < 8 <;> simp [h0, h1, h8]

theorem lookupMaskTab_eq (b sup d : ℕ) :
    lookupMaskTab b sup d = (masks coreK (bookProfiles (bookOf b)) (buildMaskIn b sup d)).getD [] := by
  unfold lookupMaskTab
  by_cases hsd : sup < 16 ∧ d < 5
  · simp only [hsd, ↓reduceIte]
    have hsup : sup < 16 := hsd.1
    have hd : d < 5 := hsd.2
    have hcore : ∀ b₀ : ℕ, (masks coreK (bookProfiles b₀) (buildMaskIn b₀ sup d)).getD [] =
        (masks coreK (fastBookProfiles b₀) (buildMaskIn b₀ sup d)).getD [] := by
      intro b₀
      rw [masks_bookProfiles_eq b₀ coreK (buildMaskIn b₀ sup d)]
      · exact bookOf_radix_eq b₀
      · unfold buildMaskIn bookK Boundary.centers
        cases b₀ with
        | zero => decide
        | succ n => cases n <;> decide
      · unfold size buildMaskIn coreK; split_ifs <;> decide
      · unfold buildMaskIn bookAfter; split_ifs <;> decide
      · unfold buildMaskIn; omega
    have hget : ∀ (tbl : List (List MaskTab)) (P : Profiles) (b₀ : ℕ),
        tbl = ((List.range 16).map fun s => (List.range 5).map fun d' =>
          (masks coreK P (buildMaskIn b₀ s d')).getD []) →
        (tbl.getD sup []).getD d [] = (masks coreK P (buildMaskIn b₀ sup d)).getD [] := by
      intro tbl P b₀ htbl
      subst htbl
      rw [List.getD_eq_getElem _ _ (by simp [hsup]), List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ (by simp [hd]), List.getElem_map, List.getElem_range]
    rw [buildMaskIn_bookOf b sup d]
    by_cases h0 : b = 0
    · simp only [h0, ↓reduceIte, bookOf]
      rw [hget maskBook0 profFast0 0 rfl, hcore 0]; rfl
    · by_cases h1 : b = 1
      · simp only [h0, h1, ↓reduceIte, bookOf]
        rw [hget maskBook1 profFast1 1 rfl, hcore 1]; rfl
      · by_cases h8 : b < 8
        · simp only [h0, h1, h8, ↓reduceIte, bookOf]
          rw [hget maskBook2 profFast2 2 rfl, hcore 2]; rfl
        · simp only [h0, h1, h8, ↓reduceIte, bookOf]
          rw [hget maskBook8 profFast8 8 rfl, hcore 8]; rfl
  · simp only [hsd, ↓reduceIte]

def buildMatInCached (k : Fin 3) (c : Case) (prev : ℕ)
    (R : Uniform2752InteriorBandRates.Rates) (b f force free : ℕ) :
    Uniform2752InteriorBandMatrix.MatIn :=
  let sites := blockSites R b f
  let slots := blockSlots R b f
  let sup := supportBits sites
  let hi := exitCap k c b
  let lo := if prev = 0 then 0 else exitCap k (c.1, prev, c.2.2) b
  let mkTab := fun d => lookupMaskTab b sup d
  let tabs := if force ≠ 0 then
    (List.range 5).map fun d => if d = force then mkTab force else []
  else
    mkTab 0 :: (List.range 4).map fun i => if sites.getD i 0 ≠ 0 then mkTab (i + 1) else []
  let core := (Uniform2752InteriorBandCore.core coreK
    ⟨bookK b, bookAfter b, sites, force, hi, lo, tabs⟩).getD []
  let tail := Uniform2752InteriorBandCore.tail coreK (buildTailIn k c prev R b f force)
  { k := bookK b
    l := bookL b
    book0 := decide (b = 0)
    sites := sites
    slots := slots
    rel := min 4 (max (-1) ((c.2.2 : Int) - 4 * (b : Int)))
    last := decide (9 ≤ b)
    free := free
    core := core
    tail := tail }

theorem buildMatInCached_eq (k : Fin 3) (c : Case) (prev : ℕ)
    (R : Uniform2752InteriorBandRates.Rates) (b f force free : ℕ) :
    buildMatInCached k c prev R b f force free = buildMatIn k c prev R b f force free := by
  unfold buildMatInCached buildMatIn buildCoreIn buildMaskTabs
  simp only [lookupMaskTab_eq]

def sieveCache (q : ℕ) : List (List (List ℕ)) :=
  (List.range (2 * q + 5)).map fun r => sieveRef q r (Wave.Books.capsOf q)

noncomputable def sieveCacheFast (q : ℕ) : List (List (List ℕ)) :=
  let caps := capsOf q (Wave.Books.capsOf q)
  let tab := Uniform2752RetainedFrontUniversalMenus.menuTableOf caps
    Uniform2752RetainedFrontUniversalMenus.univMenuAll
  (List.range (2 * q + 5)).map fun r =>
    let W := _root_.Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Fast.CheckFrontFast.finalArrQ q r caps
    let em := _root_.Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.CheckFront.extraMatQ q r tab
    (List.range 3).map fun first => (List.range 7).map fun z =>
      ((List.range (Uniform2752InteriorBandSieveRef.CUT + 1)).map fun h =>
        _root_.Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Fast.CheckFrontFast.mainSuffixArr W first z h +
        _root_.Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.CheckFront.extraSuffixAtQ em first z h).foldl max 0

theorem sieveCacheFast_eq (q : ℕ) : sieveCacheFast q = sieveCache q := by
  unfold sieveCacheFast sieveCache sieveRef
  dsimp only
  apply List.map_congr_left
  intro r _
  dsimp only
  apply List.map_congr_left
  intro first _
  apply List.map_congr_left
  intro z hz
  have hz7 : z < 7 := List.mem_range.mp hz
  refine congrArg (List.foldl max 0) ?_
  apply List.map_congr_left
  intro h hh
  have hh8 : h < 8 := by
    have := List.mem_range.mp hh
    unfold Uniform2752InteriorBandSieveRef.CUT at this
    omega
  exact (_root_.Short2755.Primary.RootGame.Alias29.Reentry.LargePort.S1b.Fast.CheckFrontFast.suffix_HRef_fast
    q r first z h (capsOf q (Wave.Books.capsOf q)) (Wave.Books.capsOf q) rfl hz7 hh8).symm

def coverCache (q : ℕ) : List ℕ :=
  Short2755.Primary.RootGame.Alias29.Contacts.Wave.coverage q
    Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic.cap28
    (Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.uOf q)
    (Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.dOf q)

def bandRatesCached (coverTab : List ℕ) (k : Fin 3) (q : ℕ) (c : Case) :
    Uniform2752InteriorBandRates.Rates :=
  Uniform2752InteriorBandRates.rates {} Uniform2752InteriorBandTariffCheck.PK
    { u := 16 * 2 ^ k.val
      q := q
      e := c.2.1
      j := c.2.2
      triple := c.1
      direct := Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct.Frame.allowances c.1
      cover := coverTab
      tariffOf := Uniform2752InteriorBandTariff.tariff Uniform2752InteriorBandTariffCheck.TK q
      tables := transportTabs }

def upperRefCached (sieveTab : List (List (List ℕ))) (q r first : ℕ) (triple : Bool)
    (K : ℕ → ℕ) : List ℕ :=
  if triple then
    let x := ceildiv (r * (r - 1) * (r - 2) * SCALE) (B ^ 3)
    [0, if first = 0 then x else 0, x * (2 - first)]
  else
    let tbl := if h : r < sieveTab.length then sieveTab[r] else sieveRef q r K
    tbl.getD (min first 2) []

theorem upperRefCached_eq (q r first : ℕ) (triple : Bool) :
    upperRefCached (sieveCache q) q r first triple (Wave.Books.capsOf q) =
      upperRef q r first triple (Wave.Books.capsOf q) := by
  unfold upperRefCached upperRef
  split_ifs with ht hr
  · rfl
  · rfl
  · simp only [sieveCache, List.getElem_map, List.getElem_range]
  · rfl

def sieveTableCached (sieveTab : List (List (List ℕ))) (q b : ℕ) (m : Dated.Menu) : List (List ℕ) :=
  let rows := Uniform2752InteriorBandFirstTerms.keysFor m.front m.cap (before b) fun r =>
    upperRefCached sieveTab q r m.first m.triple m.K
  (Uniform2752InteriorBandFirstTerms.firstTerms rows m.front m.cap (centers b) (before b)).getD []

def fastJointDataOfRates (sieveTab : List (List (List ℕ)))
    (k : Fin 3) (q : ℕ) (c : Case) (prev : ℕ)
    (R : Uniform2752InteriorBandRates.Rates) : Dated.Data :=
  let menu : ℕ → Dated.Menu := fun f =>
    let p := R.front.getD f (0, 0)
    { front := ⟨p.1, p.2⟩
      cap := exitCap k c (c.2.2 / 4)
      first := 6 - k.val - c.2.2
      triple := c.1
      K := Wave.Books.capsOf q }
  { den := foldDen
    T0 := StrictTerminal.fastTerminalVec (max 1 (R.guard.getD 0 1))
    T4 := StrictTerminal.fastTerminalVec (max 1 (R.guard.getD 1 1))
    flags := fun b => (labels b).map fun f =>
      let sites := blockSites R b f
      { f := f
        plain := buildMatInCached k c prev R b f 0 0
        free := fun l => buildMatInCached k c prev R b f 0 (2 ^ l)
        forced := fun l =>
          if sites.getD l 0 ≠ 0 then some (buildMatInCached k c prev R b f (l + 1) 0) else none
        mix := if b = c.2.2 / 4 then sieveTableCached sieveTab q (c.2.2 / 4) (menu f) else [] } }

def fastJointKernelOfRates (sieveTab : List (List (List ℕ)))
    (k : Fin 3) (q : ℕ) (c : Case) (prev : ℕ)
    (R : Uniform2752InteriorBandRates.Rates) : ℕ :=
  match R with
  | ⟨slots, arrivals, front, guard⟩ =>
    let R' : Uniform2752InteriorBandRates.Rates := ⟨slots, arrivals, front, guard⟩
    ((Dated.inputs k q c (fastJointDataOfRates sieveTab k q c prev R')).roundedValue).getD 0

def fastJointKernelCached (sieveTab : List (List (List ℕ))) (coverTab : List ℕ) : Kernel :=
  fun k q c prev =>
    fastJointKernelOfRates sieveTab k q c prev (bandRatesCached coverTab k q c)

theorem fastJointKernelCached_eq (k : Fin 3) (q : ℕ) (c : Case) (prev : ℕ) :
    fastJointKernelCached (sieveCacheFast q) (coverCache q) k q c prev = fastJointKernel k q c prev := by
  rw [sieveCacheFast_eq]
  unfold fastJointKernelCached fastJointKernelOfRates fastJointKernel
  have hR : bandRatesCached (coverCache q) k q c = bandRates k q c := rfl
  rw [hR]
  cases hmk : bandRates k q c with
  | mk slots arrivals front guard =>
    dsimp only
    unfold Dated.inputs
    have hblk : ∀ b : ℕ,
        Dated.block c (fastJointDataOfRates (sieveCache q) k q c prev ⟨slots, arrivals, front, guard⟩) b =
          Dated.block c (fastJointData k q c prev) b := by
      intro b
      unfold Dated.block fastJointDataOfRates fastJointData Dated.fill jointLedgers
      rw [hmk]
      simp only [List.map_map]
      congr 1
      apply List.map_congr_left
      intro f _
      unfold Dated.flagSrc Dated.emit
      simp only [Function.comp_apply, buildMatInCached_eq]
      congr 1
      by_cases hb : b = c.2.2 / 4
      · simp only [hb, ↓reduceIte]
        unfold sieveTableCached Dated.sieveTable Dated.menuRows
        simp only [upperRefCached_eq]
      · simp [hb]
    have hblks : ((List.range 11).reverse.map
        (Dated.block c (fastJointDataOfRates (sieveCache q) k q c prev ⟨slots, arrivals, front, guard⟩))) =
        ((List.range 11).reverse.map (Dated.block c (fastJointData k q c prev))) :=
      List.map_congr_left fun b _ => hblk b
    rw [hblks]
    simp only [fastJointDataOfRates, fastJointData, hmk]

/-! ### 4. Pure `List` form of `pairY` -/

def datesList (k : Fin 3) (t : Bool) : List ℕ :=
  let lo := if t then 5 - k.val else 1
  (List.range (28 - lo)).map (lo + ·)

def prevList (q : ℕ) (d : Fin 6) (e : ℕ) : ℕ :=
  ((caps q d).filter (· < e)).foldl max 0

def casesList (k : Fin 3) (q : ℕ) : List (Case × ℕ) :=
  [false, true].flatMap fun t =>
    (datesList k t).flatMap fun j =>
      let d := selected k q t j
      (caps q d).map fun e => ((t, e, j), prevList q d e)

def pairYList (f : Kernel) (k : Fin 3) (q : ℕ) : ℕ :=
  ((casesList k q).map fun p => f k q p.1 p.2).sum

private theorem caps_nodup (q : ℕ) (d : Fin 6) : (caps q d).Nodup := by
  unfold caps
  have hm : (menu d).Nodup := by fin_cases d <;> decide
  rw [List.nodup_append]
  refine ⟨hm.filter _, List.nodup_singleton q, ?_⟩
  intro x hx y hy
  simp only [List.mem_filter, decide_eq_true_eq] at hx
  simp only [List.mem_singleton] at hy
  omega

private theorem foldl_max_eq_sup (l : List ℕ) (init : ℕ) :
    l.foldl max init = max init (l.toFinset.sup id) := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
      rw [List.foldl_cons, ih, List.toFinset_cons, Finset.sup_insert, id_eq]
      change max (max init x) (xs.toFinset.sup id) = max init (max x (xs.toFinset.sup id))
      exact Nat.max_assoc init x _

private theorem prevList_eq_prev (q : ℕ) (d : Fin 6) (e : ℕ) :
    prevList q d e = prev q d e := by
  unfold prevList prev
  rw [foldl_max_eq_sup, Nat.zero_max]
  congr 1
  ext x
  simp

private theorem datesList_nodup (k : Fin 3) (t : Bool) : (datesList k t).Nodup := by
  unfold datesList
  exact List.nodup_range.map (fun _ _ h => by omega)

private theorem mem_datesList (k : Fin 3) (t : Bool) (j : ℕ) :
    j ∈ datesList k t ↔ j ∈ dates k t := by
  unfold datesList dates
  simp only [List.mem_map, List.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨j - (if t then 5 - k.val else 1), by omega, by omega⟩

private theorem casesList_fst_nodup (k : Fin 3) (q : ℕ) :
    ((casesList k q).map Prod.fst).Nodup := by
  unfold casesList
  rw [List.map_flatMap, List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro t _
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro j _
      rw [List.map_map]
      exact (caps_nodup q (selected k q t j)).map (fun _ _ h => by cases h; rfl)
    · rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      intro c hc1 hc2
      rw [List.map_map, List.mem_map] at hc1 hc2
      obtain ⟨_, _, rfl⟩ := hc1
      obtain ⟨_, _, heq⟩ := hc2
      have hjeq : (datesList k t)[a] = (datesList k t)[b] := by cases heq; rfl
      exact Nat.ne_of_lt hab ((List.nodup_iff_injective_getElem.mp (datesList_nodup k t))
        (by exact hjeq))
  · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.pairwise_nil, and_true]
    intro c hc1 hc2
    simp only [List.map_flatMap, List.mem_flatMap, List.map_map, List.mem_map] at hc1 hc2
    obtain ⟨_, _, _, _, rfl⟩ := hc1
    obtain ⟨_, _, _, _, heq⟩ := hc2
    exact Bool.false_ne_true (congrArg Prod.fst heq).symm

theorem pairY_eq_pairYList (f : Kernel) (k : Fin 3) (q : ℕ) :
    pairY f k q = pairYList f k q := by
  unfold pairY pairYList
  have hmem : ∀ c : Case, c ∈ ((casesList k q).map Prod.fst) ↔ c ∈ cases selected k q := by
    rintro ⟨t, e, j⟩
    rw [mem_cases]
    simp only [casesList, List.map_flatMap, List.mem_flatMap, List.map_map, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨t', _, j', hj', e', he', heq⟩
      cases heq
      exact ⟨(mem_datesList k t' j').mp hj', he'⟩
    · rintro ⟨hj, he⟩
      exact ⟨t, by cases t <;> simp, j, (mem_datesList k t j).mpr hj, e, he, rfl⟩
  have hfin : cases selected k q = ((casesList k q).map Prod.fst).toFinset := by
    ext c; rw [List.mem_toFinset, hmem]
  rw [hfin, List.sum_toFinset _ (casesList_fst_nodup k q), List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  simp only [casesList, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨t, _, j, _, e, _, rfl⟩ := hp
  dsimp only [Function.comp_apply, previous]
  rw [prevList_eq_prev]

theorem pairY_fastJointKernelCached_eq (k : Fin 3) (q : ℕ) :
    pairY fastJointKernel k q = pairYList (fastJointKernelCached (sieveCacheFast q) (coverCache q)) k q := by
  rw [pairY_eq_pairYList]
  unfold pairYList
  congr 1
  apply List.map_congr_left
  intro p _
  exact (fastJointKernelCached_eq k q p.1 p.2).symm

theorem pairBound_of_cached (k : Fin 3) (q : ℕ) (a b : ℕ)
    (sieve : List (List (List ℕ))) (cover : List ℕ)
    (hs : sieve = sieveCacheFast q) (hc : cover = coverCache q)
    (hb : 0 < b) (hw : W k q = (a : ℚ) / b)
    (hcached : a * pairYList (fastJointKernelCached sieve cover) k q ≤
      cs75 k q * (b * ((16 * 2 ^ k.val) ^ q * 2 ^ 200))) :
    W k q * ((pairY (Dated.kernel (supplyOf jointLedgers)) k q : ℚ) /
      ((16 * 2 ^ k.val : ℚ) ^ q * 2 ^ 200)) ≤ (cs75 k q : ℚ) :=
  pairBound_of_nat k q a b hb hw (by rw [pairY_fastJointKernelCached_eq k q, ← hs, ← hc]; exact hcached)

#print axioms masks_bookProfiles_eq
#print axioms lookupMaskTab_eq
#print axioms buildMatInCached_eq
#print axioms sieveCacheFast_eq
#print axioms upperRefCached_eq
#print axioms fastJointKernelCached_eq
#print axioms pairY_eq_pairYList
#print axioms pairY_fastJointKernelCached_eq

end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
