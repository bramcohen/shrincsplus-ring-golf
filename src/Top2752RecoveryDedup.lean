import Top2752RecoveryConfluence
import Top2752ScanUsual
import Uniform2752TopPairs

/-!
# Deduplicated recovery batches (`bDedup`) for the 2,752 HT3 second pass

Statement.

* `dedupQueries T H c`: left-to-right deduplicated query list of `nodeQueries T H c`, keeping first
  occurrences. Every entry in `(cleanHeap h T c).es` maps into `dedupQueries T (cleanHeap h T) c`
  via `psiPos`, preserving its hashed `Node` value.
* `bDedup h T : Nat → Uniform2752.Top.Batch Node`: the query-deduplicated `Batch Node` family over
  `cleanHeap h T` at nodes `2 ≤ c < 824`.
* `cleanHeap_preOut_query_unique`: every pre-filter output index `k ∈ preOutOf h (cleanHeap h T) c`
  has a singleton query equivalence class (`(nodeQueries …)[k'] = (nodeQueries …)[k] → k' = k`),
  because its child inputs belong to `L.use` and `R.use` (hence have unique values in `L.es`, `R.es`)
  and `(cleanHeap h T c).es` has duplicate-free input index pairs.
* `bDedup_loneP`: `(bDedup h T c).loneP` is the exact `psiPos`-image of `(cleanHeap h T c).use`.
* `bDedup_pass`: `Uniform2752.Top.Pass siteLabels (bDedup h T)`.
* `bDedup_root_miss`: `rootPick (cleanHeap h T) = none ↔ (pairsP (siteLabels 0) (bDedup h T 2) (bDedup h T 3)).head? = none`.
* `bDedup_slotQuery`: injective query embedding `(bDedup h T c).Pos ↪ Query` with `scanNode = some c`,
  membership in `Tape.Dscan`, `nodes.get p = merkleNodeOf (h (slotQuery p))`, and length `≤ bnd c`.
* `bDedup_prefix_indep`: at any join `1 ≤ j < 412` and child `c ∈ {2 * j, 2 * j + 1}`,
  `dedupQueries` and `(bDedup h T c).out.map Fin.val` depend only on `T` and oracle answers at
  strict descendants `4 * j ≤ d < 824`.
-/

namespace Alias29.U2752.Top
open ShrincsGolf OracleComp
open Alias29.Images.FieldTree (Node merkleNodeOf)
set_option autoImplicit false
set_option maxRecDepth 64000
noncomputable section

/-! ### Bounded list mapping helpers -/

@[simp] theorem fin_cast_val {n m : Nat} (h : n = m) (x : Fin n) : (x.cast h).val = x.val := by
  cases x; rfl

theorem list_fin_eq_of_map_val {n : Nat} : ∀ {l1 l2 : List (Fin n)},
    l1.map Fin.val = l2.map Fin.val → l1 = l2
  | [], [], _ => rfl
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | a :: as, b :: bs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact congrArg₂ List.cons (Fin.ext h.1) (list_fin_eq_of_map_val h.2)

def mapBounded {β : Type} (B : Nat) :
    (ks : List Nat) → (∀ k ∈ ks, k < B) → ((k : Nat) → k < B → β) → List β
  | [], _, _ => []
  | k :: ks, hks, f =>
    f k (hks k (List.mem_cons_self ..)) ::
      mapBounded B ks (fun k' hk' => hks k' (List.mem_cons_of_mem _ hk')) f

theorem mapBounded_irrel {β : Type} (B : Nat) :
    ∀ (ks : List Nat) (h1 h2 : ∀ k ∈ ks, k < B) (f : (k : Nat) → k < B → β),
      mapBounded B ks h1 f = mapBounded B ks h2 f
  | [], _, _, _ => rfl
  | _ :: ks, _, _, f => congrArg (_ :: ·) (mapBounded_irrel B ks _ _ f)

theorem mapBounded_length {β : Type} (B : Nat) :
    ∀ (ks : List Nat) (hks : ∀ k ∈ ks, k < B) (f : (k : Nat) → k < B → β),
      (mapBounded B ks hks f).length = ks.length
  | [], _, _ => rfl
  | _ :: ks, _, f => congrArg Nat.succ (mapBounded_length B ks _ f)

theorem mapBounded_map {β γ : Type} (B : Nat) (g : β → γ) :
    ∀ (ks : List Nat) (hks : ∀ k ∈ ks, k < B) (f : (k : Nat) → k < B → β),
      (mapBounded B ks hks f).map g = mapBounded B ks hks (fun k hk => g (f k hk))
  | [], _, _ => rfl
  | _ :: ks, _, f => congrArg (_ :: ·) (mapBounded_map B g ks _ f)

theorem mapBounded_congr {β : Type} (B : Nat) :
    ∀ (ks : List Nat) (hks : ∀ k ∈ ks, k < B) (f g : (k : Nat) → k < B → β),
      (∀ k ∈ ks, ∀ (hk : k < B), f k hk = g k hk) →
      mapBounded B ks hks f = mapBounded B ks hks g
  | [], _, _, _, _ => rfl
  | k :: ks, _, f, g, hfg =>
    congrArg₂ List.cons (hfg k (List.mem_cons_self ..) _)
      (mapBounded_congr B ks _ f g fun k' hk' => hfg k' (List.mem_cons_of_mem _ hk'))

theorem mapBounded_filter {β : Type} (B : Nat) (P : β → Bool) (Q : Nat → Bool) :
    ∀ (ks : List Nat) (hks : ∀ k ∈ ks, k < B) (f : (k : Nat) → k < B → β),
      (∀ k ∈ ks, ∀ (hk : k < B), P (f k hk) = Q k) →
      (mapBounded B ks hks f).filter P =
        mapBounded B (ks.filter Q) (fun k hk => hks k (List.mem_filter.mp hk).1) f
  | [], _, _, _ => rfl
  | k :: ks, hks, f, hPQ => by
    simp only [mapBounded, List.filter_cons, hPQ k (List.mem_cons_self ..) _]
    have ih := mapBounded_filter B P Q ks (fun k' hk' => hks k' (List.mem_cons_of_mem _ hk')) f
      (fun k' hk' => hPQ k' (List.mem_cons_of_mem _ hk'))
    split_ifs with hQ
    · exact congrArg (_ :: ·) (ih.trans (mapBounded_irrel B _ _ _ f))
    · exact ih.trans (mapBounded_irrel B _ _ _ f)

def mapPairsBounded {α β : Type} (BL BR : Nat) :
    (ps : List (Nat × Nat)) → (∀ p ∈ ps, p.1 < BL ∧ p.2 < BR) →
      ((x : Nat) → x < BL → α) → ((y : Nat) → y < BR → β) → List (α × β)
  | [], _, _, _ => []
  | p :: ps, hps, fL, fR =>
    let hp := hps p (List.mem_cons_self ..)
    (fL p.1 hp.1, fR p.2 hp.2) ::
      mapPairsBounded BL BR ps (fun p' mp => hps p' (List.mem_cons_of_mem _ mp)) fL fR

theorem mapPairsBounded_irrel {α β : Type} (BL BR : Nat) :
    ∀ (ps : List (Nat × Nat)) (h1 h2 : ∀ p ∈ ps, p.1 < BL ∧ p.2 < BR)
      (fL : (x : Nat) → x < BL → α) (fR : (y : Nat) → y < BR → β),
      mapPairsBounded BL BR ps h1 fL fR = mapPairsBounded BL BR ps h2 fL fR
  | [], _, _, _, _ => rfl
  | _ :: ps, _, _, fL, fR => congrArg (_ :: ·) (mapPairsBounded_irrel BL BR ps _ _ fL fR)

theorem mapPairsBounded_append {α β : Type} (BL BR : Nat) :
    ∀ (ps1 ps2 : List (Nat × Nat)) (hps : ∀ p ∈ ps1 ++ ps2, p.1 < BL ∧ p.2 < BR)
      (fL : (x : Nat) → x < BL → α) (fR : (y : Nat) → y < BR → β),
      mapPairsBounded BL BR (ps1 ++ ps2) hps fL fR =
        mapPairsBounded BL BR ps1 (fun p mp => hps p (List.mem_append_left _ mp)) fL fR ++
          mapPairsBounded BL BR ps2 (fun p mp => hps p (List.mem_append_right _ mp)) fL fR
  | [], ps2, _, fL, fR => mapPairsBounded_irrel BL BR ps2 _ _ fL fR
  | _ :: ps1, ps2, _, fL, fR =>
    congrArg (_ :: ·) (mapPairsBounded_append BL BR ps1 ps2 _ fL fR)

theorem mapPairsBounded_take {α β : Type} (BL BR : Nat) :
    ∀ (n : Nat) (ps : List (Nat × Nat)) (hps : ∀ p ∈ ps, p.1 < BL ∧ p.2 < BR)
      (fL : (x : Nat) → x < BL → α) (fR : (y : Nat) → y < BR → β),
      (mapPairsBounded BL BR ps hps fL fR).take n =
        mapPairsBounded BL BR (ps.take n) (fun p mp => hps p (List.mem_of_mem_take mp)) fL fR
  | 0, _, _, _, _ => rfl
  | _ + 1, [], _, _, _ => rfl
  | n + 1, _ :: ps, _, fL, fR =>
    congrArg (_ :: ·) (mapPairsBounded_take BL BR n ps _ fL fR)

theorem mapBounded_eq_map_of {β : Type} (B : Nat) :
    ∀ (ks : List Nat) (hks : ∀ k ∈ ks, k < B) (f : (k : Nat) → k < B → β) (g : Nat → β),
      (∀ k ∈ ks, ∀ (hk : k < B), f k hk = g k) →
      mapBounded B ks hks f = ks.map g
  | [], _, _, _, _ => rfl
  | k :: ks, _, f, g, hfg =>
    congrArg₂ List.cons (hfg k (List.mem_cons_self ..) _)
      (mapBounded_eq_map_of B ks _ f g fun k' hk' => hfg k' (List.mem_cons_of_mem _ hk'))

theorem mapPairsBounded_map_eq {α β γ : Type} (BL BR : Nat) (g : α × β → γ) (h : Nat × Nat → γ) :
    ∀ (ps : List (Nat × Nat)) (hps : ∀ p ∈ ps, p.1 < BL ∧ p.2 < BR)
      (fL : (x : Nat) → x < BL → α) (fR : (y : Nat) → y < BR → β),
      (∀ p ∈ ps, ∀ (hp1 : p.1 < BL) (hp2 : p.2 < BR), g (fL p.1 hp1, fR p.2 hp2) = h p) →
      (mapPairsBounded BL BR ps hps fL fR).map g = ps.map h
  | [], _, _, _, _ => rfl
  | p :: ps, _, fL, fR, hgh =>
    congrArg₂ List.cons (hgh p (List.mem_cons_self ..) _ _)
      (mapPairsBounded_map_eq BL BR g h ps _ fL fR fun p' mp => hgh p' (List.mem_cons_of_mem _ mp))

theorem mapPairsBounded_eq_nil_iff {α β : Type} (BL BR : Nat)
    (ps : List (Nat × Nat)) (hps : ∀ p ∈ ps, p.1 < BL ∧ p.2 < BR)
    (fL : (x : Nat) → x < BL → α) (fR : (y : Nat) → y < BR → β) :
    mapPairsBounded BL BR ps hps fL fR = [] ↔ ps = [] := by
  cases ps <;> simp [mapPairsBounded]

/-! ### Left-to-right query deduplication and position lookup -/

def dedupAcc {α : Type} [DecidableEq α] : List α → List α → List α
  | [], acc => acc
  | x :: xs, acc => dedupAcc xs (if x ∈ acc then acc else acc ++ [x])

def dedupQ (qs : List Query) : List Query := dedupAcc qs []

theorem mem_dedupAcc {α : Type} [DecidableEq α] (xs acc : List α) (y : α) :
    y ∈ dedupAcc xs acc ↔ y ∈ acc ∨ y ∈ xs := by
  induction xs generalizing acc with
  | nil => simp [dedupAcc]
  | cons x xs ih =>
    simp only [dedupAcc, ih, List.mem_cons]
    by_cases hx : x ∈ acc
    · rw [if_pos hx]
      exact ⟨fun h => h.elim Or.inl (fun h2 => Or.inr (Or.inr h2)),
        fun h => h.elim Or.inl (fun h2 => h2.elim (fun e => Or.inl (e ▸ hx)) Or.inr)⟩
    · rw [if_neg hx, List.mem_append, List.mem_singleton]
      tauto

theorem dedupAcc_nodup {α : Type} [DecidableEq α] (xs acc : List α) (ha : acc.Nodup) :
    (dedupAcc xs acc).Nodup := by
  induction xs generalizing acc with
  | nil => exact ha
  | cons x xs ih =>
    simp only [dedupAcc]
    split_ifs with hx
    · exact ih acc ha
    · refine ih _ (List.nodup_append.mpr ⟨ha, List.nodup_singleton x, ?_⟩)
      intro a ma b mb e
      have hb : b = x := List.mem_singleton.mp mb
      rw [e, hb] at ma
      exact hx ma

theorem dedupAcc_length_le {α : Type} [DecidableEq α] (xs acc : List α) :
    (dedupAcc xs acc).length ≤ acc.length + xs.length := by
  induction xs generalizing acc with
  | nil => simp [dedupAcc]
  | cons x xs ih =>
    simp only [dedupAcc, List.length_cons]
    split_ifs with hx
    · exact (ih acc).trans (by omega)
    · refine (ih (acc ++ [x])).trans ?_
      rw [List.length_append, List.length_singleton]; omega

theorem dedupAcc_of_nodup {α : Type} [DecidableEq α] (xs acc : List α)
    (hxs : xs.Nodup) (hdisj : ∀ x ∈ xs, x ∉ acc) :
    dedupAcc xs acc = acc ++ xs := by
  induction xs generalizing acc with
  | nil => simp [dedupAcc]
  | cons x xs ih =>
    obtain ⟨hx_xs, hnd⟩ := List.nodup_cons.mp hxs
    have hx_acc : x ∉ acc := hdisj x (List.mem_cons_self ..)
    simp only [dedupAcc, if_neg hx_acc]
    rw [ih (acc ++ [x]) hnd]
    · simp [List.append_assoc]
    · intro y hy m
      rcases List.mem_append.mp m with m1 | m2
      · exact hdisj y (List.mem_cons_of_mem _ hy) m1
      · exact hx_xs (List.mem_singleton.mp m2 ▸ hy)

theorem mem_dedupQ (qs : List Query) (q : Query) : q ∈ dedupQ qs ↔ q ∈ qs := by
  simpa [dedupQ] using mem_dedupAcc qs [] q

theorem dedupQ_nodup (qs : List Query) : (dedupQ qs).Nodup :=
  dedupAcc_nodup qs [] List.nodup_nil

theorem dedupQ_length_le (qs : List Query) : (dedupQ qs).length ≤ qs.length := by
  simpa [dedupQ] using dedupAcc_length_le qs []

theorem dedupQ_of_nodup {qs : List Query} (hnd : qs.Nodup) : dedupQ qs = qs :=
  dedupAcc_of_nodup qs [] hnd (fun _ _ m => absurd m List.not_mem_nil)

def memPos {α : Type} [DecidableEq α] : (l : List α) → (x : α) → x ∈ l → Fin l.length
  | [], _, h => absurd h List.not_mem_nil
  | a :: as, x, h =>
    if hax : x = a then ⟨0, Nat.zero_lt_succ _⟩
    else
      let i := memPos as x ((List.mem_cons.mp h).resolve_left hax)
      ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem get_memPos {α : Type} [DecidableEq α] :
    ∀ (l : List α) (x : α) (hx : x ∈ l), l.get (memPos l x hx) = x
  | [], _, h => absurd h List.not_mem_nil
  | a :: as, x, h => by
    unfold memPos
    split_ifs with hax
    · exact hax.symm
    · exact get_memPos as x _

theorem memPos_inj {α : Type} [DecidableEq α] {l : List α} {x y : α} {hx : x ∈ l} {hy : y ∈ l}
    (e : memPos l x hx = memPos l y hy) : x = y := by
  rw [← get_memPos l x hx, ← get_memPos l y hy, e]

theorem nodup_get_inj {α : Type} : ∀ {l : List α}, l.Nodup →
    ∀ {i j : Fin l.length}, l.get i = l.get j → i = j
  | [], _, i, _, _ => i.elim0
  | _ :: _, _, ⟨0, _⟩, ⟨0, _⟩, _ => rfl
  | _ :: as, hnd, ⟨0, _⟩, ⟨j + 1, hj⟩, e => by
    have hm : as.get ⟨j, Nat.lt_of_succ_lt_succ hj⟩ ∈ as := List.get_mem as _
    simp only [List.get] at e
    rw [← e] at hm
    exact absurd hm (List.nodup_cons.mp hnd).1
  | _ :: as, hnd, ⟨i + 1, hi⟩, ⟨0, _⟩, e => by
    have hm : as.get ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ∈ as := List.get_mem as _
    simp only [List.get] at e
    rw [e] at hm
    exact absurd hm (List.nodup_cons.mp hnd).1
  | _ :: as, hnd, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, e => by
    have eq := nodup_get_inj (List.nodup_cons.mp hnd).2
      (i := ⟨i, Nat.lt_of_succ_lt_succ hi⟩) (j := ⟨j, Nat.lt_of_succ_lt_succ hj⟩) e
    exact Fin.ext (by simpa using congrArg Fin.val eq)

theorem memPos_get_of_nodup {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (i : Fin l.length) : memPos l (l.get i) (List.get_mem l i) = i :=
  nodup_get_inj hnd (get_memPos l (l.get i) _)

theorem count_eq_one_iff_unique {α : Type} [DecidableEq α] :
    ∀ (l : List α) (i : Fin l.length),
      l.count (l.get i) = 1 ↔ ∀ j : Fin l.length, l.get j = l.get i → j = i
  | [], i => i.elim0
  | a :: as, ⟨0, _⟩ => by
    simp only [List.get, List.count_cons_self]
    constructor
    · intro hc ⟨j, hj⟩ he
      cases j with
      | zero => rfl
      | succ j' =>
        have hm : as.get ⟨j', Nat.lt_of_succ_lt_succ hj⟩ ∈ as := List.get_mem as _
        simp only [List.get] at he
        rw [he] at hm
        have hpos : 0 < as.count a := List.count_pos_iff.mpr hm
        omega
    · intro huniq
      have hzero : as.count a = 0 := by
        by_contra hne
        have hm : a ∈ as := List.count_pos_iff.mp (Nat.pos_of_ne_zero hne)
        obtain ⟨k, hk⟩ := List.mem_iff_get.mp hm
        have eq := huniq ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ hk
        cases eq
      omega
  | a :: as, ⟨i + 1, hi⟩ => by
    let i' : Fin as.length := ⟨i, Nat.lt_of_succ_lt_succ hi⟩
    have ih := count_eq_one_iff_unique as i'
    have hget : (a :: as).get ⟨i + 1, hi⟩ = as.get i' := rfl
    rw [hget]
    have hpos_as : 0 < as.count (as.get i') :=
      List.count_pos_iff.mpr (List.get_mem as i')
    by_cases ha : a = as.get i'
    · have hcnt : (a :: as).count (as.get i') = as.count (as.get i') + 1 := by
        rw [← ha, List.count_cons_self]
      rw [hcnt]
      constructor
      · intro hc; omega
      · intro huniq
        have eq := huniq ⟨0, Nat.zero_lt_succ _⟩ ha
        cases eq
    · have hc_eq : (a :: as).count (as.get i') = as.count (as.get i') := by
        simp [List.count_cons]
        simpa [List.get_eq_getElem] using ha
      rw [hc_eq, ih]
      constructor
      · intro huniq ⟨j, hj⟩ he
        cases j with
        | zero => exact absurd he ha
        | succ j' =>
          have eq := huniq ⟨j', Nat.lt_of_succ_lt_succ hj⟩ he
          exact Fin.ext (by simpa using congrArg Fin.val eq)
      · intro huniq ⟨j', hj'⟩ he
        have eq := huniq ⟨j' + 1, Nat.succ_lt_succ hj'⟩ he
        exact Fin.ext (by simpa using congrArg Fin.val eq)

/-! ### Clean-heap query properties and singleton pre-output query classes -/

def siteLabels (i : Uniform2752.Top.Site) (nd : Node) :
    Fin (Uniform2752.Top.spec i).modulus :=
  ⟨nd.toNat % 2 ^ 120 % (Uniform2752.Top.spec i).modulus,
    Nat.mod_lt _ (Uniform2752.Top.schedule i).1.1⟩

theorem siteLabels_beq_iff_agree (i : Uniform2752.Top.Site) (a b : Node) :
    (siteLabels i a == siteLabels i b) = agree (i.val + 1) a b := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, Fin.ext_iff]
  simp [siteLabels, agree, modulus, Uniform2752.Top.spec]

theorem nodeQueries_length (T : List (Node × Node × Node)) (H : Heap) (c : Nat) :
    (nodeQueries T H c).length = (H c).es.length := by
  unfold nodeQueries
  split <;> simp

theorem ent_eq_query_of (h : Hash) (T : List (Node × Node × Node)) (H : Heap) {c : Nat}
    (dc : DoneAt h T H c) {k : Nat} (hk : k < (H c).es.length)
    (hk_q : k < (nodeQueries T H c).length) :
    ((H c).es[k]'hk).v = merkleNodeOf (h ((nodeQueries T H c)[k]'hk_q)) := by
  unfold DoneAt at dc
  revert hk_q
  unfold nodeQueries
  by_cases htip : 412 ≤ c
  · rw [if_pos htip] at dc ⊢
    intro hk_q
    rw [List.getElem_map, List.getElem_range]
    exact dc.2.2.1.2 k hk
  · rw [if_neg htip] at dc ⊢
    intro hk_q
    rw [List.getElem_map]
    exact (dc.2.1 _ (List.getElem_mem hk)).2

theorem cleanHeap_ent_eq_query (h : Hash) (T : List (Node × Node × Node)) {c : Nat}
    (hc2 : 2 ≤ c) (hc824 : c < 824) {k : Nat} (hk : k < ((cleanHeap h T c).es).length) :
    (((cleanHeap h T c).es)[k]'hk).v =
      merkleNodeOf (h ((nodeQueries T (cleanHeap h T) c)[k]'(by rwa [nodeQueries_length]))) :=
  ent_eq_query_of h T (cleanHeap h T) (cleanHeap_done h T c hc2 hc824) hk _

theorem cleanHeap_query_scanNode (h : Hash) (T : List (Node × Node × Node)) {c : Nat}
    (hc2 : 2 ≤ c) (hc824 : c < 824) {q : Query}
    (hq : q ∈ nodeQueries T (cleanHeap h T) c) : scanNode q = some c := by
  unfold nodeQueries at hq
  by_cases htip : 412 ≤ c
  · rw [if_pos htip] at hq
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hq
    exact scanNode_tipQuery htip hc824 _ _
  · rw [if_neg htip] at hq
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hq
    exact scanNode_joinQuery (by omega) (by omega) _ _

theorem cleanHeap_query_mem_Dscan (h : Hash) (T : List (Node × Node × Node)) {c : Nat}
    (hc2 : 2 ≤ c) (hc824 : c < 824) {q : Query}
    (hq : q ∈ nodeQueries T (cleanHeap h T) c) : q ∈ Tape.Dscan := by
  rw [Tape.Dscan, Set.Finite.mem_toFinset, Tape.slotSet, Set.mem_union, Set.mem_range,
    Set.mem_range]
  have dc := cleanHeap_done h T c hc2 hc824
  unfold DoneAt at dc
  unfold nodeQueries at hq
  by_cases htip : 412 ≤ c
  · rw [if_pos htip] at dc hq
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hq
    have hlt5 : n < 5 := by rw [dc.1] at hn; exact List.mem_range.mp hn
    exact Or.inl ⟨(⟨c, hc824⟩, ⟨n, hlt5⟩, T.getD (leafOf c) default), rfl⟩
  · rw [if_neg htip] at hq
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hq
    exact Or.inr ⟨(⟨c, by omega⟩, atE (cleanHeap h T (2 * c)).es e.li,
      atE (cleanHeap h T (2 * c + 1)).es e.ri), rfl⟩

theorem cleanHeap_tip_queries_nodup (h : Hash) (T : List (Node × Node × Node)) {c : Nat}
    (htip : 412 ≤ c) (hc824 : c < 824) :
    (nodeQueries T (cleanHeap h T) c).Nodup ∧
      (nodeQueries T (cleanHeap h T) c).length = 5 := by
  have dc := cleanHeap_done h T c (by omega) hc824
  unfold DoneAt at dc
  rw [if_pos htip] at dc
  refine ⟨?_, by rw [nodeQueries_length, dc.1]⟩
  unfold nodeQueries
  rw [if_pos htip, dc.1]
  refine List.Nodup.map_on ?_ List.nodup_range
  intro n1 hn1 n2 hn2 eq
  have l1 : n1 < 128 := lt_trans (List.mem_range.mp hn1) (by decide)
  have l2 : n2 < 128 := lt_trans (List.mem_range.mp hn2) (by decide)
  exact (tipQuery_inj htip hc824 htip hc824 l1 l2 eq).2.1

theorem cleanHeap_join_unpack_of (h : Hash) (T : List (Node × Node × Node)) (H : Heap) {c : Nat}
    (hc412 : c < 412)
    (eq :
      let L := H (2 * c); let R := H (2 * c + 1)
      let X := L.es.take L.done; let Y := R.es.take R.done
      let F := ((allStream c X Y (X.length + Y.length)).take (capAt c)).map (mkEnt h c L.es R.es)
      let ps := (pairsB c L.es R.es L.use R.use).take (capAt c)
      let r := evalWithAnswerFn h (useB c L.es R.es F ps F [])
      H c = ⟨r.1, 0, [], F.length, loneB r.1 r.2⟩)
    (dl : DoneAt h T H (2 * c)) (dr : DoneAt h T H (2 * c + 1)) :
    (∀ k ∈ preOutOf h H c, k < (H c).es.length) ∧
      (H c).use = loneB (H c).es (preOutOf h H c) ∧
      (preOutOf h H c).map (entPair (H c).es) =
        (pairsB c (H (2 * c)).es (H (2 * c + 1)).es (H (2 * c)).use (H (2 * c + 1)).use).take (capAt c) := by
  let L := H (2 * c)
  let R := H (2 * c + 1)
  let X := L.es.take L.done
  let Y := R.es.take R.done
  let F := ((allStream c X Y (X.length + Y.length)).take (capAt c)).map (mkEnt h c L.es R.es)
  let ps := (pairsB c L.es R.es L.use R.use).take (capAt c)
  have l_bnd : ∀ u ∈ L.use, u < L.es.length := by
    unfold DoneAt at dl; split at dl
    · rw [dl.1]; exact dl.2.2.2.2.1
    · exact dl.2.2.1
  have r_bnd : ∀ u ∈ R.use, u < R.es.length := by
    unfold DoneAt at dr; split at dr
    · rw [dr.1]; exact dr.2.2.2.2.1
    · exact dr.2.2.1
  have wfF : ∀ e ∈ F, JoinEntWf h c L.es R.es e := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    have hm := List.mem_of_mem_take hp
    obtain ⟨b1, b2⟩ := allStream_bounds c _ X Y p hm
    have ag : agree c (atE X p.1) (atE Y p.2) = true := by
      unfold allStream at hm
      obtain ⟨l, hl, hmem⟩ := List.mem_flatten.mp hm
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hl
      exact newP_agree c X Y t p hmem
    obtain ⟨hv, hli, hri⟩ := mkEnt_val h c L.es R.es p
    refine ⟨?_, ?_⟩
    · rw [hli, hri]
      exact pairOkB_prefix (List.take_prefix _ _) (List.take_prefix _ _) ⟨b1, b2, ag⟩
    · rw [hv, hli, hri]
  have ps_ok : ∀ p ∈ ps, PairOkB c L.es R.es p :=
    fun p mp => pairsB_pairOkB c L.es R.es l_bnd r_bnd p (List.mem_of_mem_take mp)
  obtain ⟨pfU, _, bndOut, mapEq⟩ := useB_spec (h := h) c L.es R.es F ps F []
    (List.prefix_refl F) wfF (fun _ m => absurd m List.not_mem_nil) ps_ok
  have take_F : (H c).es.take (H c).done = F := by
    rw [eq]
    dsimp only
    obtain ⟨ext, hext⟩ := pfU
    rw [← hext, List.take_left]
  have pre_eq : preOutOf h H c = (evalWithAnswerFn h (useB c L.es R.es F ps F [])).2 := by
    unfold preOutOf
    rw [if_neg (by omega : ¬ 412 ≤ c)]
    dsimp only
    rw [take_F]
  have es_eq : (H c).es = (evalWithAnswerFn h (useB c L.es R.es F ps F [])).1 := by
    rw [eq]
  have use_eq : (H c).use = loneB (H c).es (preOutOf h H c) := by
    rw [pre_eq, es_eq, eq]
  refine ⟨?_, use_eq, ?_⟩
  · rw [pre_eq, es_eq]; exact bndOut
  · rw [pre_eq, es_eq]; simpa using mapEq

theorem cleanHeap_join_unpack (h : Hash) (T : List (Node × Node × Node)) {c : Nat}
    (hc2 : 2 ≤ c) (hc412 : c < 412) :
    (∀ k ∈ preOutOf h (cleanHeap h T) c, k < ((cleanHeap h T c).es).length) ∧
      (cleanHeap h T c).use = loneB (cleanHeap h T c).es (preOutOf h (cleanHeap h T) c) ∧
      (preOutOf h (cleanHeap h T) c).map (entPair (cleanHeap h T c).es) =
        (pairsB c (cleanHeap h T (2 * c)).es (cleanHeap h T (2 * c + 1)).es
          (cleanHeap h T (2 * c)).use (cleanHeap h T (2 * c + 1)).use).take (capAt c) :=
  cleanHeap_join_unpack_of h T (cleanHeap h T) hc412 (cleanHeap_join_step h T hc2 hc412)
    (cleanHeap_done h T (2 * c) (by omega) (by omega))
    (cleanHeap_done h T (2 * c + 1) (by omega) (by omega))

theorem preOutOf_bounds (h : Hash) (T : List (Node × Node × Node)) {c : Nat}
    (hc2 : 2 ≤ c) (hc824 : c < 824) :
    ∀ k ∈ preOutOf h (cleanHeap h T) c, k < ((cleanHeap h T c).es).length := by
  by_cases htip : 412 ≤ c
  · unfold preOutOf
    rw [if_pos htip]
    intro k hk
    exact List.mem_range.mp hk
  · exact (cleanHeap_join_unpack h T hc2 (by omega)).1

theorem cleanHeap_use_eq_loneB (h : Hash) (T : List (Node × Node × Node)) {c : Nat}
    (hc2 : 2 ≤ c) (hc824 : c < 824) :
    (cleanHeap h T c).use = loneB (cleanHeap h T c).es (preOutOf h (cleanHeap h T) c) := by
  by_cases htip : 412 ≤ c
  · have dc := cleanHeap_done h T c hc2 hc824
    unfold DoneAt at dc
    rw [if_pos htip] at dc
    unfold preOutOf
    rw [if_pos htip, dc.1]
    exact dc.2.2.2.1
  · exact (cleanHeap_join_unpack h T hc2 (by omega)).2.1

theorem use_val_unique_of (es : List Ent) (pre : List Nat)
    (hbnd : ∀ k ∈ pre, k < es.length) {u u' : Nat}
    (hu : u ∈ loneB es pre) (hu' : u' < es.length)
    (heq : atE es u' = atE es u) :
    u' = u := by
  obtain ⟨hu_pre, hcnt⟩ := List.mem_filter.mp hu
  have hu_lt : u < es.length := hbnd u hu_pre
  have hc1 : (es.map Ent.v).count ((es.getD u default).v) = 1 := beq_iff_eq.mp hcnt
  let vs := es.map Ent.v
  have i_lt : u < vs.length := by simpa [vs] using hu_lt
  have j_lt : u' < vs.length := by simpa [vs] using hu'
  have get_u : vs.get ⟨u, i_lt⟩ = (es.getD u default).v := by
    rw [List.getD_eq_getElem _ _ hu_lt]
    simp [vs]
  have get_u' : vs.get ⟨u', j_lt⟩ = atE es u' := by
    rw [atE_eq_getElem hu']
    simp [vs]
  have get_u_atE : (es.getD u default).v = atE es u := by
    rw [List.getD_eq_getElem _ _ hu_lt, atE_eq_getElem hu_lt]
  rw [← get_u] at hc1
  have uniq := (count_eq_one_iff_unique vs ⟨u, i_lt⟩).mp hc1 ⟨u', j_lt⟩ (by
    rw [get_u', get_u, get_u_atE, heq])
  exact congrArg Fin.val uniq

theorem cleanHeap_use_val_unique (h : Hash) (T : List (Node × Node × Node)) {c : Nat}
    (hc2 : 2 ≤ c) (hc824 : c < 824) {u u' : Nat}
    (hu : u ∈ (cleanHeap h T c).use) (hu' : u' < ((cleanHeap h T c).es).length)
    (heq : atE (cleanHeap h T c).es u' = atE (cleanHeap h T c).es u) :
    u' = u := by
  rw [cleanHeap_use_eq_loneB h T hc2 hc824] at hu
  exact use_val_unique_of _ _ (preOutOf_bounds h T hc2 hc824) hu hu' heq

theorem preOut_query_unique_of (h : Hash) (T : List (Node × Node × Node)) (H : Heap) {c : Nat}
    (hc2 : 2 ≤ c)
    (hbnd : ∀ k ∈ preOutOf h H c, k < (H c).es.length)
    (dc : DoneAt h T H c)
    (htip_nd : 412 ≤ c → (nodeQueries T H c).Nodup)
    (hjoin_map : c < 412 →
      (preOutOf h H c).map (entPair (H c).es) =
        (pairsB c (H (2 * c)).es (H (2 * c + 1)).es (H (2 * c)).use (H (2 * c + 1)).use).take (capAt c))
    (hjoin_nd : c < 412 → ((H c).es.map pairOfEnt).Nodup)
    (hl_uniq : c < 412 → ∀ {u u'}, u ∈ (H (2 * c)).use → u' < (H (2 * c)).es.length →
      atE (H (2 * c)).es u' = atE (H (2 * c)).es u → u' = u)
    (hr_uniq : c < 412 → ∀ {u u'}, u ∈ (H (2 * c + 1)).use → u' < (H (2 * c + 1)).es.length →
      atE (H (2 * c + 1)).es u' = atE (H (2 * c + 1)).es u → u' = u)
    {k k' : Nat}
    (hk_pre : k ∈ preOutOf h H c)
    (hk' : k' < (H c).es.length)
    (hk_q : k < (nodeQueries T H c).length)
    (hk'_q : k' < (nodeQueries T H c).length)
    (heq : (nodeQueries T H c)[k']'hk'_q = (nodeQueries T H c)[k]'hk_q) :
    k' = k := by
  have hk : k < (H c).es.length := hbnd k hk_pre
  by_cases htip : 412 ≤ c
  · have eq := nodup_get_inj (htip_nd htip) (i := ⟨k', hk'_q⟩) (j := ⟨k, hk_q⟩) heq
    exact congrArg Fin.val eq
  · have hc412 : c < 412 := by omega
    have hpair_mem : entPair (H c).es k ∈
        (pairsB c (H (2 * c)).es (H (2 * c + 1)).es (H (2 * c)).use (H (2 * c + 1)).use).take (capAt c) := by
      rw [← hjoin_map hc412]
      exact List.mem_map_of_mem hk_pre
    have hp_pairs : entPair (H c).es k ∈
        pairsB c (H (2 * c)).es (H (2 * c + 1)).es (H (2 * c)).use (H (2 * c + 1)).use :=
      List.mem_of_mem_take hpair_mem
    unfold pairsB at hp_pairs
    obtain ⟨x, hx_use, hmy⟩ := List.mem_flatMap.mp hp_pairs
    obtain ⟨y, hy_filt, hxy⟩ := List.mem_map.mp hmy
    have hy_use : y ∈ (H (2 * c + 1)).use := (List.mem_filter.mp hy_filt).1
    have hpair_k : ((H c).es[k]'hk).li = x ∧ ((H c).es[k]'hk).ri = y := by
      unfold entPair at hxy
      rw [List.getD_eq_getElem _ _ hk] at hxy
      exact ⟨(congrArg Prod.fst hxy).symm, (congrArg Prod.snd hxy).symm⟩
    unfold DoneAt at dc
    rw [if_neg htip] at dc
    obtain ⟨⟨hli', hri', _⟩, _⟩ := dc.2.1 _ (List.getElem_mem hk')
    have heq_join : joinQuery c (atE (H (2 * c)).es ((H c).es[k']'hk').li)
          (atE (H (2 * c + 1)).es ((H c).es[k']'hk').ri) =
        joinQuery c (atE (H (2 * c)).es ((H c).es[k]'hk).li)
          (atE (H (2 * c + 1)).es ((H c).es[k]'hk).ri) := by
      revert hk_q hk'_q heq
      unfold nodeQueries
      rw [if_neg htip]
      intro hk_q hk'_q heq
      simpa only [List.getElem_map] using heq
    obtain ⟨_, hvalL, hvalR⟩ := joinQuery_inj (by omega) hc412 (by omega) hc412 heq_join
    have eq_li : ((H c).es[k']'hk').li = ((H c).es[k]'hk).li :=
      hl_uniq hc412 (hpair_k.1 ▸ hx_use) hli' hvalL
    have eq_ri : ((H c).es[k']'hk').ri = ((H c).es[k]'hk).ri :=
      hr_uniq hc412 (hpair_k.2 ▸ hy_use) hri' hvalR
    have nd_pairs := hjoin_nd hc412
    have l1 : k' < ((H c).es.map pairOfEnt).length := by simpa using hk'
    have l2 : k < ((H c).es.map pairOfEnt).length := by simpa using hk
    have p_eq : ((H c).es.map pairOfEnt).get ⟨k', l1⟩ =
        ((H c).es.map pairOfEnt).get ⟨k, l2⟩ := by
      simp only [List.get_eq_getElem, List.getElem_map, pairOfEnt]
      exact Prod.ext eq_li eq_ri
    exact congrArg Fin.val (nodup_get_inj nd_pairs p_eq)

/-- Every index `k ∈ preOutOf h (cleanHeap h T) c` has a singleton query equivalence class in
`nodeQueries T (cleanHeap h T) c`. -/
theorem cleanHeap_preOut_query_unique (h : Hash) (T : List (Node × Node × Node)) {c : Nat}
    (hc2 : 2 ≤ c) (hc824 : c < 824) {k k' : Nat}
    (hk_pre : k ∈ preOutOf h (cleanHeap h T) c)
    (hk' : k' < ((cleanHeap h T c).es).length)
    (heq : (nodeQueries T (cleanHeap h T) c)[k']'(by rwa [nodeQueries_length]) =
      (nodeQueries T (cleanHeap h T) c)[k]'(by
        rw [nodeQueries_length]; exact preOutOf_bounds h T hc2 hc824 k hk_pre)) :
    k' = k :=
  preOut_query_unique_of h T (cleanHeap h T) hc2 (preOutOf_bounds h T hc2 hc824)
    (cleanHeap_done h T c hc2 hc824)
    (fun htip => (cleanHeap_tip_queries_nodup h T htip hc824).1)
    (fun hc412 => (cleanHeap_join_unpack h T hc2 hc412).2.2)
    (fun hc412 => cleanHeap_pairs_nodup h T hc2 hc412)
    (fun hc412 _ _ hu hu' hv => cleanHeap_use_val_unique h T (by omega) (by omega) hu hu' hv)
    (fun hc412 _ _ hu hu' hv => cleanHeap_use_val_unique h T (by omega) (by omega) hu hu' hv)
    hk_pre hk' _ _ heq

/-! ### The `bDedup` batch family -/

def dedupQueries (T : List (Node × Node × Node)) (H : Heap) (c : Nat) : List Query :=
  dedupQ (nodeQueries T H c)

def dedupNodes (h : Hash) (T : List (Node × Node × Node)) (H : Heap) (c : Nat) : List Node :=
  (dedupQueries T H c).map fun q => merkleNodeOf (h q)

def psiPos (h : Hash) (T : List (Node × Node × Node)) (H : Heap) (c k : Nat)
    (hk : k < (H c).es.length) : Fin (dedupNodes h T H c).length :=
  let hk_q : k < (nodeQueries T H c).length := by rwa [nodeQueries_length]
  let q := (nodeQueries T H c)[k]'hk_q
  let hmem : q ∈ dedupQueries T H c := (mem_dedupQ _ _).mpr (List.getElem_mem hk_q)
  (memPos (dedupQueries T H c) q hmem).cast (List.length_map _).symm

theorem dedupNodes_get_psiPos_of (h : Hash) (T : List (Node × Node × Node)) (H : Heap) {c : Nat}
    (dc : DoneAt h T H c) {k : Nat} (hk : k < (H c).es.length) :
    (dedupNodes h T H c).get (psiPos h T H c k hk) = atE (H c).es k := by
  have hk_q : k < (nodeQueries T H c).length := by rwa [nodeQueries_length]
  have hget := get_memPos (dedupQueries T H c) ((nodeQueries T H c)[k]'hk_q)
    ((mem_dedupQ _ _).mpr (List.getElem_mem hk_q))
  simp only [List.get_eq_getElem] at hget ⊢
  simp only [dedupNodes, psiPos, List.getElem_map, Fin.val_cast]
  rw [hget, atE_eq_getElem hk, ent_eq_query_of h T H dc hk hk_q]

theorem dedupNodes_get_psiPos (h : Hash) (T : List (Node × Node × Node)) {c : Nat}
    (hc2 : 2 ≤ c) (hc824 : c < 824) {k : Nat} (hk : k < ((cleanHeap h T c).es).length) :
    (dedupNodes h T (cleanHeap h T) c).get (psiPos h T (cleanHeap h T) c k hk) =
      atE (cleanHeap h T c).es k :=
  dedupNodes_get_psiPos_of h T (cleanHeap h T) (cleanHeap_done h T c hc2 hc824) hk

theorem psiPos_unique_on_preOut_of (h : Hash) (T : List (Node × Node × Node)) (H : Heap) {c k k' : Nat}
    (hk : k < (H c).es.length) (hk' : k' < (H c).es.length)
    (hq_uniq : ∀ (hk_q : k < (nodeQueries T H c).length) (hk'_q : k' < (nodeQueries T H c).length),
      (nodeQueries T H c)[k']'hk'_q = (nodeQueries T H c)[k]'hk_q → k' = k)
    (heq : psiPos h T H c k' hk' = psiPos h T H c k hk) :
    k' = k := by
  have hk_q : k < (nodeQueries T H c).length := by rwa [nodeQueries_length]
  have hk'_q : k' < (nodeQueries T H c).length := by rwa [nodeQueries_length]
  have eq_mp : memPos (dedupQueries T H c) ((nodeQueries T H c)[k']'hk'_q)
        ((mem_dedupQ _ _).mpr (List.getElem_mem hk'_q)) =
      memPos (dedupQueries T H c) ((nodeQueries T H c)[k]'hk_q)
        ((mem_dedupQ _ _).mpr (List.getElem_mem hk_q)) :=
    Fin.ext (by
      have hv := congrArg Fin.val heq
      simp only [psiPos] at hv
      exact hv)
  exact hq_uniq hk_q hk'_q (memPos_inj eq_mp)

theorem psiPos_unique_on_preOut (h : Hash) (T : List (Node × Node × Node)) {c : Nat}
    (hc2 : 2 ≤ c) (hc824 : c < 824) {k k' : Nat}
    (hk_pre : k ∈ preOutOf h (cleanHeap h T) c)
    (hk : k < ((cleanHeap h T c).es).length)
    (hk' : k' < ((cleanHeap h T c).es).length)
    (heq : psiPos h T (cleanHeap h T) c k' hk' = psiPos h T (cleanHeap h T) c k hk) :
    k' = k :=
  psiPos_unique_on_preOut_of h T (cleanHeap h T) hk hk'
    (fun _ _ hqe => cleanHeap_preOut_query_unique h T hc2 hc824 hk_pre hk' hqe) heq

def dedupSourceOf (h : Hash) (T : List (Node × Node × Node)) (H : Heap) (c : Nat)
    (p : Fin (dedupNodes h T H c).length) : Nat × Nat :=
  if c < 412 then
    let q := (dedupQueries T H c).get (p.cast (List.length_map _))
    match (nodeQueries T H c).findIdx? (· == q) with
    | some k =>
      if hk : k < (H c).es.length then
        let e := (H c).es[k]'hk
        if hlr : e.li < (H (2 * c)).es.length ∧ e.ri < (H (2 * c + 1)).es.length then
          ((psiPos h T H (2 * c) e.li hlr.1).val,
           (psiPos h T H (2 * c + 1) e.ri hlr.2).val)
        else (0, 0)
      else (0, 0)
    | none => (0, 0)
  else (0, 0)

def dedupSource (h : Hash) (T : List (Node × Node × Node)) (c : Nat)
    (p : Fin (dedupNodes h T (cleanHeap h T) c).length) : Nat × Nat :=
  dedupSourceOf h T (cleanHeap h T) c p

def bDedupOf (h : Hash) (T : List (Node × Node × Node)) (H : Heap)
    (hbnd : ∀ c, 2 ≤ c → c < 824 → ∀ k ∈ preOutOf h H c, k < (H c).es.length) (c : Nat) :
    Uniform2752.Top.Batch Node :=
  if hc : 2 ≤ c ∧ c < 824 then
    { nodes := dedupNodes h T H c
      out := mapBounded (H c).es.length (preOutOf h H c) (hbnd c hc.1 hc.2) (psiPos h T H c)
      source := dedupSourceOf h T H c }
  else
    { nodes := []
      out := []
      source := fun _ => (0, 0) }

def bDedup (h : Hash) (T : List (Node × Node × Node)) : Nat → Uniform2752.Top.Batch Node :=
  bDedupOf h T (cleanHeap h T) (fun _ hc2 hc824 => preOutOf_bounds h T hc2 hc824)

theorem findIdx_eq_some_info {α : Type} (P : α → Bool) :
    ∀ {l : List α} {k : Nat}, l.findIdx? P = some k → ∃ hk : k < l.length, P (l[k]'hk) = true
  | [], _, h => by cases h
  | a :: as, k, h => by
    simp only [List.findIdx?_cons] at h
    by_cases ha : P a = true
    · simp only [ha, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨Nat.zero_lt_succ _, ha⟩
    · have hfalse : P a = false := Bool.eq_false_iff.mpr ha
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨j, hj, rfl⟩ := h
      obtain ⟨hj_lt, hPj⟩ := findIdx_eq_some_info P hj
      exact ⟨Nat.succ_lt_succ hj_lt, hPj⟩

theorem dedupSourceOf_psiPos (h : Hash) (T : List (Node × Node × Node)) (H : Heap) {c : Nat}
    (hc412 : c < 412) (dc : DoneAt h T H c) {k : Nat}
    (hk : k < (H c).es.length)
    (hq_uniq : ∀ {k' : Nat} (_ : k' < (H c).es.length)
      (hk'_q : k' < (nodeQueries T H c).length) (hk_q : k < (nodeQueries T H c).length),
      (nodeQueries T H c)[k']'hk'_q = (nodeQueries T H c)[k]'hk_q → k' = k) :
    ∃ (hli : ((H c).es[k]'hk).li < (H (2 * c)).es.length)
      (hri : ((H c).es[k]'hk).ri < (H (2 * c + 1)).es.length),
      dedupSourceOf h T H c (psiPos h T H c k hk) =
        ((psiPos h T H (2 * c) ((H c).es[k]'hk).li hli).val,
         (psiPos h T H (2 * c + 1) ((H c).es[k]'hk).ri hri).val) := by
  unfold DoneAt at dc
  rw [if_neg (by omega : ¬ 412 ≤ c)] at dc
  obtain ⟨⟨hli, hri, _⟩, _⟩ := dc.2.1 _ (List.getElem_mem hk)
  refine ⟨hli, hri, ?_⟩
  unfold dedupSourceOf
  rw [if_pos hc412]
  dsimp only
  have hk_q : k < (nodeQueries T H c).length := by rwa [nodeQueries_length]
  let q := (nodeQueries T H c)[k]'hk_q
  have hq_get : (dedupQueries T H c).get
      ((psiPos h T H c k hk).cast (List.length_map _)) = q :=
    get_memPos (dedupQueries T H c) q _
  rw [hq_get]
  cases hf : (nodeQueries T H c).findIdx? (· == q) with
  | none =>
    have hfalse := (List.findIdx?_eq_none_iff.mp hf) q (List.getElem_mem hk_q)
    simp at hfalse
  | some k' =>
    obtain ⟨hk'_q, hbeq⟩ := findIdx_eq_some_info (· == q) hf
    have hk' : k' < (H c).es.length := by rwa [← nodeQueries_length T H c]
    have heq_k : k' = k := hq_uniq hk' hk'_q hk_q (beq_iff_eq.mp hbeq)
    subst heq_k
    dsimp only
    rw [dif_pos hk, dif_pos ⟨hli, hri⟩]

theorem dedupSource_psiPos (h : Hash) (T : List (Node × Node × Node)) {c : Nat}
    (hc2 : 2 ≤ c) (hc412 : c < 412) {k : Nat}
    (hk_pre : k ∈ preOutOf h (cleanHeap h T) c)
    (hk : k < ((cleanHeap h T c).es).length) :
    ∃ (hli : ((cleanHeap h T c).es[k]'hk).li < (cleanHeap h T (2 * c)).es.length)
      (hri : ((cleanHeap h T c).es[k]'hk).ri < (cleanHeap h T (2 * c + 1)).es.length),
      dedupSource h T c (psiPos h T (cleanHeap h T) c k hk) =
        ((psiPos h T (cleanHeap h T) (2 * c) ((cleanHeap h T c).es[k]'hk).li hli).val,
         (psiPos h T (cleanHeap h T) (2 * c + 1) ((cleanHeap h T c).es[k]'hk).ri hri).val) :=
  dedupSourceOf_psiPos h T (cleanHeap h T) hc412 (cleanHeap_done h T c hc2 (by omega)) hk
    (fun hk' _ _ hqe => cleanHeap_preOut_query_unique h T hc2 (by omega) hk_pre hk' hqe)

/-! ### `loneP` equivalence, `Pass`, root miss, slot embedding, and prefix-independence -/

theorem dedup_count_one_iff_of (h : Hash) (T : List (Node × Node × Node)) (H : Heap) {c k : Nat}
    (dc : DoneAt h T H c)
    (hk : k < (H c).es.length)
    (hpsi_uniq : ∀ {k' : Nat} (hk' : k' < (H c).es.length),
      psiPos h T H c k' hk' = psiPos h T H c k hk → k' = k) :
    ((dedupNodes h T H c).count
      ((dedupNodes h T H c).get (psiPos h T H c k hk)) == 1) =
      (((H c).es.map Ent.v).count (((H c).es.getD k default).v) == 1) := by
  let vs := (H c).es.map Ent.v
  let p := psiPos h T H c k hk
  have hk_vs : k < vs.length := by simpa [vs] using hk
  have hv1 : (dedupNodes h T H c).get p = atE (H c).es k :=
    dedupNodes_get_psiPos_of h T H dc hk
  have hv2 : ((H c).es.getD k default).v = vs.get ⟨k, hk_vs⟩ := by
    rw [List.getD_eq_getElem _ _ hk]
    simp [vs]
  have hv3 : vs.get ⟨k, hk_vs⟩ = atE (H c).es k := by
    rw [atE_eq_getElem hk]
    simp [vs]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, hv2]
  rw [count_eq_one_iff_unique (dedupNodes h T H c) p, count_eq_one_iff_unique vs ⟨k, hk_vs⟩]
  constructor
  · intro hp_uniq ⟨k', hk'_vs⟩ heq_v
    have hk' : k' < (H c).es.length := by simpa [vs] using hk'_vs
    have hp'_val : (dedupNodes h T H c).get (psiPos h T H c k' hk') =
        (dedupNodes h T H c).get p := by
      rw [dedupNodes_get_psiPos_of h T H dc hk', hv1, ← hv3, ← heq_v, atE_eq_getElem hk']
      simp [vs]
    exact Fin.ext (hpsi_uniq hk' (hp_uniq _ hp'_val))
  · intro hk_uniq p' heq_v
    let p'_q : Fin (dedupQueries T H c).length := p'.cast (List.length_map _)
    let q' := (dedupQueries T H c).get p'_q
    have hq'_mem : q' ∈ nodeQueries T H c :=
      (mem_dedupQ _ _).mp (List.get_mem (dedupQueries T H c) p'_q)
    obtain ⟨⟨k', hk'_q⟩, hq'_eq⟩ := List.mem_iff_get.mp hq'_mem
    have hk' : k' < (H c).es.length := by rwa [← nodeQueries_length T H c]
    have hpsi_p' : psiPos h T H c k' hk' = p' := by
      apply Fin.ext
      have hmp : memPos (dedupQueries T H c) ((nodeQueries T H c)[k']'hk'_q)
            ((mem_dedupQ _ _).mpr (List.getElem_mem hk'_q)) = p'_q := by
        have eq_mp : memPos (dedupQueries T H c) ((nodeQueries T H c)[k']'hk'_q)
              ((mem_dedupQ _ _).mpr (List.getElem_mem hk'_q)) =
            memPos (dedupQueries T H c) ((dedupQueries T H c).get p'_q)
              (List.get_mem _ p'_q) := by
          congr 1
        exact eq_mp.trans (memPos_get_of_nodup (dedupQ_nodup _) p'_q)
      exact (congrArg Fin.val hmp).trans (by dsimp only [p'_q]; cases p'; rfl)
    have hv_k' : vs.get ⟨k', by simpa [vs] using hk'⟩ = vs.get ⟨k, hk_vs⟩ := by
      rw [hv3, ← hv1, ← heq_v, ← hpsi_p', dedupNodes_get_psiPos_of h T H dc hk',
        atE_eq_getElem hk']
      simp [vs]
    have eq_k : k' = k := congrArg Fin.val (hk_uniq _ hv_k')
    subst eq_k
    exact hpsi_p'.symm

theorem dedup_count_one_iff (h : Hash) (T : List (Node × Node × Node)) {c : Nat}
    (hc2 : 2 ≤ c) (hc824 : c < 824) {k : Nat}
    (hk_pre : k ∈ preOutOf h (cleanHeap h T) c)
    (hk : k < ((cleanHeap h T c).es).length) :
    ((dedupNodes h T (cleanHeap h T) c).count
      ((dedupNodes h T (cleanHeap h T) c).get (psiPos h T (cleanHeap h T) c k hk)) == 1) =
      ((((cleanHeap h T c).es).map Ent.v).count (((cleanHeap h T c).es.getD k default).v) == 1) :=
  dedup_count_one_iff_of h T (cleanHeap h T) (cleanHeap_done h T c hc2 hc824) hk
    (fun hk' heq => psiPos_unique_on_preOut h T hc2 hc824 hk_pre hk hk' heq)

structure HeapDedupReady (h : Hash) (T : List (Node × Node × Node)) (H : Heap) : Prop where
  done : ∀ c, 2 ≤ c → c < 824 → DoneAt h T H c
  pre_bnd : ∀ c, 2 ≤ c → c < 824 → ∀ k ∈ preOutOf h H c, k < (H c).es.length
  use_eq : ∀ c, 2 ≤ c → c < 824 → (H c).use = loneB (H c).es (preOutOf h H c)
  tip_q : ∀ c, 412 ≤ c → c < 824 →
    (nodeQueries T H c).Nodup ∧ (nodeQueries T H c).length = 5
  join_map : ∀ c, 2 ≤ c → c < 412 →
    (preOutOf h H c).map (entPair (H c).es) =
      (pairsB c (H (2 * c)).es (H (2 * c + 1)).es (H (2 * c)).use (H (2 * c + 1)).use).take (capAt c)
  pairs_nd : ∀ c, 2 ≤ c → c < 412 → ((H c).es.map pairOfEnt).Nodup

theorem cleanHeap_dedupReady (h : Hash) (T : List (Node × Node × Node)) :
    HeapDedupReady h T (cleanHeap h T) where
  done c hc2 hc824 := cleanHeap_done h T c hc2 hc824
  pre_bnd _ hc2 hc824 := preOutOf_bounds h T hc2 hc824
  use_eq _ hc2 hc824 := cleanHeap_use_eq_loneB h T hc2 hc824
  tip_q _ htip hc824 := cleanHeap_tip_queries_nodup h T htip hc824
  join_map _ hc2 hc412 := (cleanHeap_join_unpack h T hc2 hc412).2.2
  pairs_nd _ hc2 hc412 := cleanHeap_pairs_nodup h T hc2 hc412

theorem HeapDedupReady.preOut_query_unique {h : Hash} {T : List (Node × Node × Node)} {H : Heap}
    (hr : HeapDedupReady h T H) {c : Nat} (hc2 : 2 ≤ c) (hc824 : c < 824)
    {k k' : Nat} (hk_pre : k ∈ preOutOf h H c) (hk' : k' < (H c).es.length)
    (hk_q : k < (nodeQueries T H c).length) (hk'_q : k' < (nodeQueries T H c).length)
    (heq : (nodeQueries T H c)[k']'hk'_q = (nodeQueries T H c)[k]'hk_q) :
    k' = k :=
  preOut_query_unique_of h T H hc2 (hr.pre_bnd c hc2 hc824) (hr.done c hc2 hc824)
    (fun htip => (hr.tip_q c htip hc824).1)
    (fun hc412 => hr.join_map c hc2 hc412)
    (fun hc412 => hr.pairs_nd c hc2 hc412)
    (fun hc412 _ _ hu hu' hv => by
      rw [hr.use_eq (2 * c) (by omega) (by omega)] at hu
      exact use_val_unique_of _ _ (hr.pre_bnd (2 * c) (by omega) (by omega)) hu hu' hv)
    (fun hc412 _ _ hu hu' hv => by
      rw [hr.use_eq (2 * c + 1) (by omega) (by omega)] at hu
      exact use_val_unique_of _ _ (hr.pre_bnd (2 * c + 1) (by omega) (by omega)) hu hu' hv)
    hk_pre hk' hk_q hk'_q heq

theorem bDedupOf_loneP (h : Hash) (T : List (Node × Node × Node)) (H : Heap)
    (hr : HeapDedupReady h T H) {c : Nat} (hc2 : 2 ≤ c) (hc824 : c < 824) :
    ∃ (huse : ∀ u ∈ (H c).use, u < (H c).es.length)
      (heq_len : (bDedupOf h T H hr.pre_bnd c).nodes.length = (dedupNodes h T H c).length),
      (bDedupOf h T H hr.pre_bnd c).loneP =
        mapBounded (H c).es.length (H c).use huse
          (fun u hu => (psiPos h T H c u hu).cast heq_len.symm) := by
  have huse : ∀ u ∈ (H c).use, u < (H c).es.length := by
    rw [hr.use_eq c hc2 hc824]
    intro u hu
    exact hr.pre_bnd c hc2 hc824 u (List.mem_filter.mp hu).1
  have hb : bDedupOf h T H hr.pre_bnd c =
      { nodes := dedupNodes h T H c
        out := mapBounded (H c).es.length (preOutOf h H c)
          (hr.pre_bnd c hc2 hc824) (psiPos h T H c)
        source := dedupSourceOf h T H c } := by
    unfold bDedupOf; rw [dif_pos ⟨hc2, hc824⟩]
  have heq_len : (bDedupOf h T H hr.pre_bnd c).nodes.length = (dedupNodes h T H c).length := by
    rw [hb]
  refine ⟨huse, heq_len, list_fin_eq_of_map_val ?_⟩
  have h1 := congrArg (fun B : Uniform2752.Top.Batch Node => B.loneP.map Fin.val) hb
  rw [h1]
  dsimp only [Uniform2752.Top.Batch.loneP]
  rw [mapBounded_filter (H c).es.length
    (fun j => (dedupNodes h T H c).count ((dedupNodes h T H c).get j) == 1)
    (fun k => ((H c).es.map Ent.v).count (((H c).es.getD k default).v) == 1)
    (preOutOf h H c) (hr.pre_bnd c hc2 hc824) (psiPos h T H c)
    (fun k hk_pre hk => dedup_count_one_iff_of h T H (hr.done c hc2 hc824) hk
      (fun hk' heq => psiPos_unique_on_preOut_of h T H hk hk'
        (fun hq1 hq2 hqe => hr.preOut_query_unique hc2 hc824 hk_pre hk' hq1 hq2 hqe) heq))]
  rw [mapBounded_map, mapBounded_map]
  simp only [fin_cast_val]
  have huse_eq : (preOutOf h H c).filter
      (fun k => ((H c).es.map Ent.v).count (((H c).es.getD k default).v) == 1) = (H c).use :=
    (hr.use_eq c hc2 hc824).symm
  have aux_eq : ∀ (ks1 ks2 : List Nat) (_ : ks1 = ks2)
      (h1 : ∀ u ∈ ks1, u < (H c).es.length)
      (h2 : ∀ u ∈ ks2, u < (H c).es.length),
      mapBounded (H c).es.length ks1 h1 (fun u hu => (psiPos h T H c u hu).val) =
      mapBounded (H c).es.length ks2 h2 (fun u hu => (psiPos h T H c u hu).val) := by
    intro ks1 ks2 eks h1 h2
    subst eks
    exact mapBounded_irrel _ _ h1 h2 _
  exact aux_eq _ _ huse_eq _ huse

theorem bDedup_loneP (h : Hash) (T : List (Node × Node × Node)) {c : Nat}
    (hc2 : 2 ≤ c) (hc824 : c < 824) :
    ∃ (huse : ∀ u ∈ (cleanHeap h T c).use, u < (cleanHeap h T c).es.length)
      (heq_len : (bDedup h T c).nodes.length = (dedupNodes h T (cleanHeap h T) c).length),
      (bDedup h T c).loneP =
        mapBounded (cleanHeap h T c).es.length (cleanHeap h T c).use huse
          (fun u hu => (psiPos h T (cleanHeap h T) c u hu).cast heq_len.symm) :=
  bDedupOf_loneP h T (cleanHeap h T) (cleanHeap_dedupReady h T) hc2 hc824

theorem pairsP_eq_mapPairsBounded {BL BR : Nat} {R : Type} [DecidableEq R]
    (label : Node → R) (lB rB : Uniform2752.Top.Batch Node)
    (j : Nat) (le re : List Ent)
    (L : List Nat) (hL : ∀ x ∈ L, x < BL) (fL : (x : Nat) → x < BL → lB.Pos)
    (R' : List Nat) (hR : ∀ y ∈ R', y < BR) (fR : (y : Nat) → y < BR → rB.Pos)
    (el : lB.loneP = mapBounded BL L hL fL)
    (er : rB.loneP = mapBounded BR R' hR fR)
    (hag : ∀ x ∈ L, ∀ (hx : x < BL), ∀ y ∈ R', ∀ (hy : y < BR),
      (label (lB.nodes.get (fL x hx)) == label (rB.nodes.get (fR y hy))) =
        agree j (atE le x) (atE re y)) :
    Uniform2752.Top.Batch.pairsP label lB rB =
      mapPairsBounded BL BR (pairsB j le re L R')
        (fun p hp => by
          unfold pairsB at hp
          obtain ⟨x, mx, my⟩ := List.mem_flatMap.mp hp
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp my
          exact ⟨hL x mx, hR y (List.mem_filter.mp hy).1⟩)
        fL fR := by
  unfold Uniform2752.Top.Batch.pairsP
  rw [el, er]
  clear el er
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [mapBounded, List.flatMap_cons, pairsB]
    have hx := hL x (List.mem_cons_self ..)
    have hfilt := mapBounded_filter BR
      (fun pR => label (lB.nodes.get (fL x hx)) == label (rB.nodes.get pR))
      (fun y => agree j (atE le x) (atE re y))
      R' hR fR (fun y my hy => hag x (List.mem_cons_self ..) hx y my hy)
    rw [hfilt, mapBounded_map]
    have hhead :
        ∀ (ys : List Nat) (hys : ∀ y ∈ ys, y < BR),
          mapBounded BR ys hys (fun y hy => (fL x hx, fR y hy)) =
            mapPairsBounded BL BR (ys.map fun y => (x, y))
              (fun p hp => by
                obtain ⟨y, my, rfl⟩ := List.mem_map.mp hp
                exact ⟨hx, hys y my⟩)
              fL fR := by
      intro ys
      induction ys with
      | nil => intros; rfl
      | cons y ys' ihy =>
        intro hys
        simp only [mapBounded, List.map_cons, mapPairsBounded]
        exact congrArg (_ :: ·) (ihy _)
    rw [hhead]
    rw [ih (fun x' mx' => hL x' (List.mem_cons_of_mem _ mx'))
      (fun x' mx' hx' y my hy => hag x' (List.mem_cons_of_mem _ mx') hx' y my hy)]
    rw [mapPairsBounded_append]
    congr 1

theorem bDedupOf_pairsP (h : Hash) (T : List (Node × Node × Node)) (H : Heap)
    (hr : HeapDedupReady h T H) (i : Uniform2752.Top.Site) :
    let j := i.val + 1
    ∃ (hbnd : ∀ p ∈ pairsB j (H (2 * j)).es (H (2 * j + 1)).es (H (2 * j)).use (H (2 * j + 1)).use,
        p.1 < (H (2 * j)).es.length ∧ p.2 < (H (2 * j + 1)).es.length)
      (hl_len : (bDedupOf h T H hr.pre_bnd (2 * j)).nodes.length = (dedupNodes h T H (2 * j)).length)
      (hr_len : (bDedupOf h T H hr.pre_bnd (2 * j + 1)).nodes.length =
        (dedupNodes h T H (2 * j + 1)).length),
      Uniform2752.Top.Batch.pairsP (siteLabels i)
          (bDedupOf h T H hr.pre_bnd (2 * j)) (bDedupOf h T H hr.pre_bnd (2 * j + 1)) =
        mapPairsBounded (H (2 * j)).es.length (H (2 * j + 1)).es.length
          (pairsB j (H (2 * j)).es (H (2 * j + 1)).es (H (2 * j)).use (H (2 * j + 1)).use) hbnd
          (fun x hx => (psiPos h T H (2 * j) x hx).cast hl_len.symm)
          (fun y hy => (psiPos h T H (2 * j + 1) y hy).cast hr_len.symm) := by
  let j := i.val + 1
  have hj412 : j < 412 := by have := i.isLt; omega
  obtain ⟨huseL, hl_len, elL⟩ := bDedupOf_loneP h T H hr (c := 2 * j) (by omega) (by omega)
  obtain ⟨huseR, hr_len, elR⟩ := bDedupOf_loneP h T H hr (c := 2 * j + 1) (by omega) (by omega)
  have hbL : (bDedupOf h T H hr.pre_bnd (2 * j)).nodes = dedupNodes h T H (2 * j) := by
    unfold bDedupOf; rw [dif_pos ⟨by omega, by omega⟩]
  have hbR : (bDedupOf h T H hr.pre_bnd (2 * j + 1)).nodes = dedupNodes h T H (2 * j + 1) := by
    unfold bDedupOf; rw [dif_pos ⟨by omega, by omega⟩]
  have getL : ∀ (x : Nat) (hx : x < (H (2 * j)).es.length),
      (bDedupOf h T H hr.pre_bnd (2 * j)).nodes.get ((psiPos h T H (2 * j) x hx).cast hl_len.symm) =
        atE (H (2 * j)).es x := by
    intro x hx
    simp only [List.get_eq_getElem, hbL, fin_cast_val]
    exact dedupNodes_get_psiPos_of h T H (hr.done (2 * j) (by omega) (by omega)) hx
  have getR : ∀ (y : Nat) (hy : y < (H (2 * j + 1)).es.length),
      (bDedupOf h T H hr.pre_bnd (2 * j + 1)).nodes.get
          ((psiPos h T H (2 * j + 1) y hy).cast hr_len.symm) =
        atE (H (2 * j + 1)).es y := by
    intro y hy
    simp only [List.get_eq_getElem, hbR, fin_cast_val]
    exact dedupNodes_get_psiPos_of h T H (hr.done (2 * j + 1) (by omega) (by omega)) hy
  have hbnd : ∀ p ∈ pairsB j (H (2 * j)).es (H (2 * j + 1)).es (H (2 * j)).use (H (2 * j + 1)).use,
      p.1 < (H (2 * j)).es.length ∧ p.2 < (H (2 * j + 1)).es.length := by
    intro p hp
    have po := pairsB_pairOkB j _ _ huseL huseR p hp
    exact ⟨po.1, po.2.1⟩
  refine ⟨hbnd, hl_len, hr_len, ?_⟩
  rw [pairsP_eq_mapPairsBounded (siteLabels i)
    (bDedupOf h T H hr.pre_bnd (2 * j)) (bDedupOf h T H hr.pre_bnd (2 * j + 1))
    j (H (2 * j)).es (H (2 * j + 1)).es (H (2 * j)).use huseL _ (H (2 * j + 1)).use huseR _
    elL elR (fun x _ hx y _ hy => by rw [getL, getR, siteLabels_beq_iff_agree])]

def pairPsiOf (h : Hash) (T : List (Node × Node × Node)) (H : Heap) (j : Nat)
    (p : Nat × Nat) : Nat × Nat :=
  if hp : p.1 < (H (2 * j)).es.length ∧ p.2 < (H (2 * j + 1)).es.length then
    ((psiPos h T H (2 * j) p.1 hp.1).val,
     (psiPos h T H (2 * j + 1) p.2 hp.2).val)
  else (0, 0)

theorem bDedupOf_pass (h : Hash) (T : List (Node × Node × Node)) (H : Heap)
    (hr : HeapDedupReady h T H) :
    Uniform2752.Top.Pass siteLabels (bDedupOf h T H hr.pre_bnd) where
  leaves := by
    intro j htip hj824
    obtain ⟨hnd, hlen5⟩ := hr.tip_q j htip hj824
    have hdedup : dedupQueries T H j = nodeQueries T H j := dedupQ_of_nodup hnd
    have hlen_es : (H j).es.length = 5 := by
      rw [← nodeQueries_length T H j, hlen5]
    have hb : bDedupOf h T H hr.pre_bnd j =
        { nodes := dedupNodes h T H j
          out := mapBounded (H j).es.length (preOutOf h H j)
            (hr.pre_bnd j (by omega) hj824) (psiPos h T H j)
          source := dedupSourceOf h T H j } := by
      unfold bDedupOf; rw [dif_pos ⟨by omega, hj824⟩]
    rw [hb]
    dsimp only
    have hnodes_len : (dedupNodes h T H j).length = 5 := by
      simp [dedupNodes, hdedup, hlen5]
    refine ⟨hnodes_len, ?_⟩
    have hpre : preOutOf h H j = List.range 5 := by
      unfold preOutOf; rw [if_pos htip, hlen_es]
    apply List.ext_getElem
    · rw [mapBounded_length, hpre, List.length_range, List.length_finRange, hnodes_len]
    · intro k hk1 hk2
      apply Fin.ext
      rw [List.getElem_finRange]
      have hpsi_val : ∀ (m : Nat) (hm : m < (H j).es.length),
          (psiPos h T H j m hm).val = m := by
        intro m hm
        have hm_dq : m < (dedupQueries T H j).length := by
          rw [hdedup, nodeQueries_length]; exact hm
        have hm_q : m < (nodeQueries T H j).length := by
          rwa [nodeQueries_length]
        have eq_mp : memPos (dedupQueries T H j)
            ((nodeQueries T H j)[m]'hm_q)
            ((mem_dedupQ _ _).mpr (List.getElem_mem hm_q)) =
              ⟨m, hm_dq⟩ := by
          have eq1 : memPos (dedupQueries T H j)
              ((nodeQueries T H j)[m]'hm_q)
              ((mem_dedupQ _ _).mpr (List.getElem_mem hm_q)) =
            memPos (dedupQueries T H j)
              ((dedupQueries T H j).get ⟨m, hm_dq⟩)
              (List.get_mem _ _) := by
            congr 1
            simp [List.get_eq_getElem, hdedup]
          exact eq1.trans (memPos_get_of_nodup (dedupQ_nodup _) ⟨m, hm_dq⟩)
        have hv := congrArg Fin.val eq_mp
        simp only [psiPos]
        exact hv
      have hmap_val : (mapBounded (H j).es.length (preOutOf h H j)
          (hr.pre_bnd j (by omega) hj824) (psiPos h T H j)).map Fin.val =
            List.range 5 := by
        rw [mapBounded_map]
        have aux : ∀ (ks : List Nat) (hks : ∀ x ∈ ks, x < (H j).es.length),
            mapBounded (H j).es.length ks hks
              (fun x hx => (psiPos h T H j x hx).val) = ks := by
          intro ks
          induction ks with
          | nil => intros; rfl
          | cons x xs ih =>
            intro hks
            simp only [mapBounded, hpsi_val x (hks x (List.mem_cons_self ..))]
            exact congrArg (x :: ·) (ih _)
        rw [aux, hpre]
      have hget := congrArg (fun l : List Nat => l[k]?) hmap_val
      rw [List.getElem?_map, List.getElem?_eq_getElem hk1, Option.map_some] at hget
      have hk5 : k < 5 := by
        rw [mapBounded_length, hpre, List.length_range] at hk1; exact hk1
      rw [List.getElem?_eq_getElem (by simpa using hk5), List.getElem_range] at hget
      exact Option.some.inj hget
  records := by
    intro i _
    let j := i.val + 1
    have hj2 : 2 ≤ j := by omega
    have hj412 : j < 412 := by have := i.isLt; omega
    dsimp only
    obtain ⟨hbndP, hl_len, hr_len, hpairs⟩ := bDedupOf_pairsP h T H hr i
    have htarget : (Uniform2752.Top.spec i).target = capAt j := by
      unfold capAt Uniform2752.Top.cap Uniform2752.Top.spec
      rw [if_pos hj412]
    unfold Uniform2752.Top.Batch.clipped
    rw [hpairs, htarget, mapPairsBounded_take]
    have hb : bDedupOf h T H hr.pre_bnd j =
        { nodes := dedupNodes h T H j
          out := mapBounded (H j).es.length (preOutOf h H j)
            (hr.pre_bnd j hj2 (by omega)) (psiPos h T H j)
          source := dedupSourceOf h T H j } := by
      unfold bDedupOf; rw [dif_pos ⟨hj2, by omega⟩]
    rw [hb]
    dsimp only
    rw [mapBounded_map]
    have mapEq := hr.join_map j hj2 hj412
    have lhs_eq :
        mapBounded (H j).es.length (preOutOf h H j)
          (hr.pre_bnd j hj2 (by omega))
          (fun k hk => dedupSourceOf h T H j (psiPos h T H j k hk)) =
        ((preOutOf h H j).map (entPair (H j).es)).map (pairPsiOf h T H j) := by
      rw [List.map_map]
      refine mapBounded_eq_map_of (H j).es.length (preOutOf h H j)
        (hr.pre_bnd j hj2 (by omega)) _ _ fun k hk_pre hk => ?_
      obtain ⟨hli, hri, hsrc⟩ := dedupSourceOf_psiPos h T H hj412
        (hr.done j hj2 (by omega)) hk
        (fun hk' hq1 hq2 hqe => hr.preOut_query_unique hj2 (by omega) hk_pre hk' hq2 hq1 hqe)
      rw [hsrc]
      simp only [Function.comp_apply, entPair, List.getD_eq_getElem _ _ hk, pairPsiOf]
      rw [dif_pos ⟨hli, hri⟩]
    have rhs_eq :
        (mapPairsBounded (H (2 * j)).es.length (H (2 * j + 1)).es.length
          ((pairsB j (H (2 * j)).es (H (2 * j + 1)).es
            (H (2 * j)).use (H (2 * j + 1)).use).take (capAt j))
          (fun p mp => hbndP p (List.mem_of_mem_take mp))
          (fun x hx => (psiPos h T H (2 * j) x hx).cast hl_len.symm)
          (fun y hy => (psiPos h T H (2 * j + 1) y hy).cast hr_len.symm)).map
          (fun p => (p.1.val, p.2.val)) =
        ((pairsB j (H (2 * j)).es (H (2 * j + 1)).es
          (H (2 * j)).use (H (2 * j + 1)).use).take (capAt j)).map (pairPsiOf h T H j) := by
      refine mapPairsBounded_map_eq _ _ _ (pairPsiOf h T H j) _ _ _ _ fun p _ hp1 hp2 => ?_
      simp only [fin_cast_val, pairPsiOf]
      rw [dif_pos ⟨hp1, hp2⟩]
    rw [lhs_eq, rhs_eq, mapEq]

/-- `bDedup h T` satisfies `Uniform2752.Top.Pass siteLabels`. -/
theorem bDedup_pass (h : Hash) (T : List (Node × Node × Node)) :
    Uniform2752.Top.Pass siteLabels (bDedup h T) :=
  bDedupOf_pass h T (cleanHeap h T) (cleanHeap_dedupReady h T)

theorem bDedupOf_root_miss (h : Hash) (T : List (Node × Node × Node)) (H : Heap)
    (hr : HeapDedupReady h T H) :
    rootPick H = none ↔
      (Uniform2752.Top.Batch.pairsP (siteLabels 0)
        (bDedupOf h T H hr.pre_bnd 2) (bDedupOf h T H hr.pre_bnd 3)).head? = none := by
  obtain ⟨hbnd, hl_len, hr_len, hpairs⟩ := bDedupOf_pairsP h T H hr 0
  have hpairs0 : Uniform2752.Top.Batch.pairsP (siteLabels 0)
      (bDedupOf h T H hr.pre_bnd 2) (bDedupOf h T H hr.pre_bnd 3) =
      mapPairsBounded (H 2).es.length (H 3).es.length
        (pairsB 1 (H 2).es (H 3).es (H 2).use (H 3).use) hbnd
        (fun x hx => (psiPos h T H 2 x hx).cast hl_len.symm)
        (fun y hy => (psiPos h T H 3 y hy).cast hr_len.symm) := hpairs
  unfold rootPick
  rw [Option.map_eq_none_iff, List.head?_eq_none_iff, List.head?_eq_none_iff, hpairs0]
  exact (mapPairsBounded_eq_nil_iff _ _ _ hbnd _ _).symm

/-- Root miss equivalence between `rootPick (cleanHeap h T)` and `bDedup h T`. -/
theorem bDedup_root_miss (h : Hash) (T : List (Node × Node × Node)) :
    rootPick (cleanHeap h T) = none ↔
      (Uniform2752.Top.Batch.pairsP (siteLabels 0) (bDedup h T 2) (bDedup h T 3)).head? = none :=
  bDedupOf_root_miss h T (cleanHeap h T) (cleanHeap_dedupReady h T)

/-- Injective query embedding for `(bDedup h T c).Pos`. -/
def bDedup_slotQuery (h : Hash) (T : List (Node × Node × Node)) (c : Nat) :
    (bDedup h T c).Pos ↪ Query :=
  if hc : 2 ≤ c ∧ c < 824 then
    have hlen : (bDedup h T c).nodes.length = (dedupQueries T (cleanHeap h T) c).length := by
      unfold bDedup bDedupOf; rw [dif_pos hc]; simp [dedupNodes]
    { toFun := fun p => (dedupQueries T (cleanHeap h T) c).get (p.cast hlen)
      inj' := fun p1 p2 heq => by
        have eq := nodup_get_inj (dedupQ_nodup _) heq
        exact Fin.ext (by
          have hv := congrArg Fin.val eq
          simpa only [fin_cast_val] using hv) }
  else
    have hlen0 : (bDedup h T c).nodes.length = 0 := by
      unfold bDedup bDedupOf; rw [dif_neg hc]; rfl
    { toFun := fun p => (p.cast hlen0).elim0
      inj' := fun p _ _ => (p.cast hlen0).elim0 }

theorem bDedup_slotQuery_scanNode (h : Hash) (T : List (Node × Node × Node)) {c : Nat}
    (hc2 : 2 ≤ c) (hc824 : c < 824) (p : (bDedup h T c).Pos) :
    scanNode (bDedup_slotQuery h T c p) = some c := by
  unfold bDedup_slotQuery
  rw [dif_pos ⟨hc2, hc824⟩]
  dsimp only
  exact cleanHeap_query_scanNode h T hc2 hc824
    ((mem_dedupQ _ _).mp (List.get_mem _ _))

theorem bDedup_slotQuery_mem_Dscan (h : Hash) (T : List (Node × Node × Node)) {c : Nat}
    (hc2 : 2 ≤ c) (hc824 : c < 824) (p : (bDedup h T c).Pos) :
    bDedup_slotQuery h T c p ∈ Tape.Dscan := by
  unfold bDedup_slotQuery
  rw [dif_pos ⟨hc2, hc824⟩]
  dsimp only
  exact cleanHeap_query_mem_Dscan h T hc2 hc824
    ((mem_dedupQ _ _).mp (List.get_mem _ _))

theorem bDedup_slotQuery_eq_get (h : Hash) (T : List (Node × Node × Node)) {c : Nat}
    (hc2 : 2 ≤ c) (hc824 : c < 824) (p : (bDedup h T c).Pos) :
    ∃ hp : p.val < (dedupQueries T (cleanHeap h T) c).length,
      bDedup_slotQuery h T c p = (dedupQueries T (cleanHeap h T) c)[p.val]'hp := by
  have hlen : (bDedup h T c).nodes.length = (dedupQueries T (cleanHeap h T) c).length := by
    unfold bDedup bDedupOf; rw [dif_pos ⟨hc2, hc824⟩]; simp [dedupNodes]
  refine ⟨hlen ▸ p.isLt, ?_⟩
  unfold bDedup_slotQuery
  rw [dif_pos ⟨hc2, hc824⟩]
  simp [List.get_eq_getElem]

theorem bDedup_nodes_get (h : Hash) (T : List (Node × Node × Node)) {c : Nat}
    (hc2 : 2 ≤ c) (hc824 : c < 824) (p : (bDedup h T c).Pos) :
    (bDedup h T c).nodes.get p = merkleNodeOf (h (bDedup_slotQuery h T c p)) := by
  obtain ⟨_, hq⟩ := bDedup_slotQuery_eq_get h T hc2 hc824 p
  rw [hq]
  have hb : (bDedup h T c).nodes = dedupNodes h T (cleanHeap h T) c := by
    unfold bDedup bDedupOf; rw [dif_pos ⟨hc2, hc824⟩]
  simp [List.get_eq_getElem, hb, dedupNodes]

theorem bDedup_nodes_length (h : Hash) (T : List (Node × Node × Node)) {c : Nat}
    (hc2 : 2 ≤ c) (hc824 : c < 824) :
    (bDedup h T c).nodes.length = (dedupQueries T (cleanHeap h T) c).length := by
  unfold bDedup bDedupOf
  rw [dif_pos ⟨hc2, hc824⟩]
  simp [dedupNodes]

theorem bDedup_nodes_length_le (h : Hash) (T : List (Node × Node × Node)) {c : Nat}
    (hc2 : 2 ≤ c) (hc824 : c < 824) :
    (bDedup h T c).nodes.length ≤ bnd c := by
  have hb : (bDedup h T c).nodes = dedupNodes h T (cleanHeap h T) c := by
    unfold bDedup bDedupOf; rw [dif_pos ⟨hc2, hc824⟩]
  rw [hb]
  simp only [dedupNodes, List.length_map, dedupQueries]
  exact (dedupQ_length_le _).trans
    (by rw [nodeQueries_length]; exact cleanHeap_es_le_bnd h T hc2 hc824)

/-- Prefix-independence of `dedupQueries` and `(bDedup h T c).out.map Fin.val` at any child
`c ∈ {2 * j, 2 * j + 1}` of join `1 ≤ j < 412`. -/
theorem bDedup_prefix_indep {h₁ h₂ : Hash} (T : List (Node × Node × Node))
    {j c : Nat} (hj1 : 1 ≤ j) (hj412 : j < 412) (hc : c = 2 * j ∨ c = 2 * j + 1)
    (hag : ∀ q, (∃ d, 4 * j ≤ d ∧ d < 824 ∧ scanNode q = some d) → h₁ q = h₂ q) :
    dedupQueries T (cleanHeap h₁ T) c = dedupQueries T (cleanHeap h₂ T) c ∧
      (bDedup h₁ T c).nodes.length = (bDedup h₂ T c).nodes.length ∧
      ((bDedup h₁ T c).out).map Fin.val = ((bDedup h₂ T c).out).map Fin.val := by
  have hc2 : 2 ≤ c := by omega
  have hc824 : c < 824 := by omega
  obtain ⟨eqQ, eqOut⟩ := cleanHeap_queries_preOut_congr T hj1 hj412 hc hag
  have eqDQ : dedupQueries T (cleanHeap h₁ T) c = dedupQueries T (cleanHeap h₂ T) c := by
    simp [dedupQueries, eqQ]
  have hb1 : bDedup h₁ T c =
      { nodes := dedupNodes h₁ T (cleanHeap h₁ T) c
        out := mapBounded (cleanHeap h₁ T c).es.length (preOutOf h₁ (cleanHeap h₁ T) c)
          (preOutOf_bounds h₁ T hc2 hc824) (psiPos h₁ T (cleanHeap h₁ T) c)
        source := dedupSource h₁ T c } := by
    unfold bDedup bDedupOf; rw [dif_pos ⟨hc2, hc824⟩]; rfl
  have hb2 : bDedup h₂ T c =
      { nodes := dedupNodes h₂ T (cleanHeap h₂ T) c
        out := mapBounded (cleanHeap h₂ T c).es.length (preOutOf h₂ (cleanHeap h₂ T) c)
          (preOutOf_bounds h₂ T hc2 hc824) (psiPos h₂ T (cleanHeap h₂ T) c)
        source := dedupSource h₂ T c } := by
    unfold bDedup bDedupOf; rw [dif_pos ⟨hc2, hc824⟩]; rfl
  refine ⟨eqDQ, ?_, ?_⟩
  · rw [hb1, hb2]; simp [dedupNodes, eqDQ]
  · rw [hb1, hb2]
    dsimp only
    rw [mapBounded_map, mapBounded_map]
    have hlen_es : (cleanHeap h₁ T c).es.length = (cleanHeap h₂ T c).es.length := by
      rw [← nodeQueries_length T (cleanHeap h₁ T) c, ← nodeQueries_length T (cleanHeap h₂ T) c, eqQ]
    have aux : ∀ (B1 B2 : Nat) (ks1 ks2 : List Nat) (_ : ks1 = ks2)
        (h1 : ∀ k ∈ ks1, k < B1) (h2 : ∀ k ∈ ks2, k < B2)
        (f1 : (k : Nat) → k < B1 → Nat) (f2 : (k : Nat) → k < B2 → Nat),
        (∀ k ∈ ks1, ∀ (hk1 : k < B1) (hk2 : k < B2), f1 k hk1 = f2 k hk2) →
        mapBounded B1 ks1 h1 f1 = mapBounded B2 ks2 h2 f2 := by
      intro B1 B2 ks1 ks2 eks
      subst eks
      induction ks1 with
      | nil => intros; rfl
      | cons x xs ih =>
        intro h1 h2 f1 f2 hfg
        simp only [mapBounded]
        exact congrArg₂ List.cons (hfg x (List.mem_cons_self ..) _ _)
          (ih _ _ f1 f2 fun k' hk' => hfg k' (List.mem_cons_of_mem _ hk'))
    refine aux _ _ _ _ eqOut _ _ _ _ fun k _ hk1 hk2 => ?_
    simp only [psiPos]
    have hget_eq : (nodeQueries T (cleanHeap h₁ T) c)[k]'(by rwa [nodeQueries_length]) =
        (nodeQueries T (cleanHeap h₂ T) c)[k]'(by rwa [nodeQueries_length]) := by
      simp [eqQ]
    have mp_congr : ∀ {l1 l2 : List Query} (el : l1 = l2) {x1 x2 : Query} (ex : x1 = x2)
        (hx1 : x1 ∈ l1) (hx2 : x2 ∈ l2),
        (memPos l1 x1 hx1).val = (memPos l2 x2 hx2).val := by
      intro l1 l2 el x1 x2 ex hx1 hx2
      subst el; subst ex; rfl
    exact mp_congr eqDQ hget_eq _ _

#print axioms cleanHeap_preOut_query_unique
#print axioms bDedup_loneP
#print axioms bDedup_pass
#print axioms bDedup_root_miss
#print axioms bDedup_slotQuery_scanNode
#print axioms bDedup_slotQuery_mem_Dscan
#print axioms bDedup_nodes_get
#print axioms bDedup_nodes_length_le
#print axioms bDedup_prefix_indep

attribute [irreducible] bDedup

end
end Alias29.U2752.Top
