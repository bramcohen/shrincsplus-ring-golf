import SignLogCapSlotCouple2752

/-!
Compositional bottom-up nondraw tree builders, stopped lazy alternating-`disc` prefix identity,
and concrete `root : ((drawSplit h.draw).N → Ans) → Orders.Root` + `ovf` realizations discharging
`CapEvents i root ovf` and reducing `CapLocal` / `CapReached` across all four rows (Owner 16/32/64,
HT0, HT1, HT2) (`docs/reduction/Uniform2754WorkerThreeLocalRows.md` §2–§5 and
`docs/reduction/Uniform2754WorkerThreeLogCap2752.md` §1, §4).

Key properties established for every `RootModel Q V`:
1. **No intermediate twins and full old-prefix child capacities on `(root z).Good i`
   (`good_no_twins`):**
   `evalPhys` checks `.Nodup` and `oldCap ≤ length` on every generated list (every single or double
   tip, every owner quarter/half unary degree list, every internal join, and both root children).
   Any duplicate or old-prefix shortage anywhere yields `evalPhys = none` and `root z = ⟨[], [], _⟩`,
   where `(root z).Good i = False` since `(data i.val).offers > 0`. Thus `(root z).Good i` strictly
   implies zero intermediate twins and `oldCap ≤ length ≤ newCap` at every node in both subtrees
   (so every unchanged node with `oldCap = newCap` is deterministically at full capacity!).
2. **Exact stopped lazy alternating discovery order (`disc_take_half`, `rootOf_order_eq_stopped`):**
   At every internal join and at the root, lazy alternating search over child supplies `L, R`
   stops at half-step `stopStep L R = min (2 * L.length) (2 * R.length + 1)` (the exact point
   where asking an exhausted child triggers `full → Miss`). Defining `root.left := L.take ((s + 1) / 2)`
   and `root.right := R.take (s / 2)` satisfies
   `disc agree root.left root.right (2 * width i) = disc agree L R (stopStep L R)`, so
   `(root z).order i` equals the exact prefix of offers issued before `offers i` exhaustion or
   the first `full → Miss` exit (even when an enlarged shortage occurs on Owner or HT0), while
   preserving `(root z).draws (oldWidth i)` whenever `oldWidth i ≤ L.length, R.length`.
3. **Full `CapEvents i (M.rootOf i) (M.ovfOf i)` (`capEvents_owner`, `capEvents_ht0`,
   `capEvents_ht12`) and `CapLocal` / `CapReached` (`capLocal_of_rootModel`,
   `capReached_of_rootModel`):**
   Couples `M.evalPhys` identically (`M.evalPhys z = M.evalSlot ω`) to the static slot array
   `Fin M.T → Ans`, discharging `old ≤ Lcap i.val`, `bucket ≤ deltaCap i.val`, and
   `extra ≤ enlargedShortCap i.val` for all four rows (including Owner 16/32/64), and directly
   supplying `CapLocal` and `CapReached` on `Q = (drawSplit h.draw).N`.
-/

namespace Uniform2752.GiveUp.LogRows.Orders

open ShrincsGolf RiscvZkvm.Rv64 OracleComp
open Alias29.Contest Alias29.Contest.SaltWire
open Alias29.Shortage (Ans)
open Alias29.SearchCost (lost)
open Alias29.U2752.OfferClass (packet)
open Uniform2754.Calls.Digest (Stage)
open Uniform2754.Shortage (profile)
open Uniform2752.SignRows (Stages)
open Uniform2752.CountScreen (data newCT)
open Uniform2752.JoinTails (Fixed Site moduli widths)
open Uniform2752.CapRowBounds (Oold Ncap Lcap deltaCap enlargedShortCap CappedFirstPass
  rowMod rowChildCap label120)
open DirectRows (strictHit matchOffer)
open ShrincsGolfCandidate.Match (disc newp disc_nodup disc_prefix disc_length pr cntS)
open Finset
open scoped Classical BigOperators

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

/-! ### 1. Stopped lazy alternating-`disc` truncation and slot match-count laws -/

/-- Exact half-step at which lazy alternating discovery hits an exhausted child (`full → Miss`). -/
def stopStep {V : Type} (xs ys : List V) : ℕ :=
  min (2 * xs.length) (2 * ys.length + 1)

theorem stopStep_le_two_mul {V : Type} (xs ys : List V) {M : ℕ} (hx : xs.length ≤ M) :
    stopStep xs ys ≤ 2 * M :=
  (Nat.min_le_left _ _).trans (Nat.mul_le_mul_left 2 hx)

theorem two_mul_le_stopStep {V : Type} (xs ys : List V) {m : ℕ}
    (hx : m ≤ xs.length) (hy : m ≤ ys.length) :
    2 * m ≤ stopStep xs ys := by
  unfold stopStep
  omega

/-- Truncating `xs` at `(s + 1) / 2` and `ys` at `s / 2` freezes `disc` at half-step `min t s`. -/
theorem disc_take_half {V : Type} (r : V → V → Bool) (xs ys : List V) (s : ℕ) :
    ∀ t : ℕ,
      disc r (xs.take ((s + 1) / 2)) (ys.take (s / 2)) t = disc r xs ys (min t s)
  | 0 => by simp [disc]
  | t + 1 => by
    rw [disc, disc_take_half r xs ys s t]
    by_cases hlt : t < s
    · have hmin1 : min (t + 1) s = t + 1 := Nat.min_eq_left (Nat.succ_le_of_lt hlt)
      have hmin0 : min t s = t := Nat.min_eq_left hlt.le
      rw [hmin1, hmin0, disc]
      congr 1
      unfold newp
      split_ifs with heven
      · have ha : t / 2 < (s + 1) / 2 := by omega
        have hb : t / 2 ≤ s / 2 := by omega
        simp only [List.getElem?_take, if_pos ha, List.take_take, Nat.min_eq_left hb]
      · have hb : t / 2 < s / 2 := by omega
        have ha : t / 2 + 1 ≤ (s + 1) / 2 := by omega
        simp only [List.getElem?_take, if_pos hb, List.take_take, Nat.min_eq_left ha]
    · have hge : s ≤ t := Nat.le_of_not_lt hlt
      have hmin1 : min (t + 1) s = s := Nat.min_eq_right (Nat.le_succ_of_le hge)
      have hmin0 : min t s = s := Nat.min_eq_right hge
      rw [hmin1, hmin0]
      suffices hnil : newp r (xs.take ((s + 1) / 2)) (ys.take (s / 2)) t = [] by
        rw [hnil, List.append_nil]
      unfold newp
      split_ifs with heven
      · have ha : (xs.take ((s + 1) / 2)).length ≤ t / 2 :=
          (List.length_take_le _ _).trans (by omega)
        rw [List.getElem?_eq_none ha]
        rfl
      · have hb : (ys.take (s / 2)).length ≤ t / 2 :=
          (List.length_take_le _ _).trans (by omega)
        rw [List.getElem?_eq_none hb]
        rfl

/-- Exact match-count identity between `disc` over `2 * m` half-steps and `cntS` on `Fin T → Ans`. -/
theorem disc_length_eq_cntS {V α : Type} [DecidableEq α] {T m : ℕ}
    (agree : V → V → Bool) (proj : Ans → α)
    (decL decR : Ans → V)
    (hagree : ∀ a b : Ans, agree (decL a) (decR b) = decide (proj a = proj b))
    (slotL slotR : Fin m ↪ Fin T)
    (ω : Fin T → Ans) (xs ys : List V)
    (hxs_len : m ≤ xs.length) (hys_len : m ≤ ys.length)
    (hxs : ∀ (k : ℕ) (hk : k < m), xs[k]'(lt_of_lt_of_le hk hxs_len) = decL (ω (slotL ⟨k, hk⟩)))
    (hys : ∀ (k : ℕ) (hk : k < m), ys[k]'(lt_of_lt_of_le hk hys_len) = decR (ω (slotR ⟨k, hk⟩))) :
    (disc agree xs ys (2 * m)).length =
      cntS proj (univ.map slotL) (univ.map slotR) ω := by
  have hsq : disc agree (xs.take m) (ys.take m) (2 * m) = disc agree xs ys (2 * m) := by
    have h1 : (2 * m + 1) / 2 = m := by omega
    have h2 : (2 * m) / 2 = m := by omega
    simpa only [h1, h2, Nat.min_self] using disc_take_half agree xs ys (2 * m) (2 * m)
  rw [← hsq]
  by_cases hm : m = 0
  · subst hm
    simp [disc, cntS]
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  let v0 : V := decL (ω (slotL ⟨0, hm_pos⟩))
  let F : ℕ → V := fun i => if hi : i < m then decL (ω (slotL ⟨i, hi⟩)) else v0
  let G : ℕ → V := fun j => if hj : j < m then decR (ω (slotR ⟨j, hj⟩)) else v0
  have htakeL : xs.take m = (List.range m).map F := by
    refine List.ext_getElem (by simp [Nat.min_eq_left hxs_len]) fun k h1 h2 => ?_
    have hk : k < m := by simpa [Nat.min_eq_left hxs_len] using h1
    simp [F, hk, hxs k hk]
  have htakeR : ys.take m = (List.range m).map G := by
    refine List.ext_getElem (by simp [Nat.min_eq_left hys_len]) fun k h1 h2 => ?_
    have hk : k < m := by simpa [Nat.min_eq_left hys_len] using h1
    simp [G, hk, hys k hk]
  change (disc agree (xs.take m) (ys.take m) (2 * m)).length = _
  rw [htakeL, htakeR, show 2 * m = m + m by omega,
    disc_length agree F G m (m + m) le_rfl]
  have hhalf1 : (m + m + 1) / 2 = m := by omega
  have hhalf2 : (m + m) / 2 = m := by omega
  rw [hhalf1, hhalf2, ← sum_product', sum_boole, Nat.cast_id]
  unfold cntS
  refine Finset.card_bij
    (fun p hp => (slotL ⟨p.1, mem_range.mp (mem_product.mp (mem_filter.mp hp).1).1⟩,
      slotR ⟨p.2, mem_range.mp (mem_product.mp (mem_filter.mp hp).1).2⟩)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hprod, hok⟩ := mem_filter.mp hp
    obtain ⟨hi, hj⟩ := mem_product.mp hprod
    have hi' : p.1 < m := mem_range.mp hi
    have hj' : p.2 < m := mem_range.mp hj
    simp only [F, G, dif_pos hi', dif_pos hj', hagree, decide_eq_true_eq] at hok
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_map_of_mem slotL (mem_univ _),
      mem_map_of_mem slotR (mem_univ _)⟩, hok⟩
  · intro p1 _ p2 _ heq
    have h1 := slotL.injective (Prod.mk.inj heq).1
    have h2 := slotR.injective (Prod.mk.inj heq).2
    exact Prod.ext (congrArg Fin.val h1) (congrArg Fin.val h2)
  · rintro ⟨a, b⟩ hab
    obtain ⟨hprod, hok⟩ := mem_filter.mp hab
    obtain ⟨ha, hb⟩ := mem_product.mp hprod
    obtain ⟨ia, _, rfl⟩ := mem_map.mp ha
    obtain ⟨ib, _, rfl⟩ := mem_map.mp hb
    refine ⟨(ia.val, ib.val), mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr ia.isLt, mem_range.mpr ib.isLt⟩, ?_⟩, rfl⟩
    simp only [F, G, dif_pos ia.isLt, dif_pos ib.isLt, hagree, decide_eq_true_eq]
    exact hok

/-- At a modulus-`1` join on full child lists of length `m`, `disc` produces `m * m` pairs, so
any `cap ≤ m * m` always fills completely with zero shortage. -/
theorem disc_mod_one_full {V : Type} (xs ys : List V) {m cap : ℕ}
    (hx : xs.length = m) (hy : ys.length = m) (hcap : cap ≤ m * m) :
    ((disc (fun _ _ => true) xs ys (stopStep xs ys)).take cap).length = cap := by
  have hstop : stopStep xs ys = m + m := by unfold stopStep; omega
  rw [hstop]
  by_cases hm : m = 0
  · subst hm
    have hcap0 : cap = 0 := by omega
    subst hcap0
    rfl
  have hx_ne : xs ≠ [] := by intro h; simp [h] at hx; omega
  let v0 : V := xs.head hx_ne
  have hmapL : xs = (List.range m).map (fun i => xs.getD i v0) := by
    refine List.ext_getElem (by simp [hx]) fun k h1 _ => ?_
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  have hmapR : ys = (List.range m).map (fun j => ys.getD j v0) := by
    refine List.ext_getElem (by simp [hy]) fun k h1 _ => ?_
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  have hlen : (disc (fun _ _ => true) xs ys (m + m)).length = m * m := by
    rw [hmapL, hmapR, disc_length (fun _ _ => true) _ _ m (m + m) le_rfl]
    have h1 : (m + m + 1) / 2 = m := by omega
    have h2 : (m + m) / 2 = m := by omega
    simp [h1, h2]
  rw [List.length_take, hlen, Nat.min_eq_left hcap]

/-! ### 2. Compositional bottom-up nondraw tree `TreeModel Q V` and its 4 combinators -/

/-- Non-dependent slot reader returning the first `len ≤ cap` decoded slot answers. -/
def slotRead {V : Type} {T cap : ℕ} (slot : Fin cap ↪ Fin T) (dec : Ans → V)
    (ω : Fin T → Ans) (len : ℕ) : List V :=
  ((List.finRange cap).take len).map (fun k => dec (ω (slot k)))

theorem slotRead_length {V : Type} {T cap : ℕ} (slot : Fin cap ↪ Fin T) (dec : Ans → V)
    (ω : Fin T → Ans) {len : ℕ} (hlen : len ≤ cap) :
    (slotRead slot dec ω len).length = len := by
  simp [slotRead, Nat.min_eq_left hlen]

theorem slotRead_getElem {V : Type} {T cap : ℕ} (slot : Fin cap ↪ Fin T) (dec : Ans → V)
    (ω : Fin T → Ans) {len : ℕ} (hlen : len ≤ cap) (k : ℕ)
    (hk : k < (slotRead slot dec ω len).length) :
    (slotRead slot dec ω len)[k] =
      dec (ω (slot ⟨k, lt_of_lt_of_le (by simpa [slotRead_length slot dec ω hlen] using hk) hlen⟩)) := by
  simp [slotRead]

private theorem slotRead_entry_of_eq {V : Type} {T cap : ℕ}
    (slot : Fin cap ↪ Fin T) (dec : Ans → V) (ω : Fin T → Ans)
    {len : ℕ} (hlen : len ≤ cap) {zs : List V}
    (heq : slotRead slot dec ω len = zs)
    (k : ℕ) (hk : k < zs.length) (hk_cap : k < cap) :
    zs[k] = dec (ω (slot ⟨k, hk_cap⟩)) := by
  subst heq
  simpa using slotRead_getElem slot dec ω hlen k hk

/-- Helper embeddings splitting `Fin (A + B)` into left and right blocks. -/
def embAddLeft (A B : ℕ) : Fin A ↪ Fin (A + B) where
  toFun := fun i : Fin A => ⟨i.val, i.isLt.trans_le (Nat.le_add_right A B)⟩
  inj' := fun a b h => Fin.ext (by simpa using congrArg Fin.val h)

def embAddRight (A B : ℕ) : Fin B ↪ Fin (A + B) where
  toFun := fun j : Fin B => ⟨A + j.val, Nat.add_lt_add_left j.isLt A⟩
  inj' := fun a b h => by
    have hv : A + a.val = A + b.val := congrArg Fin.val h
    exact Fin.ext (Nat.add_left_cancel hv)

@[simp] theorem embAddLeft_val (A B : ℕ) (i : Fin A) :
    (embAddLeft A B i).val = i.val := rfl

@[simp] theorem embAddRight_val (A B : ℕ) (j : Fin B) :
    (embAddRight A B j).val = A + j.val := rfl

theorem embAdd_disjoint (A B : ℕ) (i : Fin A) (j : Fin B) :
    embAddLeft A B i ≠ embAddRight A B j := by
  intro h
  have hv : i.val = A + j.val := congrArg Fin.val h
  omega

theorem finset_map_disjoint {α β : Type} [DecidableEq β] {A B : ℕ}
    (e1 : Fin A ↪ α) (e2 : Fin B ↪ α) (f : α ↪ β)
    (hsep : ∀ i j, e1 i ≠ e2 j) :
    Disjoint (univ.map (e1.trans f)) (univ.map (e2.trans f)) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  obtain ⟨i, _, rfl⟩ := mem_map.mp hx1
  obtain ⟨j, _, heq⟩ := mem_map.mp hx2
  exact hsep i j (f.injective heq.symm)

def orderedSlotPairs {T n : ℕ} (emb : Fin n ↪ Fin T) : Finset (Fin T × Fin T) :=
  (univ.filter (fun p : Fin n × Fin n => p.1.val < p.2.val)).image
    (fun p => (emb p.1, emb p.2))

theorem orderedSlotPairs_sep {T n : ℕ} (emb : Fin n ↪ Fin T) :
    ∀ p ∈ orderedSlotPairs emb, p.1 ≠ p.2 := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
  have hlt : q.1.val < q.2.val := (mem_filter.mp hq).2
  intro heq
  have := emb.injective heq
  omega

theorem orderedSlotPairs_card_le {T n : ℕ} (emb : Fin n ↪ Fin T) :
    #(orderedSlotPairs emb) ≤ n * n := by
  refine card_image_le.trans ((card_filter_le _ _).trans ?_)
  simp [card_univ, Fintype.card_prod, Fintype.card_fin]

private theorem not_nodup_ofFn_pair {V : Type} {m : ℕ} (f : Fin m → V)
    (hnot : ¬ (List.ofFn f).Nodup) :
    ∃ i j : Fin m, i.val < j.val ∧ f i = f j := by
  by_contra hall
  have hall' : ∀ i j : Fin m, i.val < j.val → f i ≠ f j :=
    fun i j hij h => hall ⟨i, j, hij, h⟩
  apply hnot
  rw [List.nodup_iff_injective_get]
  intro a b hab
  simp only [List.get_eq_getElem, List.getElem_ofFn] at hab
  by_contra hne
  have hval : a.val ≠ b.val := fun e => hne (Fin.ext e)
  rcases lt_trichotomy a.val b.val with hlt | heq | hgt
  · exact hall' ⟨a.val, by simpa using a.isLt⟩ ⟨b.val, by simpa using b.isLt⟩ hlt hab
  · exact hval heq
  · exact hall' ⟨b.val, by simpa using b.isLt⟩ ⟨a.val, by simpa using a.isLt⟩ hgt hab.symm

private theorem slotRead_not_nodup_cover {V : Type} {T cap : ℕ}
    (slot : Fin cap ↪ Fin T) (dec : Ans → V)
    (hlow : ∀ a b : Ans, dec a = dec b → lowBits 119 a = lowBits 119 b)
    (ω : Fin T → Ans) {len : ℕ} (hnot : ¬ (slotRead slot dec ω len).Nodup) :
    ∃ p ∈ orderedSlotPairs slot, lowBits 119 (ω p.2) = lowBits 119 (ω p.1) := by
  have hofFn : (List.finRange cap).map (fun k => dec (ω (slot k))) =
      List.ofFn (fun k : Fin cap => dec (ω (slot k))) :=
    List.ext_getElem (by simp) (fun _ _ _ => by simp)
  have hsub : List.Sublist (slotRead slot dec ω len)
      (List.ofFn (fun k : Fin cap => dec (ω (slot k)))) := by
    rw [← hofFn]
    exact (List.take_sublist len (List.finRange cap)).map _
  have hnot_full : ¬ (List.ofFn (fun k : Fin cap => dec (ω (slot k)))).Nodup :=
    fun h => hnot (h.sublist hsub)
  obtain ⟨i, j, hlt, heq⟩ := not_nodup_ofFn_pair (fun k : Fin cap => dec (ω (slot k))) hnot_full
  exact ⟨(slot i, slot j), mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hlt⟩, rfl⟩,
    (hlow _ _ heq).symm⟩

def mapPairs {T1 T2 : ℕ} (e : Fin T1 ↪ Fin T2) (S : Finset (Fin T1 × Fin T1)) :
    Finset (Fin T2 × Fin T2) :=
  S.image (fun p => (e p.1, e p.2))

theorem mapPairs_sep {T1 T2 : ℕ} (e : Fin T1 ↪ Fin T2) {S : Finset (Fin T1 × Fin T1)}
    (hsep : ∀ p ∈ S, p.1 ≠ p.2) : ∀ p ∈ mapPairs e S, p.1 ≠ p.2 := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
  exact fun heq => hsep q hq (e.injective heq)

theorem mapPairs_card_le {T1 T2 : ℕ} (e : Fin T1 ↪ Fin T2) (S : Finset (Fin T1 × Fin T1)) :
    #(mapPairs e S) ≤ #S :=
  card_image_le

/-- Pure bottom-up nondraw subtree over query domain `Q` and node value type `V`, coupled
identically (`evalPhys z = evalSlot ω`) to a strictly causal, always-fresh `T`-slot schedule. -/
structure TreeModel (Q V : Type) where
  T : ℕ
  oldCap : ℕ
  newCap : ℕ
  old_le_new : oldCap ≤ newCap
  region : Set Q
  evalPhys : (Q → Ans) → Option (List V)
  evalSlot : (Fin T → Ans) → Option (List V)
  ask : Fin T → (Fin T → Ans) → Option Q
  outSlot : Fin newCap ↪ Fin T
  outDec : Ans → V
  low119 : ∀ a b : Ans, outDec a = outDec b → lowBits 119 a = lowBits 119 b
  causal : Causal ask
  in_region : ∀ t ω q, ask t ω = some q → q ∈ region
  always_fresh : ∀ (t : Fin T) (ω : Fin T → Ans) (q : Q),
    ask t ω = some q → FreshAt ask t ω q
  coupled_eq : ∀ (z : Q → Ans) (ω : Fin T → Ans),
    (∀ t q, FreshAt ask t ω q → ω t = z q) → evalPhys z = evalSlot ω
  slot_spec : ∀ ω xs, evalSlot ω = some xs →
    xs.Nodup ∧ oldCap ≤ xs.length ∧ xs.length ≤ newCap
  slot_entry : ∀ ω xs (k : ℕ) (hk : k < xs.length) (he : evalSlot ω = some xs),
    xs[k] = outDec (ω (outSlot ⟨k, lt_of_lt_of_le hk (slot_spec ω xs he).2.2⟩))
  oldShort : (Fin T → Ans) → Prop
  repPairs : Finset (Fin T × Fin T)
  rep_sep : ∀ p ∈ repPairs, p.1 ≠ p.2
  fail_cover : ∀ ω, evalSlot ω = none →
    oldShort ω ∨ ∃ p ∈ repPairs, lowBits 119 (ω p.2) = lowBits 119 (ω p.1)

namespace TreeModel

variable {Q V : Type}

/-- Every successful physical subtree evaluation produces a duplicate-free list with
`oldCap ≤ xs.length ≤ newCap` (so unchanged nodes with `oldCap = newCap` are always full!). -/
theorem phys_spec [DecidableEq Q] (M : TreeModel Q V) (z : Q → Ans) (xs : List V)
    (he : M.evalPhys z = some xs) :
    xs.Nodup ∧ M.oldCap ≤ xs.length ∧ xs.length ≤ M.newCap := by
  let ω := (coupleEquiv M.causal (z, fun _ => (0 : Ans))).2
  have hce : M.evalPhys z = M.evalSlot ω :=
    M.coupled_eq z ω (coupleEquiv_fresh M.causal z (fun _ => (0 : Ans)))
  exact M.slot_spec ω xs (hce.symm.trans he)

/-- First `m ≤ newCap` output slots mapped into an ambient `Fin T_amb`. -/
def prefixSlots (M : TreeModel Q V) {m T_amb : ℕ} (hm : m ≤ M.newCap)
    (emb : Fin M.T ↪ Fin T_amb) : Fin m ↪ Fin T_amb :=
  (Fin.castLEEmb hm).trans (M.outSlot.trans emb)

/-- Combinator 1: Single-call tip (`cap` distinct queries `pkt : Fin cap ↪ Q`). -/
def singleTip [DecidableEq V] (cap : ℕ) (pkt : Fin cap ↪ Q) (dec : Ans → V)
    (hlow : ∀ a b : Ans, dec a = dec b → lowBits 119 a = lowBits 119 b) :
    TreeModel Q V where
  T := cap
  oldCap := cap
  newCap := cap
  old_le_new := le_rfl
  region := Set.range pkt
  evalPhys z :=
    let xs := List.ofFn (fun k : Fin cap => dec (z (pkt k)))
    if xs.Nodup then some xs else none
  evalSlot ω :=
    let xs := slotRead (Function.Embedding.refl (Fin cap)) dec ω cap
    if xs.Nodup then some xs else none
  ask t _ := some (pkt t)
  outSlot := Function.Embedding.refl (Fin cap)
  outDec := dec
  low119 := hlow
  causal _ _ _ _ := rfl
  in_region t _ _ hq := ⟨t, Option.some.inj hq⟩
  always_fresh t _ q hq := by
    obtain rfl := Option.some.inj hq
    refine ⟨rfl, fun s hs heq => ?_⟩
    have := pkt.injective (Option.some.inj heq)
    subst this
    exact Nat.lt_irrefl _ hs
  coupled_eq z ω hfr := by
    have hlist : List.ofFn (fun k : Fin cap => dec (z (pkt k))) =
        slotRead (Function.Embedding.refl (Fin cap)) dec ω cap := by
      refine List.ext_getElem (by simp [slotRead]) fun k h1 h2 => ?_
      have hk : k < cap := by simpa using h1
      have hfk : FreshAt (fun (t : Fin cap) (_ : Fin cap → Ans) => some (pkt t))
          ⟨k, hk⟩ ω (pkt ⟨k, hk⟩) := by
        refine ⟨rfl, fun s hs he => ?_⟩
        have := pkt.injective (Option.some.inj he)
        subst this
        exact Nat.lt_irrefl _ hs
      simp [slotRead, hfr ⟨k, hk⟩ (pkt ⟨k, hk⟩) hfk]
    dsimp only
    rw [hlist]
  slot_spec ω xs he := by
    dsimp only at he
    split_ifs at he with hnd
    cases he
    rw [slotRead_length _ _ _ le_rfl]
    exact ⟨hnd, le_rfl, le_rfl⟩
  slot_entry ω xs k hk he := by
    dsimp only at he
    split_ifs at he with hnd
    cases he
    exact slotRead_getElem _ _ _ le_rfl k hk
  oldShort _ := False
  repPairs := orderedSlotPairs (Function.Embedding.refl (Fin cap))
  rep_sep := orderedSlotPairs_sep _
  fail_cover ω hnone := by
    dsimp only at hnone
    split_ifs at hnone with hnd
    exact Or.inr (slotRead_not_nodup_cover _ dec hlow ω hnd)

/-- Combinator 2: Double-call tip (`cap` stage-1 queries `pkt1` + `cap` stage-2 queries `pkt2`). -/
def doubleTip [DecidableEq V] (cap : ℕ) (pkt1 : Fin cap ↪ Q)
    (pkt2 : Fin cap → Ans → Q)
    (h2_inj : ∀ k1 k2 a1 a2, pkt2 k1 a1 = pkt2 k2 a2 → k1 = k2)
    (h12_disj : ∀ k1 k2 a, pkt1 k1 ≠ pkt2 k2 a)
    (dec : Ans → V)
    (hlow : ∀ a b : Ans, dec a = dec b → lowBits 119 a = lowBits 119 b) :
    TreeModel Q V where
  T := cap + cap
  oldCap := cap
  newCap := cap
  old_le_new := le_rfl
  region := Set.range pkt1 ∪ {q | ∃ k a, pkt2 k a = q}
  evalPhys z :=
    let xs := List.ofFn (fun k : Fin cap => dec (z (pkt2 k (z (pkt1 k)))))
    if xs.Nodup then some xs else none
  evalSlot ω :=
    let xs := slotRead (embAddRight cap cap) dec ω cap
    if xs.Nodup then some xs else none
  ask t ω :=
    if ht : t.val < cap then
      some (pkt1 ⟨t.val, ht⟩)
    else
      let k : Fin cap := ⟨t.val - cap, by omega⟩
      some (pkt2 k (ω (embAddLeft cap cap k)))
  outSlot := embAddRight cap cap
  outDec := dec
  low119 := hlow
  causal t ω1 ω2 hprev := by
    dsimp only
    split_ifs with ht
    · rfl
    · congr 2
      exact hprev (embAddLeft cap cap ⟨t.val - cap, by omega⟩) (by simp only [embAddLeft_val]; omega)
  in_region t ω q hq := by
    dsimp only at hq
    split_ifs at hq with ht
    · exact Or.inl ⟨⟨t.val, ht⟩, Option.some.inj hq⟩
    · exact Or.inr ⟨⟨t.val - cap, by omega⟩, _, Option.some.inj hq⟩
  always_fresh t ω q hq := by
    refine ⟨hq, fun s hs heq => ?_⟩
    have hsq := heq.trans hq.symm
    dsimp only at hsq
    split_ifs at hsq with hst htt
    · have hv := congrArg Fin.val (pkt1.injective (Option.some.inj hsq))
      dsimp only at hv; omega
    · exact h12_disj _ _ _ (Option.some.inj hsq)
    · exact h12_disj _ _ _ (Option.some.inj hsq).symm
    · have hv := congrArg Fin.val (h2_inj _ _ _ _ (Option.some.inj hsq))
      dsimp only at hv; omega
  coupled_eq z ω hfr := by
    let askFn : Fin (cap + cap) → (Fin (cap + cap) → Ans) → Option Q := fun t w =>
      if ht : t.val < cap then some (pkt1 ⟨t.val, ht⟩)
      else
        let k : Fin cap := ⟨t.val - cap, by omega⟩
        some (pkt2 k (w (embAddLeft cap cap k)))
    have hfr_all : ∀ (t : Fin (cap + cap)) (q : Q), askFn t ω = some q → ω t = z q := by
      intro t q hq
      refine hfr t q ⟨hq, fun s hs heq => ?_⟩
      have hsq := heq.trans hq.symm
      dsimp only [askFn] at hsq
      split_ifs at hsq with hst htt
      · have hv := congrArg Fin.val (pkt1.injective (Option.some.inj hsq))
        dsimp only at hv; omega
      · exact h12_disj _ _ _ (Option.some.inj hsq)
      · exact h12_disj _ _ _ (Option.some.inj hsq).symm
      · have hv := congrArg Fin.val (h2_inj _ _ _ _ (Option.some.inj hsq))
        dsimp only at hv; omega
    have hlist : List.ofFn (fun k : Fin cap => dec (z (pkt2 k (z (pkt1 k))))) =
        slotRead (embAddRight cap cap) dec ω cap := by
      refine List.ext_getElem (by simp [slotRead]) fun idx h1 h2 => ?_
      have hidx : idx < cap := by simpa using h1
      let k : Fin cap := ⟨idx, hidx⟩
      have hw1 : ω (embAddLeft cap cap k) = z (pkt1 k) := by
        apply hfr_all (embAddLeft cap cap k) (pkt1 k)
        dsimp only [askFn]
        rw [dif_pos (show (embAddLeft cap cap k).val < cap from k.isLt)]
        rfl
      have hw2 : ω (embAddRight cap cap k) = z (pkt2 k (z (pkt1 k))) := by
        apply hfr_all (embAddRight cap cap k) (pkt2 k (z (pkt1 k)))
        dsimp only [askFn]
        rw [dif_neg (show ¬ (embAddRight cap cap k).val < cap by
          change ¬ cap + k.val < cap; omega)]
        have hk_sub : (⟨(embAddRight cap cap k).val - cap, by
            change cap + k.val - cap < cap; have := k.isLt; omega⟩ : Fin cap) = k :=
          Fin.ext (by change cap + k.val - cap = k.val; omega)
        rw [hk_sub, hw1]
      simp [slotRead, show (⟨idx, hidx⟩ : Fin cap) = k from rfl, hw2]
    dsimp only
    rw [hlist]
  slot_spec ω xs he := by
    dsimp only at he
    split_ifs at he with hnd
    cases he
    rw [slotRead_length _ _ _ le_rfl]
    exact ⟨hnd, le_rfl, le_rfl⟩
  slot_entry ω xs k hk he := by
    dsimp only at he
    split_ifs at he with hnd
    cases he
    exact slotRead_getElem _ _ _ le_rfl k hk
  oldShort _ := False
  repPairs := orderedSlotPairs (embAddRight cap cap)
  rep_sep := orderedSlotPairs_sep _
  fail_cover ω hnone := by
    dsimp only at hnone
    split_ifs at hnone with hnd
    exact Or.inr (slotRead_not_nodup_cover _ dec hlow ω hnd)

/-- Combinator 3: Unary chain step (e.g. Owner quarter/half unary degrees `6..0`). -/
def unaryStep [DecidableEq V] (child : TreeModel Q V)
    (pkt : V ↪ Q) (hdisj : Disjoint child.region (Set.range pkt))
    (dec : Ans → V)
    (hlow : ∀ a b : Ans, dec a = dec b → lowBits 119 a = lowBits 119 b) :
    TreeModel Q V :=
  let eL := embAddLeft child.T child.newCap
  let eR := embAddRight child.T child.newCap
  let askFn : Fin (child.T + child.newCap) → (Fin (child.T + child.newCap) → Ans) → Option Q :=
    fun t ω =>
      if ht : t.val < child.T then
        child.ask ⟨t.val, ht⟩ (ω ∘ eL)
      else
        match child.evalSlot (ω ∘ eL) with
        | none => none
        | some xs => (xs[t.val - child.T]?).map pkt
  have hin_reg : ∀ t ω q, askFn t ω = some q → q ∈ child.region ∪ Set.range pkt := by
    intro t ω q hq
    dsimp only [askFn] at hq
    split_ifs at hq with ht
    · exact Or.inl (child.in_region ⟨t.val, ht⟩ (ω ∘ eL) q hq)
    · cases hch : child.evalSlot (ω ∘ eL) with
      | none => rw [hch] at hq; cases hq
      | some xs =>
        rw [hch] at hq
        dsimp only at hq
        cases hget : xs[t.val - child.T]? with
        | none => rw [hget] at hq; cases hq
        | some v =>
          rw [hget] at hq
          exact Or.inr ⟨v, Option.some.inj hq⟩
  have hfresh_fn : ∀ (t : Fin (child.T + child.newCap)) ω q,
      askFn t ω = some q → FreshAt askFn t ω q := by
    intro t ω q hq
    refine ⟨hq, fun s hs heq => ?_⟩
    dsimp only [askFn] at hq heq
    split_ifs at hq with htt
    · have hst : s.val < child.T := lt_trans hs htt
      rw [dif_pos hst] at heq
      exact (child.always_fresh ⟨t.val, htt⟩ (ω ∘ eL) q hq).2 ⟨s.val, hst⟩ hs heq
    · cases hch : child.evalSlot (ω ∘ eL) with
      | none => rw [hch] at hq; cases hq
      | some xs =>
        rw [hch] at hq
        dsimp only at hq
        obtain ⟨hnd, _, _⟩ := child.slot_spec (ω ∘ eL) xs hch
        cases hget : xs[t.val - child.T]? with
        | none => rw [hget] at hq; cases hq
        | some vt =>
          rw [hget] at hq
          obtain rfl := Option.some.inj hq
          split_ifs at heq with hst
          · have hreg1 := child.in_region ⟨s.val, hst⟩ (ω ∘ eL) (pkt vt) heq
            exact Set.disjoint_left.mp hdisj hreg1 ⟨vt, rfl⟩
          · rw [hch] at heq
            dsimp only at heq
            cases hgets : xs[s.val - child.T]? with
            | none => rw [hgets] at heq; cases heq
            | some vs =>
              rw [hgets] at heq
              have hveq : vs = vt := pkt.injective (Option.some.inj heq)
              subst hveq
              obtain ⟨ht_lt, hvt⟩ := List.getElem?_eq_some_iff.mp hget
              obtain ⟨hs_lt, hvs⟩ := List.getElem?_eq_some_iff.mp hgets
              have hidx := (List.Nodup.getElem_inj_iff hnd).mp (hvs.trans hvt.symm)
              omega
  { T := child.T + child.newCap
    oldCap := child.oldCap
    newCap := child.newCap
    old_le_new := child.old_le_new
    region := child.region ∪ Set.range pkt
    evalPhys := fun z =>
      match child.evalPhys z with
      | none => none
      | some xs =>
        let ys := xs.map (fun v => dec (z (pkt v)))
        if ys.Nodup then some ys else none
    evalSlot := fun ω =>
      match child.evalSlot (ω ∘ eL) with
      | none => none
      | some xs =>
        let ys := slotRead eR dec ω xs.length
        if ys.Nodup then some ys else none
    ask := askFn
    outSlot := eR
    outDec := dec
    low119 := hlow
    causal := by
      intro t ω1 ω2 hprev
      dsimp only [askFn]
      split_ifs with ht
      · exact child.causal ⟨t.val, ht⟩ (ω1 ∘ eL) (ω2 ∘ eL) fun s hs =>
          hprev (eL s) hs
      · have heqL : ω1 ∘ eL = ω2 ∘ eL := by
          funext i
          exact hprev (eL i) (by
            have hv : (eL i).val = i.val := rfl
            have hi := i.isLt
            omega)
        rw [heqL]
    in_region := hin_reg
    always_fresh := hfresh_fn
    coupled_eq := by
      intro z ω hfr
      have hch_eq : child.evalPhys z = child.evalSlot (ω ∘ eL) := by
        refine child.coupled_eq z (ω ∘ eL) fun s q hs_fr => ?_
        have hask_eL : askFn (eL s) ω = some q := by
          dsimp only [askFn]
          rw [dif_pos (show (eL s).val < child.T from s.isLt)]
          exact hs_fr.1
        exact hfr (eL s) q (hfresh_fn (eL s) ω q hask_eL)
      dsimp only
      rw [hch_eq]
      cases hch : child.evalSlot (ω ∘ eL) with
      | none => rfl
      | some xs =>
        obtain ⟨_, _, hlen_le⟩ := child.slot_spec (ω ∘ eL) xs hch
        have hys_eq : xs.map (fun v => dec (z (pkt v))) = slotRead eR dec ω xs.length := by
          refine List.ext_getElem (by simp [slotRead_length eR dec ω hlen_le]) fun k h1 h2 => ?_
          have hk : k < xs.length := by simpa using h1
          have hk_cap : k < child.newCap := lt_of_lt_of_le hk hlen_le
          let tk := eR ⟨k, hk_cap⟩
          have hask_tk : askFn tk ω = some (pkt (xs[k]'hk)) := by
            dsimp only [askFn]
            rw [dif_neg (show ¬ tk.val < child.T by change ¬ child.T + k < child.T; omega), hch]
            dsimp only
            have hsub : tk.val - child.T = k := by change child.T + k - child.T = k; omega
            rw [hsub, List.getElem?_eq_getElem hk]
            rfl
          have hwtk : ω tk = z (pkt (xs[k]'hk)) :=
            hfr tk _ (hfresh_fn tk ω _ hask_tk)
          rw [List.getElem_map, slotRead_getElem eR dec ω hlen_le k h2]
          exact congrArg dec hwtk.symm
        dsimp only
        rw [hys_eq]
    slot_spec := by
      intro ω ys he
      dsimp only at he
      cases hch : child.evalSlot (ω ∘ eL) with
      | none => rw [hch] at he; cases he
      | some xs =>
        rw [hch] at he
        dsimp only at he
        split_ifs at he with hnd
        cases he
        obtain ⟨_, hold_le, hnew_le⟩ := child.slot_spec (ω ∘ eL) xs hch
        rw [slotRead_length eR dec ω hnew_le]
        exact ⟨hnd, hold_le, hnew_le⟩
    slot_entry := by
      intro ω ys k hk he
      have ⟨len, hlen, heq⟩ : ∃ len, len ≤ child.newCap ∧ slotRead eR dec ω len = ys := by
        have he' := he
        dsimp only at he'
        cases hch : child.evalSlot (ω ∘ eL) with
        | none => rw [hch] at he'; cases he'
        | some xs =>
          rw [hch] at he'
          dsimp only at he'
          split_ifs at he' with hnd
          exact ⟨xs.length, (child.slot_spec (ω ∘ eL) xs hch).2.2, Option.some.inj he'⟩
      exact slotRead_entry_of_eq eR dec ω hlen heq k hk _
    oldShort := fun ω => child.oldShort (ω ∘ eL)
    repPairs := mapPairs eL child.repPairs ∪ orderedSlotPairs eR
    rep_sep := by
      intro p hp
      rcases mem_union.mp hp with h1 | h2
      · exact mapPairs_sep eL child.rep_sep p h1
      · exact orderedSlotPairs_sep eR p h2
    fail_cover := by
      intro ω hnone
      dsimp only at hnone
      cases hch : child.evalSlot (ω ∘ eL) with
      | none =>
        rcases child.fail_cover (ω ∘ eL) hch with hold | ⟨p, hp, hlow_eq⟩
        · exact Or.inl hold
        · exact Or.inr ⟨(eL p.1, eL p.2),
            mem_union_left _ (mem_image.mpr ⟨p, hp, rfl⟩), hlow_eq⟩
      | some xs =>
        rw [hch] at hnone
        dsimp only at hnone
        split_ifs at hnone with hnd
        obtain ⟨p, hp, hlow_eq⟩ := slotRead_not_nodup_cover eR dec hlow ω hnd
        exact Or.inr ⟨p, mem_union_right _ hp, hlow_eq⟩ }

/-- Combinator 4: Lazy alternating-`disc` Wagner join node with old-prefix threshold `oldCap` and
enlarged capacity `newCap` (`oldCap ≤ newCap`). -/
def joinNode [DecidableEq V] (agree : V → V → Bool)
    (oldCap newCap : ℕ) (hold_new : oldCap ≤ newCap)
    (left right : TreeModel Q V)
    (hdisjLR : Disjoint left.region right.region)
    (pkt : V × V ↪ Q)
    (hdisjPkt : Disjoint (left.region ∪ right.region) (Set.range pkt))
    (dec : Ans → V)
    (hlow : ∀ a b : Ans, dec a = dec b → lowBits 119 a = lowBits 119 b) :
    TreeModel Q V :=
  let T_LR := left.T + right.T
  let eL : Fin left.T ↪ Fin (T_LR + newCap) :=
    (embAddLeft left.T right.T).trans (embAddLeft T_LR newCap)
  let eR : Fin right.T ↪ Fin (T_LR + newCap) :=
    (embAddRight left.T right.T).trans (embAddLeft T_LR newCap)
  let eS : Fin newCap ↪ Fin (T_LR + newCap) :=
    embAddRight T_LR newCap
  let askFn : Fin (T_LR + newCap) → (Fin (T_LR + newCap) → Ans) → Option Q :=
    fun t ω =>
      if h1 : t.val < left.T then
        left.ask ⟨t.val, h1⟩ (ω ∘ eL)
      else if h2 : t.val < T_LR then
        right.ask ⟨t.val - left.T, by omega⟩ (ω ∘ eR)
      else
        match left.evalSlot (ω ∘ eL), right.evalSlot (ω ∘ eR) with
        | some xs, some ys =>
          (((disc agree xs ys (stopStep xs ys)).take newCap)[t.val - T_LR]?).map pkt
        | _, _ => none
  have hin_reg : ∀ t ω q, askFn t ω = some q →
      q ∈ (left.region ∪ right.region) ∪ Set.range pkt := by
    intro t ω q hq
    dsimp only [askFn] at hq
    split_ifs at hq with h1 h2
    · exact Or.inl (Or.inl (left.in_region ⟨t.val, h1⟩ (ω ∘ eL) q hq))
    · exact Or.inl (Or.inr (right.in_region ⟨t.val - left.T, by omega⟩ (ω ∘ eR) q hq))
    · cases hL : left.evalSlot (ω ∘ eL) with
      | none => rw [hL] at hq; cases hq
      | some xs =>
        cases hR : right.evalSlot (ω ∘ eR) with
        | none => rw [hL, hR] at hq; cases hq
        | some ys =>
          rw [hL, hR] at hq
          dsimp only at hq
          cases hget : ((disc agree xs ys (stopStep xs ys)).take newCap)[t.val - T_LR]? with
          | none => rw [hget] at hq; cases hq
          | some pq =>
            rw [hget] at hq
            exact Or.inr ⟨pq, Option.some.inj hq⟩
  have hfresh_fn : ∀ (t : Fin (T_LR + newCap)) ω q,
      askFn t ω = some q → FreshAt askFn t ω q := by
    intro t ω q hq
    refine ⟨hq, fun s hs heq => ?_⟩
    dsimp only [askFn] at hq heq
    split_ifs at hq with ht1 ht2
    · have hs1 : s.val < left.T := lt_trans hs ht1
      rw [dif_pos hs1] at heq
      exact (left.always_fresh ⟨t.val, ht1⟩ (ω ∘ eL) q hq).2 ⟨s.val, hs1⟩ hs heq
    · have hs2 : s.val < T_LR := lt_trans hs ht2
      split_ifs at heq with hs1
      · have hqL := left.in_region ⟨s.val, hs1⟩ (ω ∘ eL) q heq
        have hqR := right.in_region ⟨t.val - left.T, by omega⟩ (ω ∘ eR) q hq
        exact Set.disjoint_left.mp hdisjLR hqL hqR
      · exact (right.always_fresh ⟨t.val - left.T, by omega⟩ (ω ∘ eR) q hq).2
          ⟨s.val - left.T, by omega⟩ (by dsimp; omega) heq
    · cases hL : left.evalSlot (ω ∘ eL) with
      | none => rw [hL] at hq; cases hq
      | some xs =>
        cases hR : right.evalSlot (ω ∘ eR) with
        | none => rw [hL, hR] at hq; cases hq
        | some ys =>
          rw [hL, hR] at hq
          dsimp only at hq
          let ps := (disc agree xs ys (stopStep xs ys)).take newCap
          have hps_nd : ps.Nodup :=
            ((disc_nodup agree xs ys (left.slot_spec _ xs hL).1
              (right.slot_spec _ ys hR).1 _).sublist (List.take_sublist _ _))
          cases hget : ps[t.val - T_LR]? with
          | none =>
            rw [show ((disc agree xs ys (stopStep xs ys)).take newCap)[t.val - T_LR]? =
              none from hget] at hq
            cases hq
          | some pqt =>
            rw [show ((disc agree xs ys (stopStep xs ys)).take newCap)[t.val - T_LR]? =
              some pqt from hget] at hq
            obtain rfl := Option.some.inj hq
            split_ifs at heq with hs1 hs2
            · have hqL := left.in_region ⟨s.val, hs1⟩ (ω ∘ eL) (pkt pqt) heq
              exact Set.disjoint_left.mp hdisjPkt (Or.inl hqL) ⟨pqt, rfl⟩
            · have hqR := right.in_region ⟨s.val - left.T, by omega⟩ (ω ∘ eR) (pkt pqt) heq
              exact Set.disjoint_left.mp hdisjPkt (Or.inr hqR) ⟨pqt, rfl⟩
            · rw [hL, hR] at heq
              dsimp only at heq
              cases hgets : ps[s.val - T_LR]? with
              | none =>
                rw [show ((disc agree xs ys (stopStep xs ys)).take newCap)[s.val - T_LR]? =
                  none from hgets] at heq
                cases heq
              | some pqs =>
                rw [show ((disc agree xs ys (stopStep xs ys)).take newCap)[s.val - T_LR]? =
                  some pqs from hgets] at heq
                have hpq : pqs = pqt := pkt.injective (Option.some.inj heq)
                subst hpq
                obtain ⟨ht_lt, hpqt⟩ := List.getElem?_eq_some_iff.mp hget
                obtain ⟨hs_lt, hpqs⟩ := List.getElem?_eq_some_iff.mp hgets
                have hidx := (List.Nodup.getElem_inj_iff hps_nd).mp (hpqs.trans hpqt.symm)
                omega
  { T := T_LR + newCap
    oldCap := oldCap
    newCap := newCap
    old_le_new := hold_new
    region := (left.region ∪ right.region) ∪ Set.range pkt
    evalPhys := fun z =>
      match left.evalPhys z, right.evalPhys z with
      | some xs, some ys =>
        let ps := (disc agree xs ys (stopStep xs ys)).take newCap
        let zs := ps.map (fun pq => dec (z (pkt pq)))
        if zs.Nodup ∧ oldCap ≤ zs.length then some zs else none
      | _, _ => none
    evalSlot := fun ω =>
      match left.evalSlot (ω ∘ eL), right.evalSlot (ω ∘ eR) with
      | some xs, some ys =>
        let ps := (disc agree xs ys (stopStep xs ys)).take newCap
        let zs := slotRead eS dec ω ps.length
        if zs.Nodup ∧ oldCap ≤ zs.length then some zs else none
      | _, _ => none
    ask := askFn
    outSlot := eS
    outDec := dec
    low119 := hlow
    causal := by
      intro t ω1 ω2 hprev
      dsimp only [askFn]
      split_ifs with h1 h2
      · exact left.causal ⟨t.val, h1⟩ (ω1 ∘ eL) (ω2 ∘ eL) fun s hs =>
          hprev (eL s) hs
      · exact right.causal ⟨t.val - left.T, by omega⟩ (ω1 ∘ eR) (ω2 ∘ eR) fun s hs =>
          hprev (eR s) (by
            have hv : (eR s).val = left.T + s.val := rfl
            have hst : s.val < t.val - left.T := hs
            omega)
      · have heqL : ω1 ∘ eL = ω2 ∘ eL := by
          funext i
          exact hprev (eL i) (by
            have hv : (eL i).val = i.val := rfl
            have hi := i.isLt
            omega)
        have heqR : ω1 ∘ eR = ω2 ∘ eR := by
          funext j
          exact hprev (eR j) (by
            have hv : (eR j).val = left.T + j.val := rfl
            have hj := j.isLt
            have h2' : ¬ t.val < left.T + right.T := h2
            omega)
        rw [heqL, heqR]
    in_region := hin_reg
    always_fresh := hfresh_fn
    coupled_eq := by
      intro z ω hfr
      have hL_eq : left.evalPhys z = left.evalSlot (ω ∘ eL) := by
        refine left.coupled_eq z (ω ∘ eL) fun s q hs_fr => ?_
        have hask_s : askFn (eL s) ω = some q := by
          dsimp only [askFn]
          rw [dif_pos (show (eL s).val < left.T from s.isLt)]
          exact hs_fr.1
        exact hfr (eL s) q (hfresh_fn (eL s) ω q hask_s)
      have hR_eq : right.evalPhys z = right.evalSlot (ω ∘ eR) := by
        refine right.coupled_eq z (ω ∘ eR) fun s q hs_fr => ?_
        have hask_s : askFn (eR s) ω = some q := by
          dsimp only [askFn, T_LR]
          rw [dif_neg (show ¬ (eR s).val < left.T by change ¬ left.T + s.val < left.T; omega),
            dif_pos (show (eR s).val < left.T + right.T by
              have := s.isLt; change left.T + s.val < left.T + right.T; omega)]
          have hsub : (⟨(eR s).val - left.T, by
              have := s.isLt; change left.T + s.val - left.T < right.T; omega⟩ : Fin right.T) = s :=
            Fin.ext (by change left.T + s.val - left.T = s.val; omega)
          rw [hsub]
          exact hs_fr.1
        exact hfr (eR s) q (hfresh_fn (eR s) ω q hask_s)
      dsimp only
      rw [hL_eq, hR_eq]
      cases hL : left.evalSlot (ω ∘ eL) with
      | none => rfl
      | some xs =>
        cases hR : right.evalSlot (ω ∘ eR) with
        | none => rfl
        | some ys =>
          let ps := (disc agree xs ys (stopStep xs ys)).take newCap
          have hps_le : ps.length ≤ newCap := List.length_take_le _ _
          have hzs_eq : ps.map (fun pq => dec (z (pkt pq))) = slotRead eS dec ω ps.length := by
            refine List.ext_getElem (by simp [slotRead_length eS dec ω hps_le]) fun k h1 h2 => ?_
            have hk : k < ps.length := by simpa using h1
            have hk_cap : k < newCap := lt_of_lt_of_le hk hps_le
            let tk := eS ⟨k, hk_cap⟩
            have hask_tk : askFn tk ω = some (pkt (ps[k]'hk)) := by
              dsimp only [askFn, T_LR]
              rw [dif_neg (show ¬ tk.val < left.T by
                  change ¬ left.T + right.T + k < left.T; omega),
                dif_neg (show ¬ tk.val < left.T + right.T by
                  change ¬ left.T + right.T + k < left.T + right.T; omega), hL, hR]
              dsimp only
              have hsub : tk.val - (left.T + right.T) = k := by
                change left.T + right.T + k - (left.T + right.T) = k; omega
              rw [hsub]
              change (ps[k]?).map pkt = some (pkt (ps[k]'hk))
              rw [List.getElem?_eq_getElem hk]
              rfl
            have hwtk : ω tk = z (pkt (ps[k]'hk)) :=
              hfr tk _ (hfresh_fn tk ω _ hask_tk)
            rw [List.getElem_map, slotRead_getElem eS dec ω hps_le k h2]
            exact congrArg dec hwtk.symm
          dsimp only
          change (if ((ps.map fun pq => dec (z (pkt pq))).Nodup ∧
              oldCap ≤ (ps.map fun pq => dec (z (pkt pq))).length) then _ else none) =
            (if ((slotRead eS dec ω ps.length).Nodup ∧
              oldCap ≤ (slotRead eS dec ω ps.length).length) then _ else none)
          rw [hzs_eq]
    slot_spec := by
      intro ω zs he
      dsimp only at he
      cases hL : left.evalSlot (ω ∘ eL) with
      | none => rw [hL] at he; cases he
      | some xs =>
        cases hR : right.evalSlot (ω ∘ eR) with
        | none => rw [hL, hR] at he; cases he
        | some ys =>
          rw [hL, hR] at he
          dsimp only at he
          split_ifs at he with hcond
          cases he
          have hps_le : ((disc agree xs ys (stopStep xs ys)).take newCap).length ≤ newCap :=
            List.length_take_le _ _
          exact ⟨hcond.1, hcond.2, by rw [slotRead_length eS dec ω hps_le]; exact hps_le⟩
    slot_entry := by
      intro ω zs k hk he
      have ⟨len, hlen, heq⟩ : ∃ len, len ≤ newCap ∧ slotRead eS dec ω len = zs := by
        have he' := he
        dsimp only at he'
        cases hL : left.evalSlot (ω ∘ eL) with
        | none => rw [hL] at he'; cases he'
        | some xs =>
          cases hR : right.evalSlot (ω ∘ eR) with
          | none => rw [hL, hR] at he'; cases he'
          | some ys =>
            rw [hL, hR] at he'
            dsimp only at he'
            split_ifs at he' with hcond
            exact ⟨((disc agree xs ys (stopStep xs ys)).take newCap).length,
              List.length_take_le _ _, Option.some.inj he'⟩
      exact slotRead_entry_of_eq eS dec ω hlen heq k hk _
    oldShort := fun ω =>
      (∃ xs ys, left.evalSlot (ω ∘ eL) = some xs ∧ right.evalSlot (ω ∘ eR) = some ys ∧
        ((disc agree xs ys (stopStep xs ys)).take newCap).length < oldCap) ∨
      left.oldShort (ω ∘ eL) ∨ right.oldShort (ω ∘ eR)
    repPairs := (mapPairs eL left.repPairs ∪ mapPairs eR right.repPairs) ∪ orderedSlotPairs eS
    rep_sep := by
      intro p hp
      rcases mem_union.mp hp with h12 | h3
      · rcases mem_union.mp h12 with h1 | h2
        · exact mapPairs_sep eL left.rep_sep p h1
        · exact mapPairs_sep eR right.rep_sep p h2
      · exact orderedSlotPairs_sep eS p h3
    fail_cover := by
      intro ω hnone
      dsimp only at hnone
      cases hL : left.evalSlot (ω ∘ eL) with
      | none =>
        rcases left.fail_cover (ω ∘ eL) hL with holdL | ⟨p, hp, hlow_eq⟩
        · exact Or.inl (Or.inr (Or.inl holdL))
        · exact Or.inr ⟨(eL p.1, eL p.2),
            mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨p, hp, rfl⟩)), hlow_eq⟩
      | some xs =>
        cases hR : right.evalSlot (ω ∘ eR) with
        | none =>
          rcases right.fail_cover (ω ∘ eR) hR with holdR | ⟨p, hp, hlow_eq⟩
          · exact Or.inl (Or.inr (Or.inr holdR))
          · exact Or.inr ⟨(eR p.1, eR p.2),
              mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨p, hp, rfl⟩)), hlow_eq⟩
        | some ys =>
          rw [hL, hR] at hnone
          dsimp only at hnone
          split_ifs at hnone with hcond
          let ps := (disc agree xs ys (stopStep xs ys)).take newCap
          have hps_le : ps.length ≤ newCap := List.length_take_le _ _
          by_cases hlen : oldCap ≤ ps.length
          · have hzs_len : oldCap ≤ (slotRead eS dec ω ps.length).length := by
              rw [slotRead_length eS dec ω hps_le]; exact hlen
            have hnot_nd : ¬ (slotRead eS dec ω ps.length).Nodup :=
              fun hnd => hcond ⟨hnd, hzs_len⟩
            obtain ⟨p, hp, hlow_eq⟩ := slotRead_not_nodup_cover eS dec hlow ω hnot_nd
            exact Or.inr ⟨p, mem_union_right _ hp, hlow_eq⟩
          · exact Or.inl (Or.inl ⟨xs, ys, rfl, rfl, Nat.lt_of_not_le hlen⟩) }

/-- Modulus-`1` `joinNode` with `oldCap = newCap ≤ m * m` over full children has `oldShort = False`. -/
theorem joinNode_mod_one_no_oldShort [DecidableEq V]
    (cap m : ℕ) (hcap : cap ≤ m * m)
    (left right : TreeModel Q V)
    (hL_old : left.oldCap = m) (hL_new : left.newCap = m)
    (hR_old : right.oldCap = m) (hR_new : right.newCap = m)
    (hdisjLR : Disjoint left.region right.region)
    (pkt : V × V ↪ Q)
    (hdisjPkt : Disjoint (left.region ∪ right.region) (Set.range pkt))
    (dec : Ans → V)
    (hlow : ∀ a b : Ans, dec a = dec b → lowBits 119 a = lowBits 119 b)
    (hL_clear : ∀ ω, ¬ left.oldShort ω)
    (hR_clear : ∀ ω, ¬ right.oldShort ω) :
    ∀ ω, ¬ (joinNode (fun _ _ => true) cap cap le_rfl left right hdisjLR pkt hdisjPkt dec hlow).oldShort ω := by
  rintro ω (⟨xs, ys, hL, hR, hlt⟩ | hLo | hRo)
  · obtain ⟨_, hL1, hL2⟩ := left.slot_spec _ xs hL
    obtain ⟨_, hR1, hR2⟩ := right.slot_spec _ ys hR
    have hx : xs.length = m := by omega
    have hy : ys.length = m := by omega
    rw [disc_mod_one_full xs ys hx hy hcap] at hlt
    exact Nat.lt_irrefl _ hlt
  · exact hL_clear _ hLo
  · exact hR_clear _ hRo

/-- Inductive `Orders.Owner` step for a power-of-two `joinNode` (`oldShort` shortage certificate). -/
theorem joinNode_oldShort_owner [DecidableEq V] {T_amb b m : ℕ} (hb : b ≤ 256)
    (agree : V → V → Bool)
    (oldCap newCap : ℕ) (hold_new : oldCap ≤ newCap)
    (left right : TreeModel Q V)
    (hL_old : m ≤ left.oldCap) (hR_old : m ≤ right.oldCap)
    (hagree : ∀ a1 a2 : Ans,
      agree (left.outDec a1) (right.outDec a2) = decide (lowBits b a1 = lowBits b a2))
    (hdisjLR : Disjoint left.region right.region)
    (pkt : V × V ↪ Q)
    (hdisjPkt : Disjoint (left.region ∪ right.region) (Set.range pkt))
    (dec : Ans → V)
    (hlow119 : ∀ a1 a2 : Ans, dec a1 = dec a2 → lowBits 119 a1 = lowBits 119 a2)
    (emb : Fin ((left.T + right.T) + newCap) ↪ Fin T_amb)
    {xs_prof : List (ℕ × ℕ)}
    (oL : Owner m xs_prof (fun ω =>
      left.oldShort (ω ∘ ((embAddLeft left.T right.T).trans
        (embAddLeft (left.T + right.T) newCap) |>.trans emb))))
    (oR : Owner m xs_prof (fun ω =>
      right.oldShort (ω ∘ ((embAddRight left.T right.T).trans
        (embAddLeft (left.T + right.T) newCap) |>.trans emb)))) :
    Owner oldCap ((b, m) :: xs_prof) (fun ω =>
      (joinNode agree oldCap newCap hold_new left right hdisjLR pkt hdisjPkt dec hlow119).oldShort
        (ω ∘ emb)) := by
  let T_LR := left.T + right.T
  let eL := (embAddLeft left.T right.T).trans (embAddLeft T_LR newCap)
  let eR := (embAddRight left.T right.T).trans (embAddLeft T_LR newCap)
  have hmL : m ≤ left.newCap := hL_old.trans left.old_le_new
  have hmR : m ≤ right.newCap := hR_old.trans right.old_le_new
  let sL : Fin m ↪ Fin T_amb := left.prefixSlots hmL (eL.trans emb)
  let sR : Fin m ↪ Fin T_amb := right.prefixSlots hmR (eR.trans emb)
  have hdisj_sLR : Disjoint (univ.map sL) (univ.map sR) := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    obtain ⟨i, _, rfl⟩ := mem_map.mp hxL
    obtain ⟨j, _, heq⟩ := mem_map.mp hxR
    have hinj := (embAddLeft T_LR newCap |>.trans emb).injective heq
    exact embAdd_disjoint left.T right.T _ _ hinj.symm
  let here : (Fin T_amb → Ans) → Prop := fun ω =>
    ∃ xs ys, left.evalSlot ((ω ∘ emb) ∘ eL) = some xs ∧
      right.evalSlot ((ω ∘ emb) ∘ eR) = some ys ∧
      ((disc agree xs ys (stopStep xs ys)).take newCap).length < oldCap
  refine Owner.node (here := here) (fun _ h => h) ?_ oL oR
  refine slot_join hb (univ.map sL) (univ.map sR) hdisj_sLR (by simp) (by simp) ?_
  rintro ω ⟨xs, ys, hL, hR, hlt⟩
  have hxs_len : m ≤ xs.length := hL_old.trans (left.slot_spec _ xs hL).2.1
  have hys_len : m ≤ ys.length := hR_old.trans (right.slot_spec _ ys hR).2.1
  have hcnt := disc_length_eq_cntS agree (lowBits b) left.outDec right.outDec hagree sL sR ω xs ys
    hxs_len hys_len
    (fun k hk => left.slot_entry _ xs k (lt_of_lt_of_le hk hxs_len) hL)
    (fun k hk => right.slot_entry _ ys k (lt_of_lt_of_le hk hys_len) hR)
  have hpre := (disc_prefix agree xs ys (two_mul_le_stopStep xs ys hxs_len hys_len)).length_le
  rw [List.length_take] at hlt
  omega

/-- Enlarged-shortage `Orders.Owner` step on `(evalSlot = some zs ∧ zs.length < n_out)` for
Owner changed levels (`extraOwner u`) and HT0 changed non-root levels (`extraHT`). -/
theorem joinNode_extraShort_owner [DecidableEq V] {T_amb b m n_out : ℕ} (hb : b ≤ 256)
    (agree : V → V → Bool)
    (oldCap newCap : ℕ) (hold_new : oldCap ≤ newCap) (hn_out : n_out ≤ newCap)
    (left right : TreeModel Q V)
    (hL_new : m ≤ left.newCap) (hR_new : m ≤ right.newCap)
    (hagree : ∀ a1 a2 : Ans,
      agree (left.outDec a1) (right.outDec a2) = decide (lowBits b a1 = lowBits b a2))
    (hdisjLR : Disjoint left.region right.region)
    (pkt : V × V ↪ Q)
    (hdisjPkt : Disjoint (left.region ∪ right.region) (Set.range pkt))
    (dec : Ans → V)
    (hlow119 : ∀ a1 a2 : Ans, dec a1 = dec a2 → lowBits 119 a1 = lowBits 119 a2)
    (emb : Fin ((left.T + right.T) + newCap) ↪ Fin T_amb)
    {xs_prof : List (ℕ × ℕ)}
    (oL : Owner m xs_prof (fun ω => ∃ xs,
      left.evalSlot (ω ∘ ((embAddLeft left.T right.T).trans
        (embAddLeft (left.T + right.T) newCap) |>.trans emb)) = some xs ∧ xs.length < m))
    (oR : Owner m xs_prof (fun ω => ∃ ys,
      right.evalSlot (ω ∘ ((embAddRight left.T right.T).trans
        (embAddLeft (left.T + right.T) newCap) |>.trans emb)) = some ys ∧ ys.length < m)) :
    Owner n_out ((b, m) :: xs_prof) (fun ω => ∃ zs,
      (joinNode agree oldCap newCap hold_new left right hdisjLR pkt hdisjPkt dec hlow119).evalSlot
        (ω ∘ emb) = some zs ∧ zs.length < n_out) := by
  let T_LR := left.T + right.T
  let eL := (embAddLeft left.T right.T).trans (embAddLeft T_LR newCap)
  let eR := (embAddRight left.T right.T).trans (embAddLeft T_LR newCap)
  let sL : Fin m ↪ Fin T_amb := left.prefixSlots hL_new (eL.trans emb)
  let sR : Fin m ↪ Fin T_amb := right.prefixSlots hR_new (eR.trans emb)
  have hdisj_sLR : Disjoint (univ.map sL) (univ.map sR) := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    obtain ⟨i, _, rfl⟩ := mem_map.mp hxL
    obtain ⟨j, _, heq⟩ := mem_map.mp hxR
    have hinj := (embAddLeft T_LR newCap |>.trans emb).injective heq
    exact embAdd_disjoint left.T right.T _ _ hinj.symm
  let here : (Fin T_amb → Ans) → Prop := fun ω =>
    ∃ xs ys, left.evalSlot ((ω ∘ emb) ∘ eL) = some xs ∧
      right.evalSlot ((ω ∘ emb) ∘ eR) = some ys ∧
      m ≤ xs.length ∧ m ≤ ys.length ∧
      ((disc agree xs ys (stopStep xs ys)).take newCap).length < n_out
  refine Owner.node (here := here) ?_ ?_ oL oR
  · rintro ω ⟨zs, hev, hlt⟩
    dsimp only [joinNode] at hev
    cases hL : left.evalSlot ((ω ∘ emb) ∘ eL) with
    | none => rw [hL] at hev; cases hev
    | some xs =>
      cases hR : right.evalSlot ((ω ∘ emb) ∘ eR) with
      | none => rw [hL, hR] at hev; cases hev
      | some ys =>
        rw [hL, hR] at hev
        dsimp only at hev
        split_ifs at hev with hcond
        cases hev
        have hps_le : ((disc agree xs ys (stopStep xs ys)).take newCap).length ≤ newCap :=
          List.length_take_le _ _
        rw [slotRead_length _ _ _ hps_le] at hlt
        by_cases hx : xs.length < m
        · exact Or.inr (Or.inl ⟨xs, hL, hx⟩)
        · by_cases hy : ys.length < m
          · exact Or.inr (Or.inr ⟨ys, hR, hy⟩)
          · exact Or.inl ⟨xs, ys, hL, hR, Nat.le_of_not_lt hx, Nat.le_of_not_lt hy, hlt⟩
  · refine slot_join hb (univ.map sL) (univ.map sR) hdisj_sLR (by simp) (by simp) ?_
    rintro ω ⟨xs, ys, hL, hR, hxs_len, hys_len, hlt⟩
    have hcnt := disc_length_eq_cntS agree (lowBits b) left.outDec right.outDec hagree sL sR ω xs ys
      hxs_len hys_len
      (fun k hk => left.slot_entry _ xs k (lt_of_lt_of_le hk hxs_len) hL)
      (fun k hk => right.slot_entry _ ys k (lt_of_lt_of_le hk hys_len) hR)
    have hpre := (disc_prefix agree xs ys (two_mul_le_stopStep xs ys hxs_len hys_len)).length_le
    rw [List.length_take] at hlt
    omega

/-- Unchanged subtree base case for `extraOwner` / `extraHT`: any node with `oldCap = newCap`
cannot satisfy `evalSlot = some zs ∧ zs.length < oldCap`. -/
theorem unchanged_extraShort_empty (M : TreeModel Q V) {T_amb : ℕ}
    (emb : Fin M.T ↪ Fin T_amb) :
    Owner M.oldCap [] (fun ω : Fin T_amb → Ans =>
      ∃ zs, M.evalSlot (ω ∘ emb) = some zs ∧ zs.length < M.oldCap) :=
  Owner.empty M.oldCap _ fun ω ⟨zs, hev, hlt⟩ =>
    not_lt_of_ge (M.slot_spec (ω ∘ emb) zs hev).2.1 hlt

/-- Charged HT join `Fixed` witness for `Orders.Upper`: at depth `d : Fin 8` of HT `k : Fin 3`,
`hereOldShort` implies `(Fixed.mk I J ...).short (lowBits 120 ∘ ω)`. -/
def joinNodeFixedSite {T_amb : ℕ} (k : Fin 3) (d : Fin 8)
    (left right : TreeModel Q V) (newCap : ℕ)
    (hL_old : (widths k).get d.succ ≤ left.oldCap)
    (hR_old : (widths k).get d.succ ≤ right.oldCap)
    (emb : Fin ((left.T + right.T) + newCap) ↪ Fin T_amb) :
    Fixed k d T_amb :=
  let T_LR := left.T + right.T
  let eL := (embAddLeft left.T right.T).trans (embAddLeft T_LR newCap)
  let eR := (embAddRight left.T right.T).trans (embAddLeft T_LR newCap)
  let sL := left.prefixSlots (hL_old.trans left.old_le_new) (eL.trans emb)
  let sR := right.prefixSlots (hR_old.trans right.old_le_new) (eR.trans emb)
  { left := univ.map sL
    right := univ.map sR
    disjoint := by
      rw [Finset.disjoint_left]
      intro x hxL hxR
      obtain ⟨i, _, rfl⟩ := mem_map.mp hxL
      obtain ⟨j, _, heq⟩ := mem_map.mp hxR
      have hinj := (embAddLeft T_LR newCap |>.trans emb).injective heq
      exact embAdd_disjoint left.T right.T _ _ hinj.symm
    left_size := by simp
    right_size := by simp }

theorem joinNode_fixed_short {T_amb : ℕ} (k : Fin 3) (d : Fin 8)
    (agree : V → V → Bool)
    (newCap : ℕ) (hold_new : (widths k).get d.castSucc ≤ newCap)
    (left right : TreeModel Q V)
    (hL_old : (widths k).get d.succ ≤ left.oldCap)
    (hR_old : (widths k).get d.succ ≤ right.oldCap)
    (hagree : ∀ a1 a2 : Ans, agree (left.outDec a1) (right.outDec a2) =
      decide ((lowBits 120 a1).val % (moduli k).get d = (lowBits 120 a2).val % (moduli k).get d))
    (emb : Fin ((left.T + right.T) + newCap) ↪ Fin T_amb)
    (ω : Fin T_amb → Ans) (xs ys : List V)
    (hL : left.evalSlot ((ω ∘ emb) ∘ ((embAddLeft left.T right.T).trans
      (embAddLeft (left.T + right.T) newCap))) = some xs)
    (hR : right.evalSlot ((ω ∘ emb) ∘ ((embAddRight left.T right.T).trans
      (embAddLeft (left.T + right.T) newCap))) = some ys)
    (hlt : ((disc agree xs ys (stopStep xs ys)).take newCap).length <
      (widths k).get d.castSucc) :
    (joinNodeFixedSite k d left right newCap hL_old hR_old emb).short
      (fun t => lowBits 120 (ω t)) := by
  let m := (widths k).get d.succ
  let mod := (moduli k).get d
  have hxs_len : m ≤ xs.length := hL_old.trans (left.slot_spec _ xs hL).2.1
  have hys_len : m ≤ ys.length := hR_old.trans (right.slot_spec _ ys hR).2.1
  let T_LR := left.T + right.T
  let eL := (embAddLeft left.T right.T).trans (embAddLeft T_LR newCap)
  let eR := (embAddRight left.T right.T).trans (embAddLeft T_LR newCap)
  let sL := left.prefixSlots (hL_old.trans left.old_le_new) (eL.trans emb)
  let sR := right.prefixSlots (hR_old.trans right.old_le_new) (eR.trans emb)
  have hcnt := disc_length_eq_cntS agree (fun a => (lowBits 120 a).val % mod)
    left.outDec right.outDec hagree sL sR ω xs ys hxs_len hys_len
    (fun idx hidx => left.slot_entry _ xs idx (lt_of_lt_of_le hidx hxs_len) hL)
    (fun idx hidx => right.slot_entry _ ys idx (lt_of_lt_of_le hidx hys_len) hR)
  have hpre := (disc_prefix agree xs ys (two_mul_le_stopStep xs ys hxs_len hys_len)).length_le
  rw [List.length_take] at hlt
  have hlt_disc : (disc agree xs ys (2 * m)).length < (widths k).get d.castSucc := by omega
  rw [hcnt] at hlt_disc
  simpa only [Fixed.short, joinNodeFixedSite, cntS] using hlt_disc

/-- A deficient full old child square yields the same charged fixed-site shortage,
even if the enlarged join later succeeds. -/
theorem joinNode_fixed_short_of_old_square {T_amb : ℕ} (k : Fin 3) (d : Fin 8)
    (agree : V → V → Bool) (newCap : ℕ)
    (left right : TreeModel Q V)
    (hL_old : (widths k).get d.succ ≤ left.oldCap)
    (hR_old : (widths k).get d.succ ≤ right.oldCap)
    (hagree : ∀ a1 a2 : Ans, agree (left.outDec a1) (right.outDec a2) =
      decide ((lowBits 120 a1).val % (moduli k).get d =
        (lowBits 120 a2).val % (moduli k).get d))
    (emb : Fin ((left.T + right.T) + newCap) ↪ Fin T_amb)
    (ω : Fin T_amb → Ans) (xs ys : List V)
    (hL : left.evalSlot ((ω ∘ emb) ∘ ((embAddLeft left.T right.T).trans
      (embAddLeft (left.T + right.T) newCap))) = some xs)
    (hR : right.evalSlot ((ω ∘ emb) ∘ ((embAddRight left.T right.T).trans
      (embAddLeft (left.T + right.T) newCap))) = some ys)
    (hlt : (disc agree xs ys (2 * (widths k).get d.succ)).length <
      (widths k).get d.castSucc) :
    (joinNodeFixedSite k d left right newCap hL_old hR_old emb).short
      (fun t => lowBits 120 (ω t)) := by
  let m := (widths k).get d.succ
  let mod := (moduli k).get d
  have hxs_len : m ≤ xs.length := hL_old.trans (left.slot_spec _ xs hL).2.1
  have hys_len : m ≤ ys.length := hR_old.trans (right.slot_spec _ ys hR).2.1
  let T_LR := left.T + right.T
  let eL := (embAddLeft left.T right.T).trans (embAddLeft T_LR newCap)
  let eR := (embAddRight left.T right.T).trans (embAddLeft T_LR newCap)
  let sL := left.prefixSlots (hL_old.trans left.old_le_new) (eL.trans emb)
  let sR := right.prefixSlots (hR_old.trans right.old_le_new) (eR.trans emb)
  have hcnt := disc_length_eq_cntS agree (fun a => (lowBits 120 a).val % mod)
    left.outDec right.outDec hagree sL sR ω xs ys hxs_len hys_len
    (fun idx hidx => left.slot_entry _ xs idx (lt_of_lt_of_le hidx hxs_len) hL)
    (fun idx hidx => right.slot_entry _ ys idx (lt_of_lt_of_le hidx hys_len) hR)
  change (disc agree xs ys (2 * m)).length < (widths k).get d.castSucc at hlt
  rw [hcnt] at hlt
  simpa only [Fixed.short, joinNodeFixedSite, cntS] using hlt

#print axioms joinNode_fixed_short_of_old_square

end TreeModel

/-! ### 3. Nondraw `RootModel Q V`: `rootOf`, `ovfOf`, zero twins, stopped order, and `CapEvents` -/

/-- Root matching test at row `i : Fin 4` (`rowMod = [128, 124, 78, 90]`). -/
def rootAgree (i : Fin 4) (x y : Label) : Bool :=
  decide (x.val % 2 ^ 120 % rowMod i.val = y.val % 2 ^ 120 % rowMod i.val)

/-- Two disjoint root-child `TreeModel`s paired with an injective 128-bit `Label` projection
preserving the low 120 bits (for root matching and 257-entry bucket accounting). -/
structure RootModel (Q V : Type) (i : Fin 4) where
  left : TreeModel Q V
  right : TreeModel Q V
  disjoint : Disjoint left.region right.region
  left_old : left.oldCap = oldWidth i.val
  right_old : right.oldCap = oldWidth i.val
  left_new : left.newCap = width i.val
  right_new : right.newCap = width i.val
  toLabel : V ↪ Label
  label_mod_left : ∀ a : Ans,
    (toLabel (left.outDec a)).val % 2 ^ 120 % rowMod i.val = label120 (rowMod i.val) a
  label_mod_right : ∀ a : Ans,
    (toLabel (right.outDec a)).val % 2 ^ 120 % rowMod i.val = label120 (rowMod i.val) a

namespace RootModel

variable {Q V : Type} {i : Fin 4} (M : RootModel Q V i)

/-- Combined slot count `left.T + right.T` (root offers are drawn from the separate draw factor). -/
abbrev T : ℕ := M.left.T + M.right.T

abbrev eL : Fin M.left.T ↪ Fin M.T := embAddLeft M.left.T M.right.T
abbrev eR : Fin M.right.T ↪ Fin M.T := embAddRight M.left.T M.right.T

/-- Combined causal nondraw query schedule across both root-child subtrees. -/
def ask (t : Fin M.T) (ω : Fin M.T → Ans) : Option Q :=
  if ht : t.val < M.left.T then
    M.left.ask ⟨t.val, ht⟩ (ω ∘ M.eL)
  else
    M.right.ask ⟨t.val - M.left.T, by
      have h : t.val < M.left.T + M.right.T := t.isLt; omega⟩ (ω ∘ M.eR)

theorem causal : Causal M.ask := by
  intro t ω1 ω2 hprev
  have ht_ub : t.val < M.left.T + M.right.T := t.isLt
  dsimp only [ask]
  split_ifs with ht
  · exact M.left.causal ⟨t.val, ht⟩ (ω1 ∘ M.eL) (ω2 ∘ M.eL) fun s hs =>
      hprev (M.eL s) hs
  · exact M.right.causal ⟨t.val - M.left.T, by omega⟩ (ω1 ∘ M.eR) (ω2 ∘ M.eR) fun s hs =>
      hprev (M.eR s) (by
        have hv : (M.eR s).val = M.left.T + s.val := rfl
        have hst : s.val < t.val - M.left.T := hs
        omega)

theorem always_fresh (t : Fin M.T) (ω : Fin M.T → Ans) (q : Q)
    (hq : M.ask t ω = some q) : FreshAt M.ask t ω q := by
  have ht_ub : t.val < M.left.T + M.right.T := t.isLt
  refine ⟨hq, fun s hs heq => ?_⟩
  have hs_ub : s.val < M.left.T + M.right.T := s.isLt
  dsimp only [ask] at hq heq
  split_ifs at hq with ht
  · have hsL : s.val < M.left.T := lt_trans hs ht
    rw [dif_pos hsL] at heq
    exact (M.left.always_fresh ⟨t.val, ht⟩ (ω ∘ M.eL) q hq).2 ⟨s.val, hsL⟩ hs heq
  · split_ifs at heq with hsL
    · have hqL := M.left.in_region ⟨s.val, hsL⟩ (ω ∘ M.eL) q heq
      have hqR := M.right.in_region ⟨t.val - M.left.T, by omega⟩ (ω ∘ M.eR) q hq
      exact Set.disjoint_left.mp M.disjoint hqL hqR
    · exact (M.right.always_fresh ⟨t.val - M.left.T, by omega⟩ (ω ∘ M.eR) q hq).2
        ⟨s.val - M.left.T, by omega⟩ (by dsimp; omega) heq

/-- Untruncated root-child label lists when both subtrees succeed with zero repeats and all old
capacities met. -/
def rawPhys (z : Q → Ans) : Option (List Label × List Label) :=
  match M.left.evalPhys z, M.right.evalPhys z with
  | some xs, some ys => some (xs.map M.toLabel, ys.map M.toLabel)
  | _, _ => none

def rawSlot (ω : Fin M.T → Ans) : Option (List Label × List Label) :=
  match M.left.evalSlot (ω ∘ M.eL), M.right.evalSlot (ω ∘ M.eR) with
  | some xs, some ys => some (xs.map M.toLabel, ys.map M.toLabel)
  | _, _ => none

theorem rawPhys_none_left (z : Q → Ans) (hL : M.left.evalPhys z = none) :
    M.rawPhys z = none := by unfold rawPhys; rw [hL]

theorem rawPhys_none_right (z : Q → Ans) (xs : List V)
    (hL : M.left.evalPhys z = some xs) (hR : M.right.evalPhys z = none) :
    M.rawPhys z = none := by unfold rawPhys; rw [hL, hR]

theorem rawPhys_some (z : Q → Ans) (xs ys : List V)
    (hL : M.left.evalPhys z = some xs) (hR : M.right.evalPhys z = some ys) :
    M.rawPhys z = some (xs.map M.toLabel, ys.map M.toLabel) := by unfold rawPhys; rw [hL, hR]

theorem rawSlot_none_left (ω : Fin M.T → Ans) (hL : M.left.evalSlot (ω ∘ M.eL) = none) :
    M.rawSlot ω = none := by unfold rawSlot; rw [hL]

theorem rawSlot_none_right (ω : Fin M.T → Ans) (xs : List V)
    (hL : M.left.evalSlot (ω ∘ M.eL) = some xs) (hR : M.right.evalSlot (ω ∘ M.eR) = none) :
    M.rawSlot ω = none := by unfold rawSlot; rw [hL, hR]

theorem rawSlot_some (ω : Fin M.T → Ans) (xs ys : List V)
    (hL : M.left.evalSlot (ω ∘ M.eL) = some xs) (hR : M.right.evalSlot (ω ∘ M.eR) = some ys) :
    M.rawSlot ω = some (xs.map M.toLabel, ys.map M.toLabel) := by unfold rawSlot; rw [hL, hR]

theorem raw_coupled_eq (z : Q → Ans) (ω : Fin M.T → Ans)
    (hfr : ∀ t q, FreshAt M.ask t ω q → ω t = z q) :
    M.rawPhys z = M.rawSlot ω := by
  have hL : M.left.evalPhys z = M.left.evalSlot (ω ∘ M.eL) := by
    refine M.left.coupled_eq z (ω ∘ M.eL) fun s q hs => ?_
    have hask : M.ask (M.eL s) ω = some q := by
      dsimp only [ask]
      rw [dif_pos (show (M.eL s).val < M.left.T from s.isLt)]
      exact hs.1
    exact hfr (M.eL s) q (M.always_fresh (M.eL s) ω q hask)
  have hR : M.right.evalPhys z = M.right.evalSlot (ω ∘ M.eR) := by
    refine M.right.coupled_eq z (ω ∘ M.eR) fun s q hs => ?_
    have hask : M.ask (M.eR s) ω = some q := by
      dsimp only [ask]
      rw [dif_neg (show ¬ (M.eR s).val < M.left.T by
        change ¬ M.left.T + s.val < M.left.T; omega)]
      have hsub : (⟨(M.eR s).val - M.left.T, by
          have := s.isLt; change M.left.T + s.val - M.left.T < M.right.T; omega⟩ :
          Fin M.right.T) = s :=
        Fin.ext (by change M.left.T + s.val - M.left.T = s.val; omega)
      rw [hsub]
      exact hs.1
    exact hfr (M.eR s) q (M.always_fresh (M.eR s) ω q hask)
  unfold rawPhys rawSlot
  rw [hL, hR]

/-- Concrete nondraw `Orders.Root` realization with stopped lazy half-step truncation
`stopStep L R = min (2 * L.length) (2 * R.length + 1)`. -/
def rootFromRaw (i : Fin 4) : Option (List Label × List Label) → Root
  | none => ⟨[], [], rootAgree i⟩
  | some (L, R) =>
    let s := stopStep L R
    ⟨L.take ((s + 1) / 2), R.take (s / 2), rootAgree i⟩

/-- The stopped root retains the entire old square when both underlying
child lists have at least the old width. -/
theorem rootFromRaw_old_square (i : Fin 4) (L R : List Label) (m : ℕ)
    (hL : m ≤ L.length) (hR : m ≤ R.length) :
    disc (rootAgree i) (rootFromRaw i (some (L,R))).left
      (rootFromRaw i (some (L,R))).right (2*m) =
      disc (rootAgree i) L R (2*m) := by
  let x := rootFromRaw i (some (L,R))
  let y : Root := ⟨L,R,rootAgree i⟩
  have hs : 2*m ≤ stopStep L R := two_mul_le_stopStep L R hL hR
  have hx : x.left.take m = L.take m := by
    change (L.take ((stopStep L R + 1) / 2)).take m = L.take m
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have hy : x.right.take m = R.take m := by
    change (R.take (stopStep L R / 2)).take m = R.take m
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have sqx := x.square m (2*m) (by omega)
  have sqy := y.square m (2*m) (by omega)
  change disc (rootAgree i) x.left x.right (2*m) =
    disc (rootAgree i) L R (2*m)
  calc
    disc (rootAgree i) x.left x.right (2*m) =
        disc (rootAgree i) (x.left.take m) (x.right.take m) (2*m) := sqx.symm
    _ = disc (rootAgree i) (L.take m) (R.take m) (2*m) := by rw [hx,hy]
    _ = disc (rootAgree i) L R (2*m) := sqy

#print axioms rootFromRaw_old_square

def rootOf (z : Q → Ans) : Root := rootFromRaw i (M.rawPhys z)
def rootSlot (ω : Fin M.T → Ans) : Root := rootFromRaw i (M.rawSlot ω)

/-- Concrete root-child 257-entry bucket-overflow predicate on `Q → Ans`. -/
def ovfFromRaw (i : Fin 4) : Option (List Label × List Label) → Prop
  | none => False
  | some (L, R) =>
    (∃ b < rowMod i.val, 257 ≤ (L.filter (fun x => x.val % 2 ^ 120 % rowMod i.val = b)).length) ∨
    (∃ b < rowMod i.val, 257 ≤ (R.filter (fun x => x.val % 2 ^ 120 % rowMod i.val = b)).length)

def ovfOf (z : Q → Ans) : Prop := ovfFromRaw i (M.rawPhys z)
def ovfSlot (ω : Fin M.T → Ans) : Prop := ovfFromRaw i (M.rawSlot ω)

private theorem offers_pos (j : Fin 4) : 0 < (data j.val).offers := by
  fin_cases j <;> decide +kernel

private theorem not_good_rootFromRaw_none (j : Fin 4) :
    ¬ (rootFromRaw j none).Good j := by
  intro hg
  have hnil : ∀ t, disc (rootAgree j) [] [] t = [] := fun t => by
    induction t with
    | zero => rfl
    | succ t ih => simp [disc, newp, ih]
  have h0 : ((rootFromRaw j none).draws (oldWidth j.val)).length = 0 := by
    simp [rootFromRaw, Root.draws, hnil]
  have := hg.2.2
  rw [h0] at this
  exact Nat.not_le_of_gt (offers_pos j) this

/-- A good root slot order has two successfully evaluated child lists. -/
theorem rootSlot_good_children (ω : Fin M.T → Ans)
    (hg : (M.rootSlot ω).Good i) :
    ∃ xs ys, M.left.evalSlot (ω ∘ M.eL) = some xs ∧
      M.right.evalSlot (ω ∘ M.eR) = some ys := by
  cases hL : M.left.evalSlot (ω ∘ M.eL) with
  | none =>
      unfold rootSlot at hg
      rw [M.rawSlot_none_left ω hL] at hg
      exact (not_good_rootFromRaw_none i hg).elim
  | some xs =>
      cases hR : M.right.evalSlot (ω ∘ M.eR) with
      | none =>
          unfold rootSlot at hg
          rw [M.rawSlot_none_right ω xs hL hR] at hg
          exact (not_good_rootFromRaw_none i hg).elim
      | some ys => exact ⟨xs, ys, hL, hR⟩

#print axioms rootSlot_good_children

/-- A good completed root supplies its offer demand in the full old
square of the two successful child slot lists. -/
theorem rootSlot_good_old_square (ω : Fin M.T → Ans)
    (good : (M.rootSlot ω).Good i) :
    ∃ xs ys, M.left.evalSlot (ω ∘ M.eL) = some xs ∧
      M.right.evalSlot (ω ∘ M.eR) = some ys ∧
      (data i.val).offers ≤
        (disc (rootAgree i) (xs.map M.toLabel)
          (ys.map M.toLabel) (2 * oldWidth i.val)).length := by
  obtain ⟨xs, ys, hL, hR⟩ := M.rootSlot_good_children ω good
  have lenL : oldWidth i.val ≤ xs.length :=
    M.left_old ▸ (M.left.slot_spec _ xs hL).2.1
  have lenR : oldWidth i.val ≤ ys.length :=
    M.right_old ▸ (M.right.slot_spec _ ys hR).2.1
  have mapL : oldWidth i.val ≤ (xs.map M.toLabel).length := by
    simpa only [List.length_map] using lenL
  have mapR : oldWidth i.val ≤ (ys.map M.toLabel).length := by
    simpa only [List.length_map] using lenR
  have count := good.2.2
  unfold rootSlot at count
  rw [M.rawSlot_some ω xs ys hL hR] at count
  simp only [Root.draws, List.length_map] at count
  rw [rootFromRaw_old_square i (xs.map M.toLabel) (ys.map M.toLabel)
    (oldWidth i.val) mapL mapR] at count
  exact ⟨xs, ys, hL, hR, count⟩

#print axioms rootSlot_good_old_square

/-- Unconditional `Nodup` of `left`, `right`, and `order i` for every `z : Q → Ans`. -/
theorem rootOf_nodup [DecidableEq Q] (z : Q → Ans) :
    (M.rootOf z).left.Nodup ∧ (M.rootOf z).right.Nodup ∧ ((M.rootOf z).order i).Nodup := by
  cases hL : M.left.evalPhys z with
  | none =>
    unfold rootOf
    rw [M.rawPhys_none_left z hL]
    dsimp only [rootFromRaw]
    refine ⟨List.nodup_nil, List.nodup_nil, ?_⟩
    exact ((disc_nodup _ _ _ List.nodup_nil List.nodup_nil _).map pack_injective).sublist
      (List.take_sublist _ _)
  | some xs =>
    cases hR : M.right.evalPhys z with
    | none =>
      unfold rootOf
      rw [M.rawPhys_none_right z xs hL hR]
      dsimp only [rootFromRaw]
      refine ⟨List.nodup_nil, List.nodup_nil, ?_⟩
      exact ((disc_nodup _ _ _ List.nodup_nil List.nodup_nil _).map pack_injective).sublist
        (List.take_sublist _ _)
    | some ys =>
      unfold rootOf
      rw [M.rawPhys_some z xs ys hL hR]
      dsimp only [rootFromRaw]
      let L := xs.map M.toLabel
      let R := ys.map M.toLabel
      let s := stopStep L R
      have hndL : (L.take ((s + 1) / 2)).Nodup :=
        ((M.left.phys_spec z xs hL).1.map M.toLabel.injective).sublist (List.take_sublist _ _)
      have hndR : (R.take (s / 2)).Nodup :=
        ((M.right.phys_spec z ys hR).1.map M.toLabel.injective).sublist (List.take_sublist _ _)
      exact ⟨hndL, hndR, ((disc_nodup _ _ _ hndL hndR _).map pack_injective).sublist
        (List.take_sublist _ _)⟩

/-- `(M.rootOf z).Good i` strictly implies both subtrees succeeded with zero intermediate twins
and met all old capacities (`oldWidth i.val ≤ xs.length, ys.length`). -/
theorem good_no_twins [DecidableEq Q] (z : Q → Ans) (hg : (M.rootOf z).Good i) :
    ∃ xs ys, M.left.evalPhys z = some xs ∧ M.right.evalPhys z = some ys ∧
      xs.Nodup ∧ ys.Nodup ∧
      oldWidth i.val ≤ xs.length ∧ oldWidth i.val ≤ ys.length := by
  cases hL : M.left.evalPhys z with
  | none =>
    unfold rootOf at hg
    rw [M.rawPhys_none_left z hL] at hg
    exact (not_good_rootFromRaw_none i hg).elim
  | some xs =>
    cases hR : M.right.evalPhys z with
    | none =>
      unfold rootOf at hg
      rw [M.rawPhys_none_right z xs hL hR] at hg
      exact (not_good_rootFromRaw_none i hg).elim
    | some ys =>
      obtain ⟨hndL, holdL, _⟩ := M.left.phys_spec z xs hL
      obtain ⟨hndR, holdR, _⟩ := M.right.phys_spec z ys hR
      rw [M.left_old] at holdL
      rw [M.right_old] at holdR
      exact ⟨xs, ys, rfl, rfl, hndL, hndR, holdL, holdR⟩

/-- Exact stopped lazy discovery identity: when both subtrees succeed with lists `xs, ys`,
`(M.rootOf z).order i` equals the packed alternating discovery stream stopped at
`stopStep (xs.map M.toLabel) (ys.map M.toLabel)` and truncated at `offers i.val`. -/
theorem rootOf_order_eq_stopped [DecidableEq Q] (z : Q → Ans) (xs ys : List V)
    (hL : M.left.evalPhys z = some xs) (hR : M.right.evalPhys z = some ys) :
    let L := xs.map M.toLabel
    let R := ys.map M.toLabel
    (M.rootOf z).order i = ((disc (rootAgree i) L R (stopStep L R)).map pack).take (offers i.val) := by
  intro L R
  have hlenL : L.length ≤ width i.val := by
    rw [List.length_map, ← M.left_new]
    exact (M.left.phys_spec z xs hL).2.2
  have hs_le : stopStep L R ≤ 2 * width i.val := stopStep_le_two_mul L R hlenL
  unfold rootOf rootFromRaw rawPhys
  rw [hL, hR]
  dsimp only [Root.order, Root.draws]
  rw [disc_take_half (rootAgree i) L R (stopStep L R) (2 * width i.val),
    Nat.min_eq_right hs_le]

private theorem rowChildCap_eq_width (j : Fin 4) : rowChildCap j.val = width j.val := by
  fin_cases j <;> rfl

/-- Root-child slot embeddings `Fin 2 → (Fin (rowChildCap i.val) ↪ Fin M.T)` for bucket bounds. -/
def childSlots : Fin 2 → (Fin (rowChildCap i.val) ↪ Fin M.T)
  | ⟨0, _⟩ =>
    (Fin.castLEEmb (by rw [rowChildCap_eq_width, M.left_new])).trans (M.left.outSlot.trans M.eL)
  | ⟨_ + 1, _⟩ =>
    (Fin.castLEEmb (by rw [rowChildCap_eq_width, M.right_new])).trans (M.right.outSlot.trans M.eR)

/-- Combined repeat-pair set across both root-child subtrees. -/
def allRepPairs : Finset (Fin M.T × Fin M.T) :=
  mapPairs M.eL M.left.repPairs ∪ mapPairs M.eR M.right.repPairs

theorem allRepPairs_sep : ∀ p ∈ M.allRepPairs, p.1 ≠ p.2 := by
  intro p hp
  rcases mem_union.mp hp with hL | hR
  · exact mapPairs_sep M.eL M.left.rep_sep p hL
  · exact mapPairs_sep M.eR M.right.rep_sep p hR

private theorem list_filter_le_slot_card {c : ℕ}
    (dec : Ans → V) (slot : Fin c ↪ Fin M.T) (ω : Fin M.T → Ans)
    (xs : List V) (hlen : xs.length ≤ c)
    (hentry : ∀ (k : ℕ) (hk : k < xs.length),
      xs[k] = dec (ω (slot ⟨k, lt_of_lt_of_le hk hlen⟩)))
    (P_val : Label → Prop) [DecidablePred P_val]
    (P_ans : Ans → Prop) [DecidablePred P_ans]
    (himp : ∀ a : Ans, P_val (M.toLabel (dec a)) → P_ans a) :
    ((xs.map M.toLabel).filter (fun x => decide (P_val x))).length ≤
      #{t : Fin c | P_ans (ω (slot t))} := by
  have hxs_eq : xs = (List.finRange xs.length).map (fun k => xs[k.val]'k.isLt) :=
    List.ext_getElem (by simp) (fun _ _ _ => by simp)
  let pIdx : Fin xs.length → Bool := fun k => decide (P_val (M.toLabel (xs[k.val]'k.isLt)))
  have hlen_eq : ((xs.map M.toLabel).filter (fun x => decide (P_val x))).length =
      ((List.finRange xs.length).filter pIdx).length := by
    conv_lhs => rw [hxs_eq]
    rw [List.map_map, List.filter_map, List.length_map]
    rfl
  rw [hlen_eq]
  have hnd : ((List.finRange xs.length).filter pIdx).Nodup :=
    (List.nodup_finRange xs.length).filter pIdx
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_le_card_of_injOn
    (fun k : Fin xs.length => (⟨k.val, lt_of_lt_of_le k.isLt hlen⟩ : Fin c)) ?_ ?_
  · intro k hk
    have hmem : k ∈ (List.finRange xs.length).filter pIdx := List.mem_toFinset.mp hk
    have hpk : P_val (M.toLabel (xs[k.val]'k.isLt)) :=
      of_decide_eq_true (List.mem_filter.mp hmem).2
    rw [hentry k.val k.isLt] at hpk
    exact mem_filter.mpr ⟨mem_univ _, himp _ hpk⟩
  · intro k1 _ k2 _ heq
    exact Fin.ext (congrArg (Fin.val (n := c)) heq)

/-- Coupled transfer of `M.ovfOf z` to `slotBucketOvf i M.childSlots ω`. -/
theorem ovf_transfer (z : Q → Ans) (ω : Fin M.T → Ans)
    (hfr : ∀ t q, FreshAt M.ask t ω q → ω t = z q)
    (hovf : (M.rootOf z).Good i ∧ M.ovfOf z) :
    slotBucketOvf i M.childSlots ω := by
  have hraw := M.raw_coupled_eq z ω hfr
  have hovf_slot : M.ovfSlot ω := by
    unfold ovfOf at hovf
    unfold ovfSlot
    rw [← hraw]
    exact hovf.2
  cases hL : M.left.evalSlot (ω ∘ M.eL) with
  | none =>
    unfold ovfSlot at hovf_slot
    rw [M.rawSlot_none_left ω hL] at hovf_slot
    exact hovf_slot.elim
  | some xs =>
    cases hR : M.right.evalSlot (ω ∘ M.eR) with
    | none =>
      unfold ovfSlot at hovf_slot
      rw [M.rawSlot_none_right ω xs hL hR] at hovf_slot
      exact hovf_slot.elim
    | some ys =>
      unfold ovfSlot at hovf_slot
      rw [M.rawSlot_some ω xs ys hL hR] at hovf_slot
      dsimp only [ovfFromRaw] at hovf_slot
      rcases hovf_slot with ⟨b, hb_lt, h257⟩ | ⟨b, hb_lt, h257⟩
      · refine ⟨⟨0, by decide⟩, ⟨b, hb_lt⟩, h257.trans ?_⟩
        have hlen : xs.length ≤ rowChildCap i.val := by
          rw [rowChildCap_eq_width, ← M.left_new]
          exact (M.left.slot_spec _ xs hL).2.2
        exact M.list_filter_le_slot_card M.left.outDec (M.childSlots ⟨0, by decide⟩) ω xs hlen
          (fun k hk => M.left.slot_entry (ω ∘ M.eL) xs k hk hL)
          (fun x => x.val % 2 ^ 120 % rowMod i.val = b)
          (fun a => label120 (rowMod i.val) a = b)
          (fun a ha => by rw [← M.label_mod_left a]; exact ha)
      · refine ⟨⟨1, by decide⟩, ⟨b, hb_lt⟩, h257.trans ?_⟩
        have hlen : ys.length ≤ rowChildCap i.val := by
          rw [rowChildCap_eq_width, ← M.right_new]
          exact (M.right.slot_spec _ ys hR).2.2
        exact M.list_filter_le_slot_card M.right.outDec (M.childSlots ⟨1, by decide⟩) ω ys hlen
          (fun k hk => M.right.slot_entry (ω ∘ M.eR) ys k hk hR)
          (fun x => x.val % 2 ^ 120 % rowMod i.val = b)
          (fun a => label120 (rowMod i.val) a = b)
          (fun a ha => by rw [← M.label_mod_right a]; exact ha)

/-- Slot old-shortage event at the root of `M`: either a subtree had an old shortage, or both
subtrees succeeded and the old `oldWidth × oldWidth` square had `< (data i.val).offers` matches. -/
def rootOldShortSlot (ω : Fin M.T → Ans) : Prop :=
  (∃ xs ys, M.left.evalSlot (ω ∘ M.eL) = some xs ∧ M.right.evalSlot (ω ∘ M.eR) = some ys ∧
    (disc (rootAgree i) (xs.map M.toLabel) (ys.map M.toLabel) (2 * oldWidth i.val)).length <
      (data i.val).offers) ∨
  M.left.oldShort (ω ∘ M.eL) ∨ M.right.oldShort (ω ∘ M.eR)

/-- Coupled transfer of `¬ (M.rootOf z).Good i` to `M.rootOldShortSlot ω` or a low-119 repeat. -/
theorem old_transfer (z : Q → Ans) (ω : Fin M.T → Ans)
    (hfr : ∀ t q, FreshAt M.ask t ω q → ω t = z q)
    (hbad : ¬ (M.rootOf z).Good i) :
    M.rootOldShortSlot ω ∨
      ∃ p ∈ M.allRepPairs, lowBits 119 (ω p.2) = lowBits 119 (ω p.1) := by
  have hraw := M.raw_coupled_eq z ω hfr
  have hbad_slot : ¬ (M.rootSlot ω).Good i := by
    unfold rootOf at hbad
    unfold rootSlot
    rw [← hraw]
    exact hbad
  cases hL : M.left.evalSlot (ω ∘ M.eL) with
  | none =>
    rcases M.left.fail_cover (ω ∘ M.eL) hL with holdL | ⟨p, hp, hlow_eq⟩
    · exact Or.inl (Or.inr (Or.inl holdL))
    · exact Or.inr ⟨(M.eL p.1, M.eL p.2), mem_union_left _ (mem_image.mpr ⟨p, hp, rfl⟩), hlow_eq⟩
  | some xs =>
    cases hR : M.right.evalSlot (ω ∘ M.eR) with
    | none =>
      rcases M.right.fail_cover (ω ∘ M.eR) hR with holdR | ⟨p, hp, hlow_eq⟩
      · exact Or.inl (Or.inr (Or.inr holdR))
      · exact Or.inr ⟨(M.eR p.1, M.eR p.2), mem_union_right _ (mem_image.mpr ⟨p, hp, rfl⟩), hlow_eq⟩
    | some ys =>
      unfold rootSlot at hbad_slot
      rw [M.rawSlot_some ω xs ys hL hR] at hbad_slot
      dsimp only [rootFromRaw] at hbad_slot
      obtain ⟨hndL, holdL, _⟩ := M.left.slot_spec (ω ∘ M.eL) xs hL
      obtain ⟨hndR, holdR, _⟩ := M.right.slot_spec (ω ∘ M.eR) ys hR
      rw [M.left_old] at holdL
      rw [M.right_old] at holdR
      let L := xs.map M.toLabel
      let R := ys.map M.toLabel
      have hL_nd : (L.take ((stopStep L R + 1) / 2)).Nodup :=
        (hndL.map M.toLabel.injective).sublist (List.take_sublist _ _)
      have hR_nd : (R.take (stopStep L R / 2)).Nodup :=
        (hndR.map M.toLabel.injective).sublist (List.take_sublist _ _)
      have hs_ge : 2 * oldWidth i.val ≤ stopStep L R :=
        two_mul_le_stopStep L R (by simpa [L] using holdL) (by simpa [R] using holdR)
      have hdraws : (Root.draws ⟨L.take ((stopStep L R + 1) / 2), R.take (stopStep L R / 2),
          rootAgree i⟩ (oldWidth i.val)).length =
          (disc (rootAgree i) L R (2 * oldWidth i.val)).length := by
        simp only [Root.draws, List.length_map, disc_take_half, Nat.min_eq_left hs_ge]
      have hlt : (disc (rootAgree i) L R (2 * oldWidth i.val)).length < (data i.val).offers := by
        by_contra hge
        apply hbad_slot
        refine ⟨hL_nd, hR_nd, ?_⟩
        rw [hdraws]
        exact Nat.le_of_not_lt hge
      exact Or.inl (Or.inl ⟨xs, ys, hL, hR, hlt⟩)

/-- Old-prefix root slot embeddings `Fin (oldWidth i.val) ↪ Fin M.T`. -/
def oldLeftSlots : Fin (oldWidth i.val) ↪ Fin M.T :=
  M.left.prefixSlots (by rw [← M.left_old]; exact M.left.old_le_new) M.eL

def oldRightSlots : Fin (oldWidth i.val) ↪ Fin M.T :=
  M.right.prefixSlots (by rw [← M.right_old]; exact M.right.old_le_new) M.eR

theorem oldSlots_disjoint : Disjoint (univ.map M.oldLeftSlots) (univ.map M.oldRightSlots) := by
  rw [Finset.disjoint_left]
  intro x hxL hxR
  obtain ⟨a, _, rfl⟩ := mem_map.mp hxL
  obtain ⟨b, _, heq⟩ := mem_map.mp hxR
  exact embAdd_disjoint M.left.T M.right.T _ _ heq.symm

/-- Enlarged root slot embeddings `Fin (width i.val) ↪ Fin M.T`. -/
def newLeftSlots : Fin (width i.val) ↪ Fin M.T :=
  M.left.prefixSlots (by rw [M.left_new]) M.eL

def newRightSlots : Fin (width i.val) ↪ Fin M.T :=
  M.right.prefixSlots (by rw [M.right_new]) M.eR

theorem newSlots_disjoint : Disjoint (univ.map M.newLeftSlots) (univ.map M.newRightSlots) := by
  rw [Finset.disjoint_left]
  intro x hxL hxR
  obtain ⟨a, _, rfl⟩ := mem_map.mp hxL
  obtain ⟨b, _, heq⟩ := mem_map.mp hxR
  exact embAdd_disjoint M.left.T M.right.T _ _ heq.symm

/-- Enlarged-shortage decomposition on `Fin M.T → Ans`: when `(M.rootOf z).Good i` holds and
`((M.rootOf z).order i).length < Ncap i.val`, either `left` produced `< width i.val` items, or
`right` produced `< width i.val` items, or both produced `width i.val` items and the full
`width × width` root join had `< Ncap i.val` matches. -/
theorem extra_transfer (z : Q → Ans) (ω : Fin M.T → Ans)
    (hfr : ∀ t q, FreshAt M.ask t ω q → ω t = z q)
    (hex : (M.rootOf z).Good i ∧ ¬ M.ovfOf z ∧ ((M.rootOf z).order i).length < Ncap i.val) :
    (∃ xs ys, M.left.evalSlot (ω ∘ M.eL) = some xs ∧ M.right.evalSlot (ω ∘ M.eR) = some ys ∧
      width i.val ≤ xs.length ∧ width i.val ≤ ys.length ∧
      (disc (rootAgree i) (xs.map M.toLabel) (ys.map M.toLabel) (2 * width i.val)).length <
        Ncap i.val) ∨
    (∃ xs, M.left.evalSlot (ω ∘ M.eL) = some xs ∧ xs.length < width i.val) ∨
    (∃ ys, M.right.evalSlot (ω ∘ M.eR) = some ys ∧ ys.length < width i.val) := by
  have hraw := M.raw_coupled_eq z ω hfr
  have hgood_slot : (M.rootSlot ω).Good i := by
    unfold rootOf at hex; unfold rootSlot; rw [← hraw]; exact hex.1
  have hlt_slot : ((M.rootSlot ω).order i).length < Ncap i.val := by
    unfold rootOf at hex; unfold rootSlot; rw [← hraw]; exact hex.2.2
  cases hL : M.left.evalSlot (ω ∘ M.eL) with
  | none =>
    unfold rootSlot at hgood_slot
    rw [M.rawSlot_none_left ω hL] at hgood_slot
    exact (not_good_rootFromRaw_none i hgood_slot).elim
  | some xs =>
    cases hR : M.right.evalSlot (ω ∘ M.eR) with
    | none =>
      unfold rootSlot at hgood_slot
      rw [M.rawSlot_none_right ω xs hL hR] at hgood_slot
      exact (not_good_rootFromRaw_none i hgood_slot).elim
    | some ys =>
      unfold rootSlot at hlt_slot
      rw [M.rawSlot_some ω xs ys hL hR] at hlt_slot
      dsimp only [rootFromRaw] at hlt_slot
      by_cases hx : xs.length < width i.val
      · exact Or.inr (Or.inl ⟨xs, rfl, hx⟩)
      · by_cases hy : ys.length < width i.val
        · exact Or.inr (Or.inr ⟨ys, rfl, hy⟩)
        · have hx_ge : width i.val ≤ xs.length := Nat.le_of_not_lt hx
          have hy_ge : width i.val ≤ ys.length := Nat.le_of_not_lt hy
          let L := xs.map M.toLabel
          let R := ys.map M.toLabel
          have hs_ge : 2 * width i.val ≤ stopStep L R :=
            two_mul_le_stopStep L R (by simpa [L] using hx_ge) (by simpa [R] using hy_ge)
          have hord_len : ((Root.order ⟨L.take ((stopStep L R + 1) / 2), R.take (stopStep L R / 2),
              rootAgree i⟩ i)).length =
              min (offers i.val) (disc (rootAgree i) L R (2 * width i.val)).length := by
            simp only [Root.order, Root.draws, List.length_take, List.length_map,
              disc_take_half, Nat.min_eq_left hs_ge]
          rw [hord_len, ← cap_eq i] at hlt_slot
          have hdisc_lt : (disc (rootAgree i) L R (2 * width i.val)).length < Ncap i.val := by
            omega
          exact Or.inl ⟨xs, ys, rfl, rfl, hx_ge, hy_ge, hdisc_lt⟩

/-- Concrete `CapEvents 0 M.rootOf M.ovfOf` for Owner (`u ∈ {16, 32, 64}`). -/
theorem capEvents_owner [Fintype Q] [DecidableEq Q]
    (M : RootModel Q V 0) {u : ℕ} (hu : u = 16 ∨ u = 32 ∨ u = 64)
    (hrep_card : #M.allRepPairs ≤ 2 ^ 40)
    (oL_old : Owner 9667 ((profile u).tail) (fun ω => M.left.oldShort (ω ∘ M.eL)))
    (oR_old : Owner 9667 ((profile u).tail) (fun ω => M.right.oldShort (ω ∘ M.eR)))
    (oL_ext : Owner 12250 ((extraOwner u).tail)
      (fun ω => ∃ xs, M.left.evalSlot (ω ∘ M.eL) = some xs ∧ xs.length < 12250))
    (oR_ext : Owner 12250 ((extraOwner u).tail)
      (fun ω => ∃ ys, M.right.evalSlot (ω ∘ M.eR) = some ys ∧ ys.length < 12250)) :
    CapEvents 0 M.rootOf M.ovfOf := by
  have hprof_eq : profile u = (7, 9667) :: (profile u).tail := by
    rcases hu with rfl | rfl | rfl <;> rfl
  have hextra_eq : extraOwner u = (7, 12250) :: (extraOwner u).tail := by
    unfold extraOwner; rfl
  have hagree7 : ∀ a b : Ans,
      rootAgree 0 (M.toLabel (M.left.outDec a)) (M.toLabel (M.right.outDec b)) =
        decide (lowBits 7 a = lowBits 7 b) := by
    intro a b
    unfold rootAgree
    rw [M.label_mod_left a, M.label_mod_right b]
    change decide (label120 (rowMod 0) a = label120 (rowMod 0) b) = _
    have h7 : ∀ x : Ans, label120 (rowMod 0) x = (lowBits 7 x).val := by
      intro x
      unfold label120 rowMod lowBits
      dsimp only
      exact Nat.mod_mod_of_dvd x.toNat (by decide : 128 ∣ 2 ^ 120)
    rw [h7 a, h7 b]
    simp [Fin.ext_iff]
  have hold_owner : Owner 722181 (profile u) M.rootOldShortSlot := by
    rw [hprof_eq]
    refine Owner.node (fun _ h => h) ?_ oL_old oR_old
    refine slot_join (by decide : 7 ≤ 256) (univ.map M.oldLeftSlots) (univ.map M.oldRightSlots)
      M.oldSlots_disjoint (by rw [card_map, card_fin]; decide)
      (by rw [card_map, card_fin]; decide) ?_
    rintro ω ⟨xs, ys, hL, hR, hlt⟩
    have hxs_len : oldWidth (0 : Fin 4).val ≤ xs.length :=
      M.left_old ▸ (M.left.slot_spec _ xs hL).2.1
    have hys_len : oldWidth (0 : Fin 4).val ≤ ys.length :=
      M.right_old ▸ (M.right.slot_spec _ ys hR).2.1
    have hcnt := disc_length_eq_cntS (rootAgree 0) (lowBits 7)
      (fun a => M.toLabel (M.left.outDec a)) (fun b => M.toLabel (M.right.outDec b))
      hagree7 M.oldLeftSlots M.oldRightSlots ω (xs.map M.toLabel) (ys.map M.toLabel)
      (by simpa using hxs_len) (by simpa using hys_len)
      (fun k hk => by
        rw [List.getElem_map, M.left.slot_entry _ xs k (lt_of_lt_of_le hk hxs_len) hL]; rfl)
      (fun k hk => by
        rw [List.getElem_map, M.right.slot_entry _ ys k (lt_of_lt_of_le hk hys_len) hR]; rfl)
    rw [← hcnt]
    exact hlt
  let X_slot : (Fin M.T → Ans) → Prop := fun ω =>
    (∃ xs ys, M.left.evalSlot (ω ∘ M.eL) = some xs ∧ M.right.evalSlot (ω ∘ M.eR) = some ys ∧
      width (0 : Fin 4).val ≤ xs.length ∧ width (0 : Fin 4).val ≤ ys.length ∧
      (disc (rootAgree 0) (xs.map M.toLabel) (ys.map M.toLabel) (2 * width (0 : Fin 4).val)).length <
        Ncap 0) ∨
    (∃ xs, M.left.evalSlot (ω ∘ M.eL) = some xs ∧ xs.length < 12250) ∨
    (∃ ys, M.right.evalSlot (ω ∘ M.eR) = some ys ∧ ys.length < 12250)
  have hextra_owner : Owner 1150000 (extraOwner u) X_slot := by
    rw [hextra_eq]
    refine Owner.node (fun _ h => h) ?_ oL_ext oR_ext
    refine slot_join (by decide : 7 ≤ 256) (univ.map M.newLeftSlots) (univ.map M.newRightSlots)
      M.newSlots_disjoint (by rw [card_map, card_fin]; decide)
      (by rw [card_map, card_fin]; decide) ?_
    rintro ω ⟨xs, ys, hL, hR, hxs_len, hys_len, hlt⟩
    have hcnt := disc_length_eq_cntS (rootAgree 0) (lowBits 7)
      (fun a => M.toLabel (M.left.outDec a)) (fun b => M.toLabel (M.right.outDec b))
      hagree7 M.newLeftSlots M.newRightSlots ω (xs.map M.toLabel) (ys.map M.toLabel)
      (by simpa using hxs_len) (by simpa using hys_len)
      (fun k hk => by
        rw [List.getElem_map, M.left.slot_entry _ xs k (lt_of_lt_of_le hk hxs_len) hL]; rfl)
      (fun k hk => by
        rw [List.getElem_map, M.right.slot_entry _ ys k (lt_of_lt_of_le hk hys_len) hR]; rfl)
    rw [← hcnt]
    exact hlt
  have hrep : RepeatsCap 40
      (fun ω : Fin M.T → Ans => ∃ p ∈ M.allRepPairs, lowBits 119 (ω p.2) = lowBits 119 (ω p.1)) :=
    slot_repeatsCap M.allRepPairs hrep_card M.allRepPairs_sep (fun _ h => h)
  exact owner_coupled_capEvents M.causal hu hold_owner hrep hextra_owner M.childSlots
    M.old_transfer M.ovf_transfer (fun z ω hfr hex => M.extra_transfer z ω hfr hex)

/-- Concrete `CapEvents 1 M.rootOf M.ovfOf` for HT0. -/
theorem capEvents_ht0 [Fintype Q] [DecidableEq Q]
    (M : RootModel Q V 1)
    (hrep_card : #M.allRepPairs ≤ 2 ^ 34)
    (hold_upper : Upper 0 M.rootOldShortSlot)
    (oL_ext : Owner 11800 extraHT
      (fun ω => ∃ xs, M.left.evalSlot (ω ∘ M.eL) = some xs ∧ xs.length < 11800))
    (oR_ext : Owner 11800 extraHT
      (fun ω => ∃ ys, M.right.evalSlot (ω ∘ M.eR) = some ys ∧ ys.length < 11800)) :
    CapEvents 1 M.rootOf M.ovfOf := by
  have hrep : RepeatsCap 34
      (fun ω : Fin M.T → Ans => ∃ p ∈ M.allRepPairs, lowBits 119 (ω p.2) = lowBits 119 (ω p.1)) :=
    slot_repeatsCap M.allRepPairs hrep_card M.allRepPairs_sep (fun _ h => h)
  let here_slot : (Fin M.T → Ans) → Prop := fun ω =>
    ∃ xs ys, M.left.evalSlot (ω ∘ M.eL) = some xs ∧ M.right.evalSlot (ω ∘ M.eR) = some ys ∧
      width (1 : Fin 4).val ≤ xs.length ∧ width (1 : Fin 4).val ≤ ys.length ∧
      (disc (rootAgree 1) (xs.map M.toLabel) (ys.map M.toLabel) (2 * width (1 : Fin 4).val)).length <
        Ncap 1
  have htop : Projected here_slot
      (miss124 (N := 2 ^ 120) (univ.map M.newLeftSlots) (univ.map M.newRightSlots)) := by
    refine slot_miss124 (univ.map M.newLeftSlots) (univ.map M.newRightSlots) ?_
    rintro ω ⟨xs, ys, hL, hR, hxs_len, hys_len, hlt⟩
    have hagree124 : ∀ a b : Ans,
        rootAgree 1 (M.toLabel (M.left.outDec a)) (M.toLabel (M.right.outDec b)) =
          decide ((lowBits 120 a).val % 124 = (lowBits 120 b).val % 124) := by
      intro a b
      unfold rootAgree
      rw [M.label_mod_left a, M.label_mod_right b]
      rfl
    have hcnt := disc_length_eq_cntS (rootAgree 1) (fun a => (lowBits 120 a).val % 124)
      (fun a => M.toLabel (M.left.outDec a)) (fun b => M.toLabel (M.right.outDec b))
      hagree124 M.newLeftSlots M.newRightSlots ω (xs.map M.toLabel) (ys.map M.toLabel)
      (by simpa using hxs_len) (by simpa using hys_len)
      (fun k hk => by
        rw [List.getElem_map, M.left.slot_entry _ xs k (lt_of_lt_of_le hk hxs_len) hL]; rfl)
      (fun k hk => by
        rw [List.getElem_map, M.right.slot_entry _ ys k (lt_of_lt_of_le hk hys_len) hR]; rfl)
    rw [hcnt] at hlt
    simpa only [miss124, cntS, Ncap] using hlt
  exact ht0_coupled_capEvents M.causal hold_upper hrep
    M.newSlots_disjoint (by rw [card_map, card_fin]; decide)
    (by rw [card_map, card_fin]; decide)
    htop oL_ext oR_ext M.childSlots
    M.old_transfer M.ovf_transfer (fun z ω hfr hex => M.extra_transfer z ω hfr hex)

/-- Concrete `CapEvents` for unchanged upper rows HT1 (`k = 0`, `i = 2`) and HT2 (`k = 1`, `i = 3`). -/
theorem capEvents_ht12 [Fintype Q] [DecidableEq Q]
    (k : Fin 2)
    (M : RootModel Q V ⟨k.val + 2, by omega⟩)
    (hrep_card : #M.allRepPairs ≤ 2 ^ 33)
    (hold_upper : Upper ⟨k.val + 1, by omega⟩ M.rootOldShortSlot) :
    CapEvents ⟨k.val + 2, by omega⟩ M.rootOf M.ovfOf := by
  have hrep : RepeatsCap 33
      (fun ω : Fin M.T → Ans => ∃ p ∈ M.allRepPairs, lowBits 119 (ω p.2) = lowBits 119 (ω p.1)) :=
    slot_repeatsCap M.allRepPairs hrep_card M.allRepPairs_sep (fun _ h => h)
  exact upper_unchanged_coupled_capEvents k M.causal hold_upper hrep M.childSlots
    M.old_transfer M.ovf_transfer

/-- Direct `CapLocal` supplier theorem from a `RootModel ((drawSplit h.draw).N) V i` whose
`CapEvents` have been discharged (`capEvents_owner`, `capEvents_ht0`, or `capEvents_ht12`). -/
theorem capLocal_of_rootModel {D : Finset Query} {i : Fin 4} {p : Digest.Place} {b c : ℕ}
    {s : MachineState} {O Out : Type}
    (h : Header D i p b c) (n : ℕ) (u : D → Ans) (tape : Fin (2 ^ 25) → Ans)
    (F : Stages O Out) (t : Hash)
    (M : RootModel ((drawSplit h.draw).N) V i)
    (events : CapEvents i M.rootOf M.ovfOf)
    (carry : ((drawSplit h.draw).N → Ans) → Fin (newCT i.val))
    (sim : ∀ v : R D i.val p → Ans,
      let z := ((drawSplit h.draw).equiv v).1
      (M.rootOf z).Good i → ¬ M.ovfOf z → localFailure i p F (oracleAt s n u tape v) t →
      lost (strictHit (carry z)) (matchOffer (carry z))
        (fun j => oracleAt s n u tape v (packet i.val b c (payload j)))
        ((M.rootOf z).order i) 14 = true) :
    CapLocal h s n u tape F t :=
  capLocal_of_events h n u tape F t carry M.rootOf M.ovfOf events sim

/-- Direct `CapReached` supplier theorem from a `RootModel ((drawSplit h.draw).N) V i`. -/
theorem capReached_of_rootModel {D : Finset Query} {i : Fin 4} {p : Digest.Place} {b c : ℕ}
    {s : MachineState} {O Out : Type} {S : Salt → BitVec 256 → Stages O Out}
    (h : Header D i p b c) (n : ℕ) (x : RetryPrefix.Env D (2 ^ 25))
    (a : BitVec 256) (u : D → Ans)
    (supply :
      let tape := Function.update x.2 (Refresh.pos (2 ^ 25) n) a
      let F := fixedStages s S n u a
      let t := oracleAt (i := i) (p := p) s n u tape (fun _ => 0)
      Reached i p F t →
      ∃ (M : RootModel ((drawSplit h.draw).N) V i)
        (carry : ((drawSplit h.draw).N → Ans) → Fin (newCT i.val)),
        CapEvents i M.rootOf M.ovfOf ∧
        ∀ v : R D i.val p → Ans,
          let z := ((drawSplit h.draw).equiv v).1
          (M.rootOf z).Good i → ¬ M.ovfOf z → localFailure i p F (oracleAt s n u tape v) t →
          lost (strictHit (carry z)) (matchOffer (carry z))
            (fun j => oracleAt s n u tape v (packet i.val b c (payload j)))
            ((M.rootOf z).order i) 14 = true) :
    CapReached h s S n x a u := by
  intro hreach
  obtain ⟨M, carry, events, sim⟩ := supply hreach
  exact M.capLocal_of_rootModel h n u _ _ _ events carry sim

end RootModel

#print axioms disc_take_half
#print axioms disc_length_eq_cntS
#print axioms disc_mod_one_full
#print axioms TreeModel.phys_spec
#print axioms TreeModel.singleTip
#print axioms TreeModel.doubleTip
#print axioms TreeModel.unaryStep
#print axioms TreeModel.joinNode
#print axioms TreeModel.joinNode_mod_one_no_oldShort
#print axioms TreeModel.joinNode_oldShort_owner
#print axioms TreeModel.joinNode_extraShort_owner
#print axioms TreeModel.unchanged_extraShort_empty
#print axioms TreeModel.joinNode_fixed_short
#print axioms RootModel.causal
#print axioms RootModel.always_fresh
#print axioms RootModel.raw_coupled_eq
#print axioms RootModel.rootOf_nodup
#print axioms RootModel.good_no_twins
#print axioms RootModel.rootOf_order_eq_stopped
#print axioms RootModel.ovf_transfer
#print axioms RootModel.old_transfer
#print axioms RootModel.extra_transfer
#print axioms RootModel.capEvents_owner
#print axioms RootModel.capEvents_ht0
#print axioms RootModel.capEvents_ht12
#print axioms RootModel.capLocal_of_rootModel
#print axioms RootModel.capReached_of_rootModel

end
end Uniform2752.GiveUp.LogRows.Orders
