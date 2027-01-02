import Uniform2752ReaderPlaceTop

/-!
# Placement of the chain classes of all four layers of the 2,752 signer (ReaderMixture §2)

The ideal leaf computation of one tree, for every layer, after `generators/ht3_image_2752.py`
(`leaves`) and the referee's HT3 model `Alias29.U2752.Top.leaves`:

* tree `t` of layer `l` has `htN l` leaves (512, 992, 512, 412); a leaf has `plainL l + 9` chains
  (21 on even layers, 22 on odd ones) of `widthL l c` marks (54 on even layers, 43 on odd ones,
  42 for chain 0 of HT3);
* before leaf `i` with `i % 12 = 0` the coefficients of group `i / 12` are requested
  (`coefsM (seed128 sk) l t (i / 12)`); chain `c` starts at `startOf co i c` (the point
  `22 (i % 12) + c + 1` on every layer, as in the generator);
* step `st` of chain `c` hashes `wireF l t i c st x` for a plain chain (`c < plainL l`) and
  `wireFold l t i c st x (pairL l c st ends)` for an absorbing one, the pair being the census
  row's pair (`Fold.fromList (layer l)`) at the fold schedule's depth `widthL l c − 2 − st`.

`allTrees sk` runs HT3 (tree 0), then every HT2 tree `t < 412`, every HT1 tree `t < 512 · 412`
and every HT0 tree `t < 1024 · 512 · 412` (tree numbers are the place shifted right, so the HT0
range includes numbers whose HT1 leaf field is 992 or more; their classes are placed too).

* `cls` numbers step `st` of chain `c` of leaf `i` of tree `t` of layer `l` by
  `idxL l t i c st = base l t + perLeaf l · i + offL l c + st`, layers in the order 3, 2, 1, 0
  and trees in increasing order; every other query (coefficient requests included) is
  unclassified.
* `good_all`: under every table `allTrees sk` asks its chain steps in class order, so
  `allSched sk` is an adaptive schedule, and `all_placed` gives the triangular identification
  for every chain step of every tree of every layer.

Not here: that this ideal computation is the image's (the generator is read by hand above, and
for HT3 `Top2752Leaves` records the same); the classes of upper blocks, deep cells and owners.
-/
set_option autoImplicit false
set_option maxRecDepth 8000

namespace Uniform2752.Reader.PlaceLayers
open ShrincsGolf OracleComp
open Uniform2752.Reader.Program
open Uniform2752.Reader.Schedule
open Uniform2752.Reader.PlaceTop (mask1 mask3 classify_prf)
open Alias29.Images.FieldTree (Node wireF wireFold coefsM seqM wirePrfHt chainNodeOf startOf)
open Alias29.Images.Tree (seed128 htN)
open Alias29.U2752.PacketClassifier (classifyQuery PacketKind classify_circuit)
open Uniform2752.CountScreen (layer)

/-! ### Geometry -/

def plainL (l : ℕ) : ℕ := if l % 2 = 0 then 12 else 13
def chainsL (l : ℕ) : ℕ := plainL l + 9
def widthL (l c : ℕ) : ℕ := if l % 2 = 0 then 54 else if l = 3 ∧ c = 0 then 42 else 43
/-- Steps of chains `0, …, c − 1` of one leaf. -/
def offL (l c : ℕ) : ℕ :=
  if l % 2 = 0 then 53 * c else if l = 3 then (if c = 0 then 0 else 41 + 42 * (c - 1)) else 42 * c
def perLeaf (l : ℕ) : ℕ := offL l (chainsL l)
def perTree (l : ℕ) : ℕ := htN l * perLeaf l
def treesL (l : ℕ) : ℕ := if l = 3 then 1 else if l = 2 then 412 else if l = 1 then 512 * 412
  else 1024 * 512 * 412
/-- Classes before layer `l` (layers in the order 3, 2, 1, 0). -/
def start (l : ℕ) : ℕ :=
  if l = 3 then 0 else if l = 2 then perTree 3
  else if l = 1 then perTree 3 + 412 * perTree 2
  else perTree 3 + 412 * perTree 2 + (512 * 412) * perTree 1
def base (l t : ℕ) : ℕ := start l + t * perTree l
def total : ℕ := start 0 + treesL 0 * perTree 0
def idxL (l t lf c st : ℕ) : ℕ := base l t + perLeaf l * lf + offL l c + st

theorem widthL_le (l c : ℕ) : widthL l c ≤ 54 := by unfold widthL; split_ifs <;> omega
theorem widthL_pos (l c : ℕ) : 1 ≤ widthL l c := by unfold widthL; split_ifs <;> omega
theorem chainsL_le (l : ℕ) : chainsL l ≤ 22 := by unfold chainsL plainL; split_ifs <;> omega

theorem offL_succ (l c : ℕ) : offL l (c + 1) = offL l c + (widthL l c - 1) := by
  unfold offL widthL; split_ifs <;> omega

theorem offL_mono (l c k : ℕ) : offL l c ≤ offL l (c + k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, offL_succ]; omega

/-! ### The ideal program -/

/-- The pair read by step `st` of absorbing chain `c`. -/
def pairL (l c st : ℕ) (ends : List Node) : Node × Node :=
  Alias29.U2752.VerifyChains.Fold.fromList (layer l) ends
    ((layer l).schedule ⟨(c - plainL l) % 9, Nat.mod_lt _ (by omega)⟩ (widthL l c - 2 - st))

def stepL (l t lf c st : ℕ) (ends : List Node) (x : Node) : Query :=
  if c < plainL l then wireF l t lf c st x else wireFold l t lf c st x (pairL l c st ends)

def chainL (l t lf c : ℕ) (ends : List Node) : ℕ → ℕ → Node → OracleComp HashSpec (List Node)
  | _, 0, x => pure [x]
  | st, n + 1, x => do
    let a ← Alias29.Contest.hQuery (stepL l t lf c st ends x)
    let rest ← chainL l t lf c ends (st + 1) n (chainNodeOf a)
    pure (x :: rest)

def chainsLs (l t lf : ℕ) (co : List ℕ) : ℕ → ℕ → List Node → OracleComp HashSpec (List (List Node))
  | 0, _, _ => pure []
  | k + 1, c, ends => do
    let m ← chainL l t lf c ends 0 (widthL l c - 1) (startOf co lf c)
    let ms ← chainsLs l t lf co k (c + 1) (ends ++ [m.getLastD 0])
    pure (m :: ms)

def leafL (l t lf : ℕ) (co : List ℕ) : OracleComp HashSpec (List (List Node)) :=
  chainsLs l t lf co (chainsL l) 0 []

def refreshL (sk : SecretKey) (l t i : ℕ) (co : List ℕ) : OracleComp HashSpec (List ℕ) :=
  if i % 12 = 0 then coefsM (seed128 sk) l t (i / 12) else pure co

def walkL (sk : SecretKey) (l t : ℕ) : ℕ → ℕ → List ℕ → OracleComp HashSpec (List (List (List Node)))
  | 0, _, _ => pure []
  | k + 1, i, co => do
    let co' ← refreshL sk l t i co
    let m ← leafL l t i co'
    let ms ← walkL sk l t k (i + 1) co'
    pure (m :: ms)

/-- All leaves of tree `t` of layer `l`, with every mark. -/
def layerLeaves (sk : SecretKey) (l t : ℕ) : OracleComp HashSpec (List (List (List Node))) :=
  walkL sk l t (htN l) 0 []

/-- Trees `t, …, t + k − 1` of layer `l`. -/
def treeSeq (sk : SecretKey) (l : ℕ) : ℕ → ℕ → OracleComp HashSpec Unit
  | 0, _ => pure ()
  | k + 1, t => do
    let _ ← layerLeaves sk l t
    treeSeq sk l k (t + 1)

/-- Every tree of every layer: HT3, then HT2, HT1 and HT0. -/
def allTrees (sk : SecretKey) : OracleComp HashSpec Unit := do
  treeSeq sk 3 (treesL 3) 0
  treeSeq sk 2 (treesL 2) 0
  treeSeq sk 1 (treesL 1) 0
  treeSeq sk 0 (treesL 0) 0

/-! ### Classes -/

def clsK : PacketKind → Option ℕ
  | .wotsChain l t lf c st =>
    if l < 4 ∧ t < treesL l ∧ lf < htN l ∧ c < chainsL l ∧ st + 1 < widthL l c then
      some (idxL l t lf c st) else none
  | _ => none

noncomputable def cls (q : Query) : Option ℕ := clsK (classifyQuery q)

theorem htN_le (l : ℕ) : htN l ≤ 992 := by unfold htN; split <;> omega
theorem treesL_le (l : ℕ) : treesL l ≤ 1024 * 512 * 412 := by unfold treesL; split_ifs <;> omega

theorem cls_step (l t lf c st : ℕ) (ends : List Node) (x : Node) (hl : l < 4) (ht : t < treesL l)
    (hlf : lf < htN l) (hc : c < chainsL l) (hst : st + 1 < widthL l c) :
    cls (stepL l t lf c st ends x) = some (idxL l t lf c st) := by
  have hs : st < 128 := by have := widthL_le l c; omega
  have h1 : lf < 4096 := by have := htN_le l; omega
  have h2 : c < 32 := by have := chainsL_le l; omega
  have htl : t < 18446744073709551616 := by have := treesL_le l; omega
  have hk : classifyQuery (stepL l t lf c st ends x) = .wotsChain l t lf c st := by
    unfold stepL
    split
    · unfold wireF
      rw [classify_circuit _ _ _ _ _ _ _ (mask1 x) hl h1 h2 hs (Or.inl rfl)
        (fun h => absurd h (by decide))]
      simp [htl]
    · unfold wireFold
      rw [classify_circuit _ _ _ _ _ _ _ (mask3 _ _ _) hl h1 h2 hs (Or.inl rfl)
        (fun h => absurd h (by decide))]
      simp [htl]
  unfold cls
  rw [hk]
  exact if_pos ⟨hl, ht, hlf, hc, hst⟩

theorem cls_prfL (b : Bool) (layer word1 idx1 idx2 : ℕ) (sd : BitVec 128) :
    cls (Alias29.Images.FieldTree.wirePrf b layer word1 idx1 idx2 sd) = none := by
  unfold cls
  rw [classify_prf]
  rfl

/-! ### The program asks its chain steps in class order -/

theorem good_coefsL (c : ℕ) (seed : BitVec 128) (l' tree g : ℕ) :
    Good cls c 0 (coefsM seed l' tree g) := by
  unfold coefsM
  exact good_cast cls _ (0 + 0) 0 rfl (good_bind cls _ _ _ _ _
    (good_seqM' c _ (fun i => good_cast cls _ 0 0 rfl (good_query_none cls _ _ _ _ (cls_prfL _ _ _ _ _ _)
      fun _ => good_pure cls _ _)) _ _) fun _ => good_pure cls _ _)
where
  good_seqM' {α : Type} (c : ℕ) (f : ℕ → OracleComp HashSpec α) (hf : ∀ i, Good cls c 0 (f i)) :
      ∀ n i, Good cls c 0 (seqM f n i) := by
    intro n
    induction n with
    | zero => intro i; exact good_pure cls _ _
    | succ n ih =>
      intro i
      exact good_cast cls _ (0 + (0 + 0)) 0 rfl
        (good_bind cls _ _ _ _ _ (hf i) fun _ => good_bind cls _ _ _ _ _ (by simpa using ih (i + 1))
          fun _ => good_pure cls _ _)

section
variable (l t : ℕ) (hl : l < 4) (ht : t < treesL l)
include hl ht

theorem good_chainL (lf c : ℕ) (ends : List Node) (hlf : lf < htN l) (hc : c < chainsL l) :
    ∀ n st x, st + n + 1 ≤ widthL l c → Good cls (idxL l t lf c st) n (chainL l t lf c ends st n x) := by
  intro n
  induction n with
  | zero => intro st x _; exact good_pure cls _ _
  | succ n ih =>
    intro st x h
    refine good_query_some cls _ _ _ _ (cls_step l t lf c st ends x hl ht hlf hc (by omega)) fun a => ?_
    refine good_cast cls _ (n + 0) n (by omega) (good_bind cls _ n 0 _ _ ?_ fun _ => good_pure cls _ _)
    have e : idxL l t lf c st + 1 = idxL l t lf c (st + 1) := by unfold idxL; omega
    rw [e]
    exact ih (st + 1) _ (by omega)

theorem good_chainsLs (lf : ℕ) (co : List ℕ) (hlf : lf < htN l) :
    ∀ k c ends, c + k ≤ chainsL l →
      Good cls (base l t + perLeaf l * lf + offL l c) (offL l (c + k) - offL l c)
        (chainsLs l t lf co k c ends) := by
  intro k
  induction k with
  | zero => intro c ends _; exact good_cast cls _ 0 _ (by simp) (good_pure cls _ _)
  | succ k ih =>
    intro c ends h
    have hw1 := widthL_pos l c
    have hmono := offL_mono l (c + 1) k
    have hs := offL_succ l c
    refine good_cast cls _ ((widthL l c - 1) + ((offL l (c + 1 + k) - offL l (c + 1)) + 0)) _
      (by rw [show c + (k + 1) = c + 1 + k by omega]; omega)
      (good_bind cls _ _ _ _ _ ?_ fun m => good_bind cls _ _ _ _ _ ?_ fun _ => good_pure cls _ _)
    · have g := good_chainL l t hl ht lf c ends hlf (by omega) (widthL l c - 1) 0 (startOf co lf c)
        (by omega)
      unfold idxL at g
      simpa using g
    · have e : base l t + perLeaf l * lf + offL l c + (widthL l c - 1) =
          base l t + perLeaf l * lf + offL l (c + 1) := by rw [hs]; omega
      rw [e]
      exact ih (c + 1) _ (by omega)

theorem good_leafL (lf : ℕ) (co : List ℕ) (hlf : lf < htN l) :
    Good cls (base l t + perLeaf l * lf) (perLeaf l) (leafL l t lf co) := by
  have g := good_chainsLs l t hl ht lf co hlf (chainsL l) 0 [] (by omega)
  have z : offL l 0 = 0 := by simp [offL]
  rw [z, Nat.add_zero, Nat.zero_add, Nat.sub_zero] at g
  exact g

theorem good_walkL (sk : SecretKey) :
    ∀ k i co, i + k ≤ htN l →
      Good cls (base l t + perLeaf l * i) (perLeaf l * k) (walkL sk l t k i co) := by
  intro k
  induction k with
  | zero => intro i co _; exact good_pure cls _ _
  | succ k ih =>
    intro i co h
    refine good_cast cls _ (0 + (perLeaf l + (perLeaf l * k + 0))) _ (by ring)
      (good_bind cls _ _ _ _ _ ?_ fun co' =>
        good_bind cls _ _ _ _ _ (by simpa using good_leafL l t hl ht i co' (by omega)) fun _ =>
          good_bind cls _ _ _ _ _ ?_ fun _ => good_pure cls _ _)
    · unfold refreshL
      split
      · exact good_coefsL _ _ _ _ _
      · exact good_pure cls _ _
    · have e : base l t + perLeaf l * i + 0 + perLeaf l = base l t + perLeaf l * (i + 1) := by ring
      rw [e]
      exact ih (i + 1) co' (by omega)

theorem good_layerLeaves (sk : SecretKey) :
    Good cls (base l t) (perTree l) (layerLeaves sk l t) := by
  have g := good_walkL l t hl ht sk (htN l) 0 [] (by omega)
  have e : perLeaf l * htN l = perTree l := by unfold perTree; ring
  rw [Nat.mul_zero, Nat.add_zero, e] at g
  exact g
end

theorem good_treeSeq (sk : SecretKey) (l : ℕ) (hl : l < 4) :
    ∀ k t, t + k ≤ treesL l → Good cls (base l t) (k * perTree l) (treeSeq sk l k t) := by
  intro k
  induction k with
  | zero => intro t _; exact good_cast cls _ 0 _ (by simp) (good_pure cls _ _)
  | succ k ih =>
    intro t h
    refine good_cast cls _ (perTree l + k * perTree l) _ (by ring)
      (good_bind cls _ _ _ _ _ (good_layerLeaves l t hl (by omega) sk) fun _ => ?_)
    have e : base l t + perTree l = base l (t + 1) := by unfold base; ring
    rw [e]
    exact ih (t + 1) (by omega)

theorem good_layer (sk : SecretKey) (l : ℕ) (hl : l < 4) :
    Good cls (start l) (treesL l * perTree l) (treeSeq sk l (treesL l) 0) := by
  have g := good_treeSeq sk l hl (treesL l) 0 (by omega)
  simpa [base] using g

/-- Under every table, `allTrees sk` asks all its chain steps in class order. -/
theorem good_all (sk : SecretKey) : Good cls 0 total (allTrees sk) := by
  unfold allTrees total
  have e3 : start 2 = start 3 + treesL 3 * perTree 3 := by simp [start, treesL]
  have e2 : start 1 = start 2 + treesL 2 * perTree 2 := by simp [start, treesL]
  have e1 : start 0 = start 1 + treesL 1 * perTree 1 := by simp [start, treesL]
  have z : start 3 = 0 := by simp [start]
  refine good_cast cls _ (treesL 3 * perTree 3 + (treesL 2 * perTree 2 + (treesL 1 * perTree 1 +
    treesL 0 * perTree 0))) _ (by rw [e1, e2, e3, z]; ring) ?_
  refine good_bind cls _ _ _ _ _ (z ▸ good_layer sk 3 (by decide)) fun _ => ?_
  refine good_bind cls _ _ _ _ _ ?_ fun _ => ?_
  · rw [show 0 + treesL 3 * perTree 3 = start 2 by rw [e3, z]]
    exact good_layer sk 2 (by decide)
  refine good_bind cls _ _ _ _ _ ?_ fun _ => ?_
  · rw [show 0 + treesL 3 * perTree 3 + treesL 2 * perTree 2 = start 1 by rw [e2, e3, z]]
    exact good_layer sk 1 (by decide)
  · rw [show 0 + treesL 3 * perTree 3 + treesL 2 * perTree 2 + treesL 1 * perTree 1 = start 0 by
      rw [e1, e2, e3, z]]
    exact good_layer sk 0 (by decide)

open scoped Classical in
/-- The chain placement schedule of one secret key, all layers and trees. -/
noncomputable def allSched (sk : SecretKey) : Sched Query (BitVec 256) :=
  ofGood cls (stepL 3 0 0 0 0 [] 0) (allTrees sk) total (good_all sk)

theorem allSched_n (sk : SecretKey) : (allSched sk).n = total := rfl

theorem allSched_tp (sk : SecretKey) (k : ℕ) (x : Query → BitVec 256) :
    (allSched sk).tp k x = kth cls (stepL 3 0 0 0 0 [] 0) (allTrees sk) k x := by
  unfold allSched ofGood
  exact ofProgram_tp cls _ _ _ _ _ k x

theorem allSched_occurrence (sk : SecretKey) (x : Query → BitVec 256)
    {q : Query} {k : ℕ} (seen : q ∈ queryList x (allTrees sk))
    (tag : cls q = some k) : k < total ∧ (allSched sk).tp k x = q := by
  let L := classified cls (queryList x (allTrees sk))
  have recorded : q ∈ L := List.mem_filter.mpr ⟨seen,by simp [tag]⟩
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp recorded
  have atI : L[i]? = some q := by rw [List.getElem?_eq_getElem hi,eq]
  have clsI := ordered_get cls _ 0 i q (good_all sk x).1 atI
  rw [tag, Nat.zero_add] at clsI
  have same : k = i := Option.some.inj clsI
  subst i
  constructor
  · simpa only [L, (good_all sk x).2] using hi
  · rw [allSched_tp, kth, atI] <;> rfl

theorem allSched_zero_occurs_iff (sk : SecretKey) {q : Query} {k : ℕ}
    (tag : cls q = some k) :
    q ∈ queryList (fun _ => 0) (allTrees sk) ↔
      k < total ∧ (allSched sk).d0 k = q := by
  constructor
  · intro seen
    exact allSched_occurrence sk (fun _ => 0) seen tag
  · rintro ⟨bound,eq⟩
    let L := classified cls (queryList (fun _ => 0) (allTrees sk))
    have hi : k < L.length := by simpa only [L, (good_all sk (fun _ => 0)).2] using bound
    change (L[k]?).getD (stepL 3 0 0 0 0 [] 0) = q at eq
    rw [List.getElem?_eq_getElem hi] at eq
    change L[k] = q at eq
    have mem : q ∈ L := eq ▸ List.getElem_mem hi
    exact (List.mem_filter.mp mem).1

/-- After the chain placement, the physical answer at every chain step's true packet (of any
tree of any layer, computed from the physical table) is the normalized word at the class's
distinguished cell. -/
theorem all_placed (sk : SecretKey) (y : Query → BitVec 256) (k : ℕ) (hk : k < total) :
    (allSched sk).placeUpTo (allSched sk).n y
      ((allSched sk).tp k ((allSched sk).placeUpTo (allSched sk).n y)) =
      y ((allSched sk).d0 k) :=
  (allSched sk).placed_tp y k (by rw [allSched_n]; exact hk)

/-- A query that is not a chain step of the walk is unclassified. -/
theorem cls_none (q : Query) (h : ∀ l t lf c st, classifyQuery q ≠ .wotsChain l t lf c st) :
    cls q = none := by
  unfold cls
  generalize hk : classifyQuery q = k at h
  cases k <;> first | rfl | exact absurd rfl (h _ _ _ _ _)

theorem allSched_cls (sk : SecretKey) : (allSched sk).cls = cls := by
  unfold allSched
  exact ofGood_cls cls _ _ _ _

/-- The chain placement leaves every cell that is not a chain step unchanged. -/
theorem placed_off_chain (sk : SecretKey) (y : Query → BitVec 256) (d : Query)
    (h : ∀ l t lf c st, classifyQuery d ≠ .wotsChain l t lf c st) :
    (allSched sk).placeUpTo (allSched sk).n y d = y d :=
  (allSched sk).placed_off _ y d fun j _ he => by
    rw [allSched_cls, cls_none d h] at he
    cases he

/-- In particular the physical table equals the normalized one at every judge offer packet,
hence on every upper block whose cells are offers. -/
theorem placed_offer (sk : SecretKey) (y : Query → BitVec 256) (d : Query) (l : ℕ)
    (h : classifyQuery d = .offer l) : (allSched sk).placeUpTo (allSched sk).n y d = y d :=
  placed_off_chain sk y d fun _ _ _ _ _ he => by rw [h] at he; cases he

#print axioms good_all
#print axioms placed_offer
#print axioms all_placed
end Uniform2752.Reader.PlaceLayers
