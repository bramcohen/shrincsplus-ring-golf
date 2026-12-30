import Top2752Leaves
import Uniform2752PacketClassifier
import Uniform2752ReaderProgram

/-!
# Placement of the HT3 chain classes of the 2,752 signer (ReaderMixture §2, layer 3)

The ideal program is the referee's `Alias29.U2752.Top.leaves sk` (412 leaves, 22 chains each,
chain `c` of `width c` marks; `Top2752Leaves`). Its chain steps are the classified queries:

* `cls q`: a query that `classifyQuery` reads as `.wotsChain 3 0 lf c st`, with `lf < 412`,
  `c < 22` and `st + 1 < width c`, has class `idx lf c st = 923 lf + off c + st`
  (`off c` = the steps of chains `0, …, c − 1` in a leaf: 41 for chain 0, 42 for the others);
  every other query is unclassified.
* `cls_step`: step `st` of chain `c` of leaf `lf` (`stepQuery`, plain or folded) has class
  `idx lf c st`, from `classify_circuit`; `cls_prf`: a coefficient request (`wirePrf`) is
  unclassified (`.prf`).
* `good_leaves`: under every table, `leaves sk` asks its chain steps in class order
  `0, 1, …, 380 275` (coefficient requests interleaved), so `topSched sk` is an adaptive schedule
  (`Program.ofGood`). Its true packet of class `k` against `x` is the `k`-th chain step that
  `leaves sk` asks when answered from `x`: the chain start comes from the coefficient answers in
  `x`, every later step from the previous answer in `x`, and the folded steps from the earlier
  chains' endpoints in `x`.
* `top_placed`: after placement (`Sched.placeUpTo`), the physical answer at every HT3 true packet,
  computed from the physical table, is the normalized word at that class's distinguished cell.

Not here: the identification of this ideal program with the image's HT3 routine (the
docstring of `Top2752Leaves` says it is read by hand from the generator), and the classes of
the lower layers.
-/
set_option autoImplicit false
set_option maxRecDepth 8000

namespace Uniform2752.Reader.PlaceTop
open ShrincsGolf OracleComp
open Uniform2752.Reader.Program
open Uniform2752.Reader.Schedule
open Alias29.U2752.Top (leaves walk refresh leafMarks chains chain stepQuery width)
open Alias29.Images.FieldTree (Node wireF wireFold wireCircuit wirePrf wirePrfHt packHdr0 coefsM
  seqM hiMaskOf hiMaskOf_lt_pow TAG_PRF chainNodeOf startOf)
open Alias29.U2752.PacketClassifier (classifyQuery classifyWords classify_circuit classify_mk
  PacketKind)

/-- Steps of chains `0, …, c − 1` in one HT3 leaf. -/
def off (c : ℕ) : ℕ := if c = 0 then 0 else 41 + 42 * (c - 1)

/-- The class of step `st` of chain `c` of leaf `lf`. -/
def idx (lf c st : ℕ) : ℕ := 923 * lf + off c + st

/-- HT3 chain steps are classified by their place in the leaf walk; all else is unclassified. -/
def clsK : PacketKind → Option ℕ
  | .wotsChain l t lf c st =>
    if l = 3 ∧ t = 0 ∧ lf < 412 ∧ c < 22 ∧ st + 1 < width c then some (idx lf c st) else none
  | _ => none

noncomputable def cls (q : Query) : Option ℕ := clsK (classifyQuery q)

theorem width_le (c : ℕ) : width c ≤ 43 := by unfold width; split <;> omega

theorem mask1 (a : Node) : hiMaskOf [a] < 8 := by
  have := hiMaskOf_lt_pow [a]; simp at this; omega

theorem mask3 (a b c : Node) : hiMaskOf [a, b, c] < 8 := by
  have := hiMaskOf_lt_pow [a, b, c]; simp at this; omega

theorem cls_of (q : Query) (lf c st : ℕ) (hk : classifyQuery q = .wotsChain 3 0 lf c st)
    (hlf : lf < 412) (hc : c < 22) (hst : st + 1 < width c) : cls q = some (idx lf c st) := by
  unfold cls
  rw [hk]
  exact if_pos ⟨rfl, rfl, hlf, hc, hst⟩

theorem cls_step (lf c st : ℕ) (ends : List Node) (x : Node) (hlf : lf < 412) (hc : c < 22)
    (hst : st + 1 < width c) : cls (stepQuery lf c st ends x) = some (idx lf c st) := by
  have hs : st < 128 := by have := width_le c; omega
  refine cls_of _ lf c st ?_ hlf hc hst
  unfold stepQuery
  split
  · unfold wireF
    rw [classify_circuit _ _ _ _ _ _ _ (mask1 x) (by decide) (by omega) (by omega) hs (Or.inl rfl)
      (fun h => absurd h (by decide))]
    simp
  · unfold wireFold
    rw [classify_circuit _ _ _ _ _ _ _ (mask3 _ _ _) (by decide) (by omega) (by omega) hs
      (Or.inl rfl) (fun h => absurd h (by decide))]
    simp

theorem classifyWords_prf (w0 w1 : ℕ) (h : w0 % 256 = 1) : classifyWords w0 w1 = .prf := by
  unfold classifyWords
  simp [h]

theorem hdr_tag (t k layer i1 i2 : ℕ) (ht : t < 256) :
    (packHdr0 t k layer i1 i2 0 0).toNat % 256 = t := by
  unfold packHdr0
  rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by norm_num : 256 ∣ 2 ^ 64)]
  omega

/-- A coefficient request is a PRF query. -/
theorem classify_prf (b : Bool) (layer word1 idx1 idx2 : ℕ) (sd : BitVec 128) :
    classifyQuery (wirePrf b layer word1 idx1 idx2 sd) = .prf := by
  have ht := hdr_tag TAG_PRF (if b then 1 else 0) layer idx1 idx2 (by decide)
  unfold wirePrf
  rw [classify_mk _ (by simp only [if_true]; intro e; rw [e] at ht; exact absurd ht (by decide))]
  simp only [if_true]
  exact classifyWords_prf _ _ ht

theorem cls_prf (b : Bool) (layer word1 idx1 idx2 : ℕ) (sd : BitVec 128) :
    cls (wirePrf b layer word1 idx1 idx2 sd) = none := by
  unfold cls
  rw [classify_prf]
  rfl

/-! ### The leaf walk asks its chain steps in class order -/

theorem good_hQuery_none {β : Type} (c n : ℕ) (q : Query) (f : BitVec 256 → OracleComp HashSpec β)
    (hq : cls q = none) (hf : ∀ v, Good cls c n (f v)) :
    Good cls c n (Alias29.Contest.hQuery q >>= f) :=
  good_query_none cls c n q f hq hf

theorem good_hQuery_some {β : Type} (c n : ℕ) (q : Query) (f : BitVec 256 → OracleComp HashSpec β)
    (hq : cls q = some c) (hf : ∀ v, Good cls (c + 1) n (f v)) :
    Good cls c (n + 1) (Alias29.Contest.hQuery q >>= f) :=
  good_query_some cls c n q f hq hf

theorem good_chain (lf c : ℕ) (ends : List Node) (hlf : lf < 412) (hc : c < 22) :
    ∀ n st x, st + n + 1 ≤ width c → Good cls (idx lf c st) n (chain lf c ends st n x) := by
  intro n
  induction n with
  | zero => intro st x _; exact good_pure cls _ _
  | succ n ih =>
    intro st x h
    refine good_hQuery_some _ _ _ _ (cls_step lf c st ends x hlf hc (by omega)) fun a => ?_
    refine good_cast cls _ (n + 0) n (by omega) (good_bind cls _ n 0 _ _ ?_ fun _ => good_pure cls _ _)
    have e : idx lf c st + 1 = idx lf c (st + 1) := by unfold idx; omega
    rw [e]
    exact ih (st + 1) _ (by omega)

theorem off_succ (c : ℕ) : off (c + 1) = off c + (width c - 1) := by
  unfold off width; split <;> split <;> omega

theorem good_chains (lf : ℕ) (co : List ℕ) (hlf : lf < 412) :
    ∀ k c ends, c + k ≤ 22 →
      Good cls (923 * lf + off c) (off (c + k) - off c) (chains lf co k c ends) := by
  intro k
  induction k with
  | zero => intro c ends _; exact good_cast cls _ 0 _ (by simp) (good_pure cls _ _)
  | succ k ih =>
    intro c ends h
    have hw := width_le c
    have hw1 : 1 ≤ width c := by unfold width; split <;> omega
    have hmono : off (c + 1) ≤ off (c + 1 + k) := by unfold off; split <;> split <;> omega
    refine good_cast cls _ ((width c - 1) + ((off (c + 1 + k) - off (c + 1)) + 0)) _
      (by rw [show c + (k + 1) = c + 1 + k by omega]; have := off_succ c; omega)
      (good_bind cls _ _ _ _ _ ?_ fun m => good_bind cls _ _ _ _ _ ?_ fun _ => good_pure cls _ _)
    · have g := good_chain lf c ends hlf (by omega) (width c - 1) 0 (startOf co lf c) (by omega)
      unfold idx at g
      simpa using g
    · have e : 923 * lf + off c + (width c - 1) = 923 * lf + off (c + 1) := by rw [off_succ]; omega
      rw [e]
      exact ih (c + 1) _ (by omega)

theorem good_leafMarks (lf : ℕ) (co : List ℕ) (hlf : lf < 412) :
    Good cls (923 * lf) 923 (leafMarks lf co) := by
  have g := good_chains lf co hlf 22 0 [] (by omega)
  unfold leafMarks
  exact good_cast cls _ _ _ (by simp [off]) g

theorem good_seqM {α : Type} (c : ℕ) (f : ℕ → OracleComp HashSpec α) (hf : ∀ i, Good cls c 0 (f i)) :
    ∀ n i, Good cls c 0 (seqM f n i) := by
  intro n
  induction n with
  | zero => intro i; exact good_pure cls _ _
  | succ n ih =>
    intro i
    exact good_cast cls _ (0 + (0 + 0)) 0 rfl
      (good_bind cls _ _ _ _ _ (hf i) fun _ => good_bind cls _ _ _ _ _ (by simpa using ih (i + 1))
        fun _ => good_pure cls _ _)

theorem good_coefs (c : ℕ) (seed : BitVec 128) (l tree g : ℕ) : Good cls c 0 (coefsM seed l tree g) := by
  unfold coefsM
  exact good_cast cls _ (0 + 0) 0 rfl (good_bind cls _ _ _ _ _
    (good_seqM c _ (fun i => good_cast cls _ 0 0 rfl (good_hQuery_none _ _ _ _ (cls_prf _ _ _ _ _ _)
      fun _ => good_pure cls _ _)) _ _) fun _ => good_pure cls _ _)

theorem good_refresh (c : ℕ) (sk : SecretKey) (i : ℕ) (co : List ℕ) : Good cls c 0 (refresh sk i co) := by
  unfold refresh
  split
  · exact good_coefs c _ _ _ _
  · exact good_pure cls _ _

theorem good_walk (sk : SecretKey) :
    ∀ k i co, i + k ≤ 412 → Good cls (923 * i) (923 * k) (walk sk k i co) := by
  intro k
  induction k with
  | zero => intro i co _; exact good_pure cls _ _
  | succ k ih =>
    intro i co h
    refine good_cast cls _ (0 + (923 + (923 * k + 0))) _ (by ring)
      (good_bind cls _ _ _ _ _ (good_refresh _ sk i co) fun co' =>
        good_bind cls _ _ _ _ _ (by simpa using good_leafMarks i co' (by omega)) fun _ =>
          good_bind cls _ _ _ _ _ ?_ fun _ => good_pure cls _ _)
    have e : 923 * i + 0 + 923 = 923 * (i + 1) := by ring
    rw [e]
    exact ih (i + 1) co' (by omega)

/-- `leaves sk` asks its 380,276 HT3 chain steps in class order under every table. -/
theorem good_leaves (sk : SecretKey) : Good cls 0 380276 (leaves sk) := by
  have g := good_walk sk 412 0 [] (by omega)
  unfold leaves
  exact good_cast cls _ _ _ (by norm_num) g

open scoped Classical in
/-- The HT3 placement schedule of one secret key. -/
noncomputable def topSched (sk : SecretKey) : Sched Query (BitVec 256) :=
  ofGood cls (stepQuery 0 0 0 [] 0) (leaves sk) 380276 (good_leaves sk)

theorem topSched_n (sk : SecretKey) : (topSched sk).n = 380276 := rfl

theorem topSched_tp (sk : SecretKey) (k : ℕ) (x : Query → BitVec 256) :
    (topSched sk).tp k x = kth cls (stepQuery 0 0 0 [] 0) (leaves sk) k x := by
  unfold topSched ofGood
  exact ofProgram_tp cls _ _ _ _ _ k x

/-- After the HT3 placement, the physical answer at each HT3 true packet (the `k`-th chain step
that `leaves sk` asks, computed from the physical table) is the normalized word at the class's
distinguished cell. -/
theorem top_placed (sk : SecretKey) (y : Query → BitVec 256) (k : ℕ) (hk : k < 380276) :
    (topSched sk).placeUpTo (topSched sk).n y
      ((topSched sk).tp k ((topSched sk).placeUpTo (topSched sk).n y)) =
      y ((topSched sk).d0 k) :=
  (topSched sk).placed_tp y k (by rw [topSched_n]; exact hk)

#print axioms good_leaves
#print axioms top_placed
end Uniform2752.Reader.PlaceTop
