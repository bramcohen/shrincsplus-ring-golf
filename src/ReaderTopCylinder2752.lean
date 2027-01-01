import SignLogKeyRecovery2752
import SignLogHT3HeapReturn2752
import SignLogA5History2752
import Uniform2752AskedFootprint
import Uniform2752ReaderCylinders
import Uniform2752PacketClassifier

/-! # HT3 successful cylinders from the two scan passes (`4.2.1.2.1`, `4.2.1.2.1.1`)

Formalizes `docs/reduction/ReaderTopCylinder2752.md` §§1–3:
* **§1 (`4.2.1.2.1.1.1–5`)**: `inTop`, `tip_in`, `join_in`, and `pass_in` showing every query of
  both HT3 scan passes (`firstPass` and `recover` in `fullPass`) lies in `inTop` (avoiding the
  `pkMerge` exception at `j = 1` by tracking `2 ≤ j < 412`).
* **§2 (`4.2.1.2.1.1.6–7`)**: `calls_on_calls`, `calls_inTop`, `scanInput`, `topRead`, `topHit`,
  `topRead_glue` (gluing compatible hashes on `J_HT3 D` to identify both `topRead` maps and the
  `fullPass` result), and `top_common` (identifying `Opp 3` given the `§4.5.2.1.2` `selectedTop`
  label agreement on equal `fullPass` outputs).
* **§3 (`4.2.1.2.1.1.8`)**: `topCyl` and `top_covers`, selecting the HT3 opposite-label vector on
  any matching `J_HT3 D → Ans` and recovering `(w.getMem 0x18f0).toNat = (b x.p.2.2.2).val % 55304`.
-/

namespace Uniform2752.Reuse.Mask.LogRows
open ShrincsGolf OracleComp Alias29.Shortage
open Alias29.U2754.Images
open Alias29.Images.FieldTree (Node wireCircuit packHdr0 hiMaskOf hiMaskOf_lt_pow)
open Alias29.U2752.PacketClassifier (classifyQuery classify_circuit)
open Alias29.U2752.Top
  (tipQuery joinQuery fullPass firstPass recover fillP nextP shape tipP askP
   askB tipsB moreB useB batchNode batchDown leafOf St Ent Heap)
open Uniform2752.Asked (calls eval_on_calls calls_subset_footprint)
open Uniform2752.KeyTreeSep (QAll qall_bind qall_query qall_pure footprint_of_qall)
open RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan (HT3)
open Alias29.U2752.Top.Mem.SignerHeap (inputLeaves answer_root)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry (A5)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

/-! ## 1. The reachable joins (`4.2.1.2.1.1.1–5`) -/

/-- A query belongs to the HT3 top scan block (`J_HT3`). -/
def inTop (q : Query) : Prop :=
  q.1 = 0 ∧ topPacket (classifyQuery q)

/-- Every HT3 leaf-tip query lies in `inTop` (`4.2.1.2.1.1.1`). -/
theorem tip_in (j n : ℕ) (v : Node × Node × Node) : inTop (tipQuery j n v) := by
  have eq : tipQuery j n v =
      wireCircuit 1 (by decide) 1 3 0 (leafOf j % 4096) 0 (n % 128) [v.1, v.2.1, v.2.2] := by
    unfold tipQuery wireCircuit packHdr0
    simp only [Nat.mod_mod]
  have hm : hiMaskOf [v.1, v.2.1, v.2.2] < 8 := by
    have := hiMaskOf_lt_pow [v.1, v.2.1, v.2.2]
    simpa using this
  refine ⟨rfl, ?_⟩
  rw [eq, classify_circuit 1 3 0 (leafOf j % 4096) 0 (n % 128) [v.1, v.2.1, v.2.2]
    hm (by decide) (Nat.mod_lt _ (by decide)) (by decide) (Nat.mod_lt _ (by decide))
    (Or.inr (Or.inl rfl)) (fun h => absurd h (by decide))]
  simp only [show (1 : ℕ) ≠ 0 by decide, if_false, if_true]
  exact True.intro

/-- Every HT3 join query for `2 ≤ j < 412` lies in `inTop`, excluding `pkMerge` (`4.2.1.2.1.1.2`). -/
theorem join_in (j : ℕ) (lo : 2 ≤ j) (hi : j < 412) (a b : Node) : inTop (joinQuery j a b) := by
  have hlog : 1 ≤ Nat.log2 j := by
    rw [Nat.le_log2 (by omega)]
    omega
  have hm : hiMaskOf [a, b] < 8 := by
    have := hiMaskOf_lt_pow [a, b]
    have hlt : 2 ^ 2 < 8 := by decide
    exact (by simpa using this : hiMaskOf [a, b] < 2 ^ 2).trans hlt
  refine ⟨rfl, ?_⟩
  unfold joinQuery
  rw [classify_circuit 2 3 0 (j - 2 ^ Nat.log2 j) (8 - Nat.log2 j) 0 [a, b]
    hm (by decide) (by omega) (by omega) (by decide)
    (Or.inr (Or.inr (Or.inr rfl))) (fun _ h => by omega)]
  simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
    show (2 : ℕ) ≠ 9 by decide, if_false]
  exact True.intro

private theorem word_tip_in (T : List (Node × Node × Node)) (j n : ℕ) :
    QAll inTop (tipP T j n) :=
  qall_query _ _ _ (tip_in j n _) fun _ => qall_pure _ _

private theorem word_ask_in (j : ℕ) (lo : 2 ≤ j) (hi : j < 412)
    (l r : St) (p : ℕ × ℕ) : QAll inTop (askP j l r p) :=
  qall_query _ _ _ (join_in j lo hi _ _) fun _ => qall_pure _ _

/-- Carry `2 ≤ j` through `shape` recursion and `nextP` (`4.2.1.2.1.1.3`). -/
private theorem word_next_shape (T : List (Node × Node × Node)) :
    ∀ (f j : ℕ), 2 ≤ j → ∀ s, QAll inTop (nextP T (shape f j) s) := by
  intro f
  induction f with
  | zero =>
    intro j _ s
    cases s with
    | join => exact qall_pure _ _
    | tip es =>
      unfold shape nextP
      split
      · exact qall_bind _ _ _ (word_tip_in T _ _) fun _ => qall_pure _ _
      · exact qall_pure _ _
  | succ f ih =>
    intro j lo s
    unfold shape
    split_ifs with hj
    · cases s with
      | tip => exact qall_pure _ _
      | join es a b n ps =>
        unfold nextP
        split
        · refine qall_bind _ _ _
            (Alias29.U2752.Top.word_fill j (ih (2 * j) (by omega)) (ih (2 * j + 1) (by omega)) _ _) ?_
          intro x
          split
          · exact qall_bind _ _ _ (word_ask_in j lo hj _ _ _) fun _ => qall_pure _ _
          all_goals exact qall_pure _ _
        · exact qall_pure _ _
    · cases s with
      | join => exact qall_pure _ _
      | tip es =>
        unfold nextP
        split
        · exact qall_bind _ _ _ (word_tip_in T _ _) fun _ => qall_pure _ _
        · exact qall_pure _ _

private theorem word_first_in (T : List (Node × Node × Node)) :
    QAll inTop (firstPass T) :=
  qall_bind _ _ _
    (Alias29.U2752.Top.word_fill 1 (word_next_shape T 9 2 (by decide))
      (word_next_shape T 9 3 (by decide)) _ _)
    fun _ => qall_pure _ _

private theorem word_askB_in (j : ℕ) (lo : 2 ≤ j) (hi : j < 412)
    (le re : List Ent) (p : ℕ × ℕ) : QAll inTop (askB j le re p) :=
  qall_query _ _ _ (join_in j lo hi _ _) fun _ => qall_pure _ _

private theorem word_tips_in (T : List (Node × Node × Node)) (j : ℕ) :
    ∀ m es, QAll inTop (tipsB T j m es) := by
  intro m
  induction m with
  | zero => intro es; exact qall_pure _ _
  | succ m ih =>
    intro es
    unfold tipsB
    exact qall_bind _ _ _ (word_tip_in T j _) fun _ => ih _

private theorem word_more_in (j n : ℕ) (lo : 2 ≤ j) (hi : j < 412)
    (le re X Y : List Ent) : ∀ f es s q, QAll inTop (moreB j n le re X Y f es s q) := by
  intro f
  induction f with
  | zero => intro es s q; exact qall_pure _ _
  | succ f ih =>
    intro es s q
    unfold moreB
    split
    · exact qall_pure _ _
    cases q with
    | cons => exact qall_bind _ _ _ (word_askB_in j lo hi _ _ _) fun _ => ih _ _ _
    | nil =>
      dsimp only
      split
      · exact ih _ _ _
      · exact qall_pure _ _

private theorem word_use_in (j : ℕ) (lo : 2 ≤ j) (hi : j < 412)
    (le re F : List Ent) : ∀ ps es out, QAll inTop (useB j le re F ps es out) := by
  intro ps
  induction ps with
  | nil => intro es out; exact qall_pure _ _
  | cons p ps ih =>
    intro es out
    unfold useB
    split
    · exact ih _ _
    · exact qall_bind _ _ _ (word_askB_in j lo hi _ _ _) fun _ => ih _ _

/-- Recovery pass node queries lie in `inTop` for every `2 ≤ j` (`4.2.1.2.1.1.4`). -/
private theorem word_node_in (T : List (Node × Node × Node)) (j : ℕ) (lo : 2 ≤ j) (H : Heap) :
    QAll inTop (batchNode T j H) := by
  unfold batchNode
  split_ifs with hj
  · exact qall_bind _ _ _ (word_tips_in T j _ _) fun _ => qall_pure _ _
  · have hi : j < 412 := by omega
    exact qall_bind _ _ _ (word_more_in j _ lo hi _ _ _ _ _ _ _ _) fun _ =>
      qall_bind _ _ _ (word_use_in j lo hi _ _ _ _ _ _) fun _ => qall_pure _ _

private theorem word_down_in (T : List (Node × Node × Node)) :
    ∀ n H, QAll inTop (batchDown T n H) := by
  intro n
  induction n with
  | zero => intro H; exact qall_pure _ _
  | succ n ih =>
    intro H
    unfold batchDown
    exact qall_bind _ _ _ (word_node_in T (n + 2) (by omega) H) ih

private theorem word_recover_in (T : List (Node × Node × Node)) (x : Alias29.U2752.Top.Half) :
    QAll inTop (recover T x) :=
  qall_bind _ _ _ (word_down_in T _ _) fun _ => qall_pure _ _

/-- Every query issued by `fullPass T` (both passes) lies in `inTop` (`4.2.1.2.1.1.1–4`). -/
theorem pass_in (T : List (Node × Node × Node)) : QAll inTop (fullPass T) := by
  unfold fullPass
  refine qall_bind _ _ _ (word_first_in T) ?_
  intro o
  cases o with
  | picked => exact qall_pure _ _
  | retry x => exact word_recover_in T x

/-! ## 2. Call-list replay, gluing, and cylinder (`4.2.1.2.1.1.5–8`) -/

/-- Two hashes that agree on the calls of one run produce the exact same call list (`4.2.1.2.1.1.6`). -/
theorem calls_on_calls {α : Type} (h t : Hash) (p : OracleComp HashSpec α)
    (agree : ∀ q ∈ calls h p, t q = h q) : calls t p = calls h p := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    have hq : t q = h q := agree q (List.mem_cons_self ..)
    change q :: calls t (k (t q)) = q :: calls h (k (h q))
    rw [hq]
    exact congrArg (List.cons q) (ih (h q) fun r hr => agree r (List.mem_cons_of_mem _ hr))

/-- Lift every call of `fullPass T` to `J_HT3 D` when `Bank.book ⊆ D` (`4.2.1.2.1.1.5`). -/
theorem calls_inTop {D : Finset Query} (hb : Bank.book ⊆ D)
    (T : List (Node × Node × Node)) (h : Hash) {q : Query}
    (hq : q ∈ calls h (fullPass T)) : ∃ j : J_HT3 D, j.val.val = q := by
  have hi : inTop q := footprint_of_qall inTop (fullPass T) (pass_in T) q
    (calls_subset_footprint h (fullPass T) q hq)
  exact ⟨⟨⟨q, hb (Bank.included hi.1)⟩, hi.2⟩, rfl⟩

/-- Encoded HT3 leaf-triple input list for `fullPass`. -/
def scanInput (t : Tri 3) : List (Node × Node × Node) :=
  List.ofFn fun i : Fin (leaves 3) =>
    (BitVec.ofNat 129 (t i 0).val, BitVec.ofNat 129 (t i 1).val,
      BitVec.ofNat 129 (t i 2).val)

/-- Partial assignment recorded on `J_HT3 D` by `fullPass (scanInput t)` under hash `h`. -/
def topRead {D : Finset Query} (t : Tri 3) (h : Hash) (j : J_HT3 D) : Option Ans :=
  if j.val.val ∈ calls h (fullPass (scanInput t))
  then some (h j.val.val) else none

/-- Gluing compatible `topRead` maps identifies both the partial maps and the `fullPass` outputs
(`4.2.1.2.1.1.6`). -/
theorem topRead_glue {D : Finset Query} (hb : Bank.book ⊆ D) (t : Tri 3) (h₁ h₂ : Hash)
    (compat : ∀ j x y, topRead (D := D) t h₁ j = some x →
      topRead (D := D) t h₂ j = some y → x = y) :
    topRead (D := D) t h₁ = topRead (D := D) t h₂ ∧
      evalWithAnswerFn h₁ (fullPass (scanInput t)) =
        evalWithAnswerFn h₂ (fullPass (scanInput t)) := by
  let A := fullPass (scanInput t)
  have hshared : ∀ q, q ∈ calls h₁ A → q ∈ calls h₂ A → h₁ q = h₂ q := by
    intro q hq₁ hq₂
    obtain ⟨j, hj⟩ := calls_inTop hb (scanInput t) h₁ hq₁
    have e1 : topRead (D := D) t h₁ j = some (h₁ q) := by
      unfold topRead
      rw [hj, if_pos hq₁]
    have e2 : topRead (D := D) t h₂ j = some (h₂ q) := by
      unfold topRead
      rw [hj, if_pos hq₂]
    exact compat j (h₁ q) (h₂ q) e1 e2
  let g : Hash := fun q => if q ∈ calls h₁ A then h₁ q else h₂ q
  have hg₁ : ∀ q ∈ calls h₁ A, g q = h₁ q := fun q hq => if_pos hq
  have hg₂ : ∀ q ∈ calls h₂ A, g q = h₂ q := by
    intro q hq₂
    by_cases hq₁ : q ∈ calls h₁ A
    · simp only [g, if_pos hq₁, hshared q hq₁ hq₂]
    · simp only [g, if_neg hq₁]
  have hcalls : calls h₁ A = calls h₂ A :=
    (calls_on_calls h₁ g A hg₁).symm.trans (calls_on_calls h₂ g A hg₂)
  have heval : evalWithAnswerFn h₁ A = evalWithAnswerFn h₂ A :=
    (eval_on_calls h₁ g A hg₁).symm.trans (eval_on_calls h₂ g A hg₂)
  refine ⟨?_, heval⟩
  funext j
  unfold topRead
  by_cases hq : j.val.val ∈ calls h₁ A
  · have hq₂ : j.val.val ∈ calls h₂ A := hcalls ▸ hq
    rw [if_pos hq, if_pos hq₂, hshared j.val.val hq hq₂]
  · have hq₂ : j.val.val ∉ calls h₂ A := hcalls ▸ hq
    rw [if_neg hq, if_neg hq₂]

/-- Successful HT3 top-scan cylinder witness (`ReaderTopCylinder2752.md` §2). -/
def topHit {D : Finset Query} (t : Tri 3) (r : J_HT3 D → Option Ans) (b : Opp 3) : Prop :=
  ∃ (x : A5.Paid) (d w : MachineState), A5.Launch x d w ∧
    inputLeaves x.h x.sk = scanInput t ∧ r = topRead t x.h ∧
    ∀ i, (b i).val = HT3.label d i.val

/-- Commonality of `topHit` given the `§4.5.2.1.2` `selectedTop` decoded-label determinism on equal
`fullPass` tree pairs (`4.2.1.2.1.1.7`). -/
theorem top_common {D : Finset Query} (hb : Bank.book ⊆ D) (t : Tri 3)
    (hSel : ∀ (x y : A5.Paid) (dx wx dy wy : MachineState)
      (a : Alias29.U2752.Top.Tree × Alias29.U2752.Top.Tree),
      A5.Launch x dx wx → A5.Launch y dy wy →
      evalWithAnswerFn x.h (fullPass (inputLeaves x.h x.sk)) = some a →
      evalWithAnswerFn y.h (fullPass (inputLeaves y.h y.sk)) = some a →
      ∀ i : Fin (leaves 3), HT3.label dx i.val = HT3.label dy i.val)
    (r s : J_HT3 D → Option Ans) (b c : Opp 3)
    (left : topHit t r b) (right : topHit t s c)
    (compat : ∀ j x y, r j = some x → s j = some y → x = y) :
    r = s ∧ b = c := by
  obtain ⟨x, dx, wx, lx, tagx, rx, bx⟩ := left
  obtain ⟨y, dy, wy, ly, tagy, ry, by_⟩ := right
  subst rx ry
  obtain ⟨hread, heval⟩ := topRead_glue hb t x.h y.h compat
  obtain ⟨a, ha, _⟩ := answer_root x.top
  have hax : evalWithAnswerFn x.h (fullPass (inputLeaves x.h x.sk)) = some a := ha
  have hay : evalWithAnswerFn y.h (fullPass (inputLeaves y.h y.sk)) = some a := by
    rw [tagy, ← heval, ← tagx]
    exact hax
  refine ⟨hread, ?_⟩
  funext i
  exact Fin.ext ((bx i).trans ((hSel x y dx wx dy wy a lx ly hax hay i).trans (by_ i).symm))

/-- HT3 cylinder packaged from `topHit` and `top_common` (`4.2.1.2.1.1.8`). -/
def topCyl {D : Finset Query} (hb : Bank.book ⊆ D) (t : Tri 3)
    (hSel : ∀ (x y : A5.Paid) (dx wx dy wy : MachineState)
      (a : Alias29.U2752.Top.Tree × Alias29.U2752.Top.Tree),
      A5.Launch x dx wx → A5.Launch y dy wy →
      evalWithAnswerFn x.h (fullPass (inputLeaves x.h x.sk)) = some a →
      evalWithAnswerFn y.h (fullPass (inputLeaves y.h y.sk)) = some a →
      ∀ i : Fin (leaves 3), HT3.label dx i.val = HT3.label dy i.val) :
    Cylinders (J_HT3 D) 3 :=
  ⟨topHit t, top_common hb t hSel⟩

private theorem ht3_label_lt (d : MachineState) (r : ℕ) : HT3.label d r < 2 ^ 128 := by
  unfold HT3.label HT3.value
  have h1 := (d.getMem (HT3.ptr (HT3.sibling r 0))).isLt
  have h2 := (d.getMem (HT3.ptr (HT3.sibling r 0) + 8)).isLt
  omega

/-- Physical selection for HT3: any table agreeing on the `fullPass` calls selects `b` and
recovers the exact carried target `(w.getMem 0x18f0).toNat = (b x.p.2.2.2).val % 55304`
(`4.2.1.2.1.1.8`). -/
theorem top_covers {D : Finset Query} (hb : Bank.book ⊆ D) (t : Tri 3)
    (hSel : ∀ (x y : A5.Paid) (dx wx dy wy : MachineState)
      (a : Alias29.U2752.Top.Tree × Alias29.U2752.Top.Tree),
      A5.Launch x dx wx → A5.Launch y dy wy →
      evalWithAnswerFn x.h (fullPass (inputLeaves x.h x.sk)) = some a →
      evalWithAnswerFn y.h (fullPass (inputLeaves y.h y.sk)) = some a →
      ∀ i : Fin (leaves 3), HT3.label dx i.val = HT3.label dy i.val)
    {x : A5.Paid} {d w : MachineState} (launch : A5.Launch x d w)
    (tagged : inputLeaves x.h x.sk = scanInput t)
    (v : J_HT3 D → Ans)
    (agree : ∀ j, j.val.val ∈ calls x.h (fullPass (scanInput t)) →
      v j = x.h j.val.val) :
    ∃ b, (topCyl hb t hSel).select v = some b ∧
      (w.getMem 0x18f0).toNat = (b x.p.2.2.2).val % 55304 := by
  let b : Opp 3 := fun i => ⟨HT3.label d i.val, ht3_label_lt d i.val⟩
  have hok : (topCyl hb t hSel).success (topRead t x.h) b :=
    ⟨x, d, w, launch, tagged, rfl, fun _ => rfl⟩
  have hmatch : Cylinders.matchesBlock (topRead t x.h) v := by
    intro j ans h
    unfold topRead at h
    split_ifs at h with hmem
    · cases h
      exact agree j hmem
    · cases h
  refine ⟨b, (topCyl hb t hSel).select_of_success hok hmatch, ?_⟩
  rw [launch.top.target, HT3.word, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt ((Nat.mod_lt _ (by decide)).trans (by decide : 55304 < 2 ^ 64))

#print axioms tip_in
#print axioms join_in
#print axioms pass_in
#print axioms calls_on_calls
#print axioms calls_inTop
#print axioms topRead_glue
#print axioms top_common
#print axioms top_covers

end
end Uniform2752.Reuse.Mask.LogRows
