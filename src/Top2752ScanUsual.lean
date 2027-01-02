import Top2752ScanFed
import Top2752ScanSwap
import Top2752ScanInputs
import Top2752ScanPrefix
import Top2752ScanBlocks
import TopAllowanceBudget

/-!
# The usual case of the keygen allowance, and the keygen budget

Status: proves the `usual` premise of `Local.allowance_budget` for `scanFull` with the swap split,
and from it the keygen moment bound given only `path`, `fits` and the machine model
`d.tree sk = Top.root scanFull sk`; not shown: that model (the machine tie) or the path.

Statement.
* `firstPass_blocks`: the first pass costs one block per hash call.
* `fullPass_blocks_picked`: when the first pass picks, both passes cost the first pass.
* `hist_qall`: a query in the history of a run whose queries all satisfy `P` satisfies `P`;
  with `qall_leaves_scanNode` this gives the `off` field of `Env` (the keygen prefix asks no
  scan query).
* `Dscan`: the finite set of slot-shaped queries (every `tipQuery` of nodes `< 824` with nonce
  `< 5`, every `joinQuery` of nodes `< 412`), so `Env.inDQ` holds for any `D ⊇ Dscan`.
* `fedSlot_split`: the `fedSlot` input of `firstPass_swap`, from `split_fed`, with node classifier
  `nodeN q = (nodeOf q).map Fin.val` (`cntL_count`: its counts are HashSwap's `count`).
* `usual`: for `D ⊇ Dscan` and `ω` off `Exceptional`,
  `scanBlocks scanFull sk (extend D ∅ ((swapSplit D (root scanFull sk)).symm ω).1) ≤
  18 + reads (sampleEquiv _ ω).2`; in fact `≤ reads`, the 18 is spare.
* `Keygen.keygen_budget`: `Local.allowance_budget` with `D = footprint ∪ Dscan`, `swapSplit`,
  `draws`, `sampleEquiv`, `good`, `usual`, `rare_of_not_good` and `scanFull_blocks`:
  `s.budgetMoment sk .keygen BUDGET_KEYGEN ≤ 2^COMPRESSION_TAIL_PARAMETER` from `path`, `fits`
  and `model`.
-/

namespace Alias29.U2752.Top.Tape
open ShrincsGolf OracleComp
open Alias29.Images.FieldTree (Node merkleNodeOf)
open Alias29.U2752.Top
open Alias29.Contest (calls calls_bind calls_pure calls_map extend)
open Alias29.Swap (hist hist_prefix)
open ShrincsGolfCandidate.S2795.Scheme (compBlocks compBlocks_bind compBlocks_pure)
open ShrincsGolfCandidate.S2795.Machine.Base (compBlocks_map)
open Uniform2752.KeyTreeSep (QAll)
set_option autoImplicit false

/-! ### Runs -/

section Runs
variable (g : Hash)

theorem hist_map {α β : Type} (f : α → β) (p : OracleComp HashSpec α) (A : List Query) :
    hist g (f <$> p) A = hist g p A := by
  rw [map_eq_pure_bind, hist_bind, hist_pure]

/-- A query of the history of a run all of whose queries satisfy `P` satisfies `P`. -/
theorem hist_qall (P : Query → Prop) {α : Type} (p : OracleComp HashSpec α) (hp : QAll P p) :
    ∀ A : List Query, (∀ q ∈ A, P q) → ∀ q ∈ hist g p A, P q := by
  induction p using OracleComp.inductionOn with
  | pure a => intro A hA; exact hA
  | query_bind u k ih =>
    rw [QAll, OracleComp.construct_query_bind] at hp
    intro A hA
    obtain ⟨hu, hk⟩ := hp
    change ∀ q ∈ hist g (k (g u)) (if u ∈ A then A else A ++ [u]), P q
    refine ih (g u) (by rw [QAll]; exact hk (g u)) _ ?_
    intro q hq
    split at hq
    · exact hA q hq
    · rcases List.mem_append.mp hq with hq | hq
      · exact hA q hq
      · rw [List.mem_singleton.mp hq]; exact hu

/-- The first pass costs one block per hash call. -/
theorem firstPass_blocks (T : List (Node × Node × Node)) :
    compBlocks g (firstPass T) = calls g (firstPass T) := by
  rw [firstPass_eq]
  obtain ⟨b1, -, -⟩ := fillP_blocks g 1 rootShapes.1 rootShapes.2 (nextP T rootShapes.1)
    (nextP T rootShapes.2) (nextP_blocks g T _) (nextP_blocks g T _)
    (rootShapes.1.cap + rootShapes.2.cap) ⟨St.init rootShapes.1, St.init rootShapes.2, 0, []⟩
    (init_capped _) (init_capped _)
  obtain ⟨c1, -, -⟩ := fillP_calls g 1 rootShapes.1 rootShapes.2 (nextP T rootShapes.1)
    (nextP T rootShapes.2) (nextP_calls g T _) (nextP_calls g T _)
    (rootShapes.1.cap + rootShapes.2.cap) ⟨St.init rootShapes.1, St.init rootShapes.2, 0, []⟩
    (init_capped _) (init_capped _)
  unfold passCalls
  rw [compBlocks_bind, compBlocks_pure, calls_bind, calls_pure]
  omega

/-- When the first pass picks, both passes cost what the first pass costs. -/
theorem fullPass_blocks_picked (T : List (Node × Node × Node)) {u v : Tree}
    (e : evalWithAnswerFn g (firstPass T) = .picked u v) :
    compBlocks g (fullPass T) = compBlocks g (firstPass T) := by
  unfold fullPass
  rw [compBlocks_bind, e, compBlocks_pure, Nat.add_zero]

end Runs

/-! ### The swap tape -/

section Swap
open Uniform2752.Top.Allowance (Omega Rest Nd capN nodeOf nodeOf_of_scanNode swapSplit split_fed
  tau tau_pos sampleEquiv good labTape_tau rich_tau noTwins_tau)

/-- The node classifier of the swap, in `Nat`. -/
def nodeN (q : Query) : Option Nat := (nodeOf q).map Fin.val

theorem cntL_count (D : Finset Query) (c : Nd) (X : List Query) :
    cntL D nodeN c.val X = Alias29.Swap.count D nodeOf c X := by
  unfold cntL Alias29.Swap.count nodeN
  congr 1
  funext r
  congr 1
  apply propext
  constructor
  · rintro ⟨hr, e⟩
    refine ⟨hr, ?_⟩
    obtain ⟨c', h1, h2⟩ := Option.map_eq_some_iff.mp e
    rw [h1, Fin.ext h2]
  · rintro ⟨hr, e⟩
    exact ⟨hr, by rw [e]; rfl⟩

theorem nodeN_Q {τ : Nat → Nat → BitVec 256} (T : List (Node × Node × Node)) {c k : Nat}
    (hs : Slot c k) : nodeN (Q τ T c k) = some c := by
  unfold nodeN
  rw [nodeOf_of_scanNode (Q_node T hs) hs.2.1]
  rfl

/-- The slot-shaped queries: every leaf call and every join call of the heap. -/
def slotSet : Set Query :=
  Set.range (fun x : Fin 824 × Fin 5 × (Node × Node × Node) => tipQuery x.1 x.2.1 x.2.2) ∪
    Set.range (fun x : Fin 412 × Node × Node => joinQuery x.1 x.2.1 x.2.2)

theorem slotSet_finite : slotSet.Finite := (Set.finite_range _).union (Set.finite_range _)

/-- `slotSet` as a finite set. -/
noncomputable def Dscan : Finset Query := slotSet_finite.toFinset

theorem Q_mem_Dscan {τ : Nat → Nat → BitVec 256} (T : List (Node × Node × Node)) {c k : Nat}
    (hs : Slot c k) : Q τ T c k ∈ Dscan := by
  have h2 : c < 824 := hs.2.1
  have hk : k < capAt c := hs.2.2
  rw [Dscan, Set.Finite.mem_toFinset, slotSet, Set.mem_union, Set.mem_range, Set.mem_range]
  by_cases hc : 412 ≤ c
  · left
    rw [capAt_tip hc] at hk
    exact ⟨(⟨c, h2⟩, ⟨k, hk⟩, T.getD (leafOf c) default), (Q_tip T hc k).symm⟩
  · right
    have hc' : c < 412 := by omega
    refine ⟨(⟨c, hc'⟩,
      E τ (2 * c) ((found τ c (capAt (2 * c) + capAt (2 * c + 1))).getD k (0, 0)).1,
      E τ (2 * c + 1) ((found τ c (capAt (2 * c) + capAt (2 * c + 1))).getD k (0, 0)).2), ?_⟩
    rw [Q_join T hc' k]

variable {D : Finset Query}

/-- `fedSlot` of `firstPass_swap`, from `split_fed`, when the first pass's history is a prefix
of the history of the swap's program. -/
theorem fedSlot_split {α : Type} (p : OracleComp HashSpec α) (ω : Omega (Rest D))
    (T : List (Node × Node × Node)) (A0 : List Query)
    (hp : ∃ R, hist (Alias29.Swap.tab D ((swapSplit D p).symm ω).1) p [] =
      hist (Alias29.Swap.tab D ((swapSplit D p).symm ω).1) (firstPass T) A0 ++ R) :
    ∀ X q B, hist (Alias29.Swap.tab D ((swapSplit D p).symm ω).1) (firstPass T) A0 = X ++ q :: B →
      q ∈ D → ∀ c, nodeN q = some c → cntL D nodeN c X < capAt c →
      Alias29.Swap.tab D ((swapSplit D p).symm ω).1 q = tau D ω c (cntL D nodeN c X) := by
  intro X q B e hq c hc hlt
  obtain ⟨R, hR⟩ := hp
  obtain ⟨c', h1, h2⟩ := Option.map_eq_some_iff.mp hc
  subst h2
  have hcnt : Alias29.Swap.count D nodeOf c' X < capN c' := by
    rw [← cntL_count]; exact hlt
  have hs : Alias29.Swap.slot D nodeOf capN X q = some ⟨c', ⟨_, hcnt⟩⟩ := by
    unfold Alias29.Swap.slot
    rw [if_pos hq]
    simp only [h1]
    rw [dif_pos hcnt]
  rw [split_fed D p ω (by rw [hR, e, List.append_assoc]; rfl) hs, ← tau_pos]
  simp only [cntL_count]

/-- The `usual` premise of `Local.allowance_budget` for the full scan, with the swap split over
any `D` that holds the slot-shaped queries: off `Exceptional` the scan costs at most the
experiment's reads. -/
theorem usual (sk : SecretKey) (hD : Dscan ⊆ D) (ω : Omega (Rest D)) (hg : good (Rest D) ω) :
    scanBlocks scanFull sk (extend D ∅ ((swapSplit D (root scanFull sk)).symm ω).1) ≤
      18 + Uniform2752.Top.Allowance.reads (sampleEquiv (Rest D) ω).2 := by
  set p := root scanFull sk
  set h := extend D ∅ ((swapSplit D p).symm ω).1 with hh
  rw [Alias29.Swap.extend_tab] at hh
  set T := triples (evalWithAnswerFn h (leaves sk))
  set A0 := hist h (leaves sk) []
  have env : Env (tau D ω) T D nodeN A0 :=
    { nodeQ := fun c k hs => nodeN_Q T hs
      inDQ := fun c k hs => Finset.mem_of_subset hD (Q_mem_Dscan (τ := tau D ω) T hs)
      off := fun q hq c ⟨_, hc⟩ => by
        have := hist_qall h _ (leaves sk) (qall_leaves_scanNode sk) [] (fun _ h => absurd h
          List.not_mem_nil) q hq
        unfold nodeN nodeOf at hc
        rw [this] at hc
        simp at hc
      rich := rich_tau D ω hg
      nt := noTwins_tau D ω hg }
  have hp : ∃ R, hist h p [] = hist h (firstPass T) A0 ++ R := by
    show ∃ R, hist h (leaves sk >>= fun ls => Option.map scanFull.pair <$> scanFull.run (triples ls)) [] = _
    rw [hist_bind, hist_map]
    show ∃ R, hist h (firstPass T >>= _) A0 = _
    rw [hist_bind]
    exact hist_prefix h _ _
  obtain ⟨⟨u, v, pk⟩, cl⟩ := firstPass_swap env h (by rw [hh]; exact fedSlot_split p ω T A0 (by rw [← hh]; exact hp))
    ω.1 (labTape_tau D ω)
  show compBlocks h (fullPass T) ≤ _
  rw [fullPass_blocks_picked h T pk, firstPass_blocks, cl]
  exact Nat.le_add_left _ _

end Swap

end Alias29.U2752.Top.Tape

namespace Alias29.U2752.Keygen
open ShrincsGolf Alias29.Contest OracleComp
open Alias29.Images.FieldTree (Node)
open Uniform2752.Top Uniform2752.Top.Allowance
open Alias29.U2752.Top.Tape (Dscan usual)

/-- The keygen moment bound from a path and the machine model alone: `Local.allowance_budget`
with `D = footprint ∪ Dscan`, the swap split of `root scanFull sk`, the 411 site draws of
`Top2752ScanOmega`, `usual`, `rare_of_not_good` and `scanFull_blocks`. -/
theorem keygen_budget {s : Submission} {b : Budget} {d : Plan (Node × Node)} {sk : SecretKey}
    (path : Local s b d sk) (fits : b.bound < CYCLE_LIMIT)
    (model : d.tree sk = Top.root Top.scanFull sk) :
    s.budgetMoment sk .keygen BUDGET_KEYGEN ≤ (2 : ENNReal)^COMPRESSION_TAIL_PARAMETER := by
  classical
  let D : Finset Query := footprint (liftM (d.tree sk) : OracleComp World _) ∪ Dscan
  exact Local.allowance_budget path fits Top.scanFull model D Finset.subset_union_left
    (swapSplit D (Top.root Top.scanFull sk)) (draws (Rest D)) (sampleEquiv (Rest D)) (good (Rest D))
    (fun ω hg => usual sk Finset.subset_union_right ω hg)
    (fun ω hg => rare_of_not_good (Rest D) ω hg)
    (fun ω _ => Top.scanFull_blocks _ sk)

end Alias29.U2752.Keygen

namespace Alias29.U2752.Top.Tape

end Alias29.U2752.Top.Tape
