import Uniform2752TopScan
import HonestCostTransfer
import Keygen2752

/-! Turn the HT3 list estimate into the key event of the public keygen
plan. The application must exhibit the fresh draws and describe how an
empty search handles the two branches of each join. It need not supply
a probability estimate or a transcript of a successful early exit. -/

namespace Uniform2752.Top
open Finset ShrincsGolfCandidate.Match
set_option autoImplicit false

variable {Ω : Type} {i : Site}

def Draw.ready (x : Draw Ω i) (ω : Ω) : Prop :=
  let p := (x.split ω).1
  Disjoint (x.left p) (x.right p) ∧
    (spec i).child ≤ #(x.left p) ∧ (spec i).child ≤ #(x.right p)

def Draw.matchesKept (x : Draw Ω i) (ω : Ω) : ℕ :=
  let p := (x.split ω).1
  cntU (residue (schedule i).1.1) univ (x.left p) (x.right p)
    (fun j => (x.split ω).2 (x.loc p j))

/-- A failed run delivers zero entries at the root. Each leaf supplies
five. At any join with two full children, the algorithm takes disjoint
lists of the required sizes and delivers at least the retained matches
up to the cap. No condition is placed on a join with a short child. -/
def EmptyRoot (x : ∀ j : Site, Draw Ω j) (ω : Ω) : Prop :=
  ∃ delivered : ℕ → ℕ, delivered 1 = 0 ∧
    (∀ j, 412 ≤ j → j < 824 → 5 ≤ delivered j) ∧
    (∀ i : Site,
      let j := i.val + 1
      cap (2*j) ≤ delivered (2*j) → cap (2*j+1) ≤ delivered (2*j+1) →
        (x i).ready ω ∧ min (spec i).target ((x i).matchesKept ω) ≤ delivered j)

/-- Choose the last underfilled position in heap order. Its children are
both full, so that position must have too few retained matches. -/
theorem empty_short {x : ∀ j : Site, Draw Ω j} {ω : Ω} (e : EmptyRoot x ω) :
    ∃ i, (x i).short ω := by
  obtain ⟨d, root, leaves, join⟩ := e
  let bad := (range 824).filter fun j => 0 < j ∧ d j < cap j
  have ne : bad.Nonempty := ⟨1, by simp [bad, root, cap, row]⟩
  let j := bad.max' ne
  have mem : j ∈ bad := max'_mem _ _
  obtain ⟨hj, pos, small⟩ := mem_filter.mp mem
  have lt := mem_range.mp hj
  have node : j < 412 := by
    by_contra! h
    rw [cap, if_neg (not_lt_of_ge h)] at small
    exact (leaves _ h lt).not_gt small
  have full (a : ℕ) (lo : j < a) (hi : a < 824) : cap a ≤ d a := by
    by_contra! h
    exact lo.not_ge (le_max' bad a (mem_filter.mpr ⟨mem_range.mpr hi, by omega, h⟩))
  let i : Site := ⟨j - 1, by omega⟩
  have idx : i.val + 1 = j := Nat.sub_add_cancel pos
  have short : d (i.val + 1) < (spec i).target := by
    rw [cap, if_pos node] at small
    simpa only [spec, idx] using small
  obtain ⟨ready, amount⟩ := join i (full _ (by omega) (by omega)) (full _ (by omega) (by omega))
  have miss : (x i).matchesKept ω < (spec i).target := by omega
  exact ⟨i, ready.1, ready.2.1, ready.2.2, miss⟩

theorem empty_bound [Fintype Ω] (x : ∀ j : Site, Draw Ω j) :
    pr (EmptyRoot x) ≤ 717 / 2^142 :=
  (pr_mono fun _ h => empty_short h).trans (root_paid x)

#print axioms empty_short
#print axioms empty_bound
end Uniform2752.Top

namespace Alias29.U2752.Keygen
open ShrincsGolf OracleComp OracleComp.EvalDist Alias29.Contest
open Uniform2752.Top ShrincsGolfCandidate.Match
set_option autoImplicit false

variable {A : Type} (d : Plan A)

/-- Only the top search is tested. The public key computation can still
succeed through the fallback on exactly this event. -/
def Plan.lost (sk : SecretKey) : OracleComp HashSpec Bool := Option.isNone <$> d.tree sk

theorem Plan.lost_bound (sk : SecretKey) (D : Finset Query)
    (covers : footprint (liftM (d.lost sk) : OracleComp World Bool) ⊆ D)
    (x : ∀ j : Site, Draw (D → BitVec 256) j)
    (onMiss : ∀ g, evalWithAnswerFn (extend D ∅ g) (d.tree sk) = none → EmptyRoot x g) :
    Pr[fun l => l = true | withRandomOracle (d.lost sk)] ≤ 717 / 2^142 := by
  classical
  rw [← probEvent_evalSPMF (withRandomOracle (d.lost sk)),
    withRandomOracle_eager _ D covers, probEvent_evalSPMF, probEvent_map, table_probability]
  refine le_trans ?_ ((ENNReal.ofReal_le_ofReal (empty_bound x)).trans ?_)
  · apply ENNReal.ofReal_le_ofReal
    apply Finset.expect_le_expect
    intro g _
    apply ind_le
    simpa only [Function.comp_apply, Plan.lost, evalWithAnswerFn_map, Option.isNone_iff_eq_none]
      using onMiss g
  · rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    norm_num

#print axioms Plan.lost_bound
end Alias29.U2752.Keygen
