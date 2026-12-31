import Uniform2752InteriorJointReach

/-! JointScalar2752. A necessary and sufficient inequality on each offset fibre. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Bands.Arrival
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch RootElim InteriorFoldRecur
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
noncomputable section
variable {k : Fin 3} {q : ℕ}

private def blank : Model (Fin 0) (Fin 0) :=
  ⟨fun _ => none,∅,fun _ => ∅,fun _ _ => 0,fun _ _ => 0,fun _ => 0,2048⟩

private def unitPlan : blank.Plan ∅ :=
  ⟨fun _ => ∅,fun t => Fin.elim0 t,fun t => Fin.elim0 t⟩

private def unitHistory : blank.Histories ∅ Unit Unit where
  W := {()}
  plan _ := unitPlan
  src _ := ⟨∅,id,empty_subset _,(by intro y; exact Fin.elim0 y),fun y => Fin.elim0 y⟩
  base _ _ := 0
  pos _ _ _ := le_rfl
  label _ _ := ()
  unique _ _ _ _ _ _ := Subsingleton.elim _ _

private def unitGeometry : unitHistory.Geometry (fun _ => 0) where
  den := rfl
  rank _ _ := 0
  inj _ _ := by intro y; exact Fin.elim0 y
  last _ _ _ y := Fin.elim0 y
  site _ _ y := Fin.elim0 y

private theorem blankHyp : blank.Hyp (fun _ => 0) (fun _ => 0) := by
  refine ⟨?_,fun t => Fin.elim0 t,fun y => Fin.elim0 y,fun y => Fin.elim0 y,
    fun y => Fin.elim0 y,fun t => Fin.elim0 t,fun t => Fin.elim0 t⟩
  change (0 : ℚ) < 2048
  norm_num

theorem token_iff {f : Draw q} {cost : ℚ} (hn : 0 ≤ cost) :
    TokenSlice k f cost ↔ normalized k f ≤ cost := by
  refine ⟨TokenSlice.bound,fun h => ?_⟩
  refine TokenSlice.ofRecords unitHistory () (fun _ _ => 0) (fun _ => f)
    cost 1 hn ?_ ?_ blankHyp (fun _ => le_rfl) unitGeometry ?_ ?_ ?_
  · intro a r
    simp [unitHistory]
  · intro x _
    simpa [unitHistory,unitPlan,Model.Plan.present,blank] using h
  · intro x _ y
    exact Fin.elim0 y
  · rw [Model.total_empty]
    simp [blank]
  · simp

def pairDraw (F : Family k q) (c : Case) (u : Trace11)
    (x : Finset (Fin q) × Offsets) : Draw q := fun a r =>
  ∑ t ∈ (members F c u).filter (fun t => F.mass t a r ≠ 0)
    with pairOf (offsets k) t a r = x, F.mass t a r

def allowance (k : Fin 3) (q : ℕ) (u : Trace11) (g : ℕ → ℚ) (o : Offsets) :=
  ((16*2^k.val-1 : ℕ) : ℚ)^(q-u.1.2.2.1.val) *
    guardCost (g (finalState u).2.1.val) (finalState u).2.2.1.val o

def rowPrice (k : Fin 3) (q : ℕ) (u : Trace11) (g : ℕ → ℚ) (w : Weight) :=
  rowWeight u (program (16*2^k.val) q (guardRate g) w)

def ScalarQuote (S : Source k q) (c : Case) (u : Trace11) (g : ℕ → ℚ) (w : Weight) : Prop :=
  (∀ i, 0 ≤ rowPrice k q u g w i) ∧
  ∀ initial ∈ powersetCard u.1.2.2.1.val (univ : Finset (Fin q)), ∀ o : Offsets,
    normalized k (pairDraw S.family c u (initial,o)) ≤
      allowance k q u g o * ∏ i, rowPrice k q u g w i

variable {S : Source k q} {c : Case} {u : Trace11} {g : ℕ → ℚ} {w : Weight}

theorem allowancePos (hg : ∀ f, 0 ≤ g f) (o : Offsets) : 0 ≤ allowance k q u g o := by
  have h := hg (finalState u).2.1.val
  unfold allowance guardCost guardUnit
  positivity

theorem pairPartition {B : Fin 11 → Type} [∀ i, Fintype (B i)]
    (F : Family k q) (code : Desc k q → Bucket q → Ticket → ∀ i, B i)
    (x : Finset (Fin q) × Offsets) (a : Bucket q) (r : Ticket) :
    pairDraw F c u x a r =
      ∑ z, splitDraw F c u code (pairOf (offsets k)) z x a r := by
  let T := ((members F c u).filter (fun t => F.mass t a r ≠ 0)).filter
    (fun t => pairOf (offsets k) t a r = x)
  have maps : ∀ t ∈ T, code t a r ∈ (univ : Finset (∀ i, B i)) := fun _ _ => mem_univ _
  change (∑ t ∈ T, F.mass t a r) = _
  rw [sum_fiberwise_of_maps_to maps (fun t => F.mass t a r)]
  refine sum_congr rfl fun z _ => ?_
  unfold splitDraw
  refine sum_congr ?_ fun _ _ => rfl
  ext t
  simp only [T,mem_filter]
  tauto

def oneLaw (p : ℚ) (hp : 0 ≤ p) : StringLaw Unit :=
  ⟨fun _ => p,p,fun _ => hp,by simp⟩

theorem scalar_iff (hg : ∀ f, 0 ≤ g f) :
    ScalarQuote S c u g w ↔
      ∃ (B : Fin 11 → Type) (_ : ∀ i, Fintype (B i)), Nonempty (Quoted S c u g w B) := by
  constructor
  · rintro ⟨nn,bound⟩
    let code : Desc k q → Bucket q → Ticket → Fin 11 → Unit := fun _ _ _ _ => ()
    refine ⟨fun _ => Unit,fun _ => inferInstance,
      ⟨⟨fun i => oneLaw _ (nn i),fun _ => le_rfl,code,?_⟩⟩⟩
    intro z initial hi o
    have eq : splitDraw S.family c u code (pairOf (offsets k)) z (initial,o) =
        pairDraw S.family c u (initial,o) := by
      funext a r
      have same : ∀ t, code t a r = z := fun _ => Subsingleton.elim _ _
      simp only [splitDraw,pairDraw,same,true_and]
    refine ⟨allowance k q u g o * ∏ i, rowPrice k q u g w i,?_,le_rfl⟩
    rw [eq]
    exact (token_iff (mul_nonneg (allowancePos hg o)
      (prod_nonneg fun i _ => nn i))).mpr (bound initial hi o)
  · rintro ⟨B,fin,⟨d⟩⟩
    have fit (i : Fin 11) : ∑ t, (d.law i).weight t ≤ rowPrice k q u g w i :=
      (d.law i).bound.trans (d.fit i)
    have pos (i : Fin 11) : 0 ≤ ∑ t, (d.law i).weight t :=
      sum_nonneg fun t _ => (d.law i).pos t
    refine ⟨fun i => (pos i).trans (fit i),?_⟩
    intro initial hi o
    let x := (initial,o)
    let price := fun z : ∀ i, B i => allowance k q u g o * ∏ i, (d.law i).weight (z i)
    have h : normalized k (pairDraw S.family c u x) ≤ ∑ z, price z := by
      refine normalized_cover (g := fun z => splitDraw S.family c u d.code
        (pairOf (offsets k)) z x) (fun a r => (pairPartition S.family d.code x a r).le) ?_
      intro z _
      obtain ⟨_,recpt,le⟩ := d.price z initial hi o
      exact recpt.bound.trans le
    apply h.trans
    dsimp only [price]
    rw [← Finset.mul_sum,← Fintype.prod_sum]
    exact mul_le_mul_of_nonneg_left (prod_le_prod (fun i _ => pos i) (fun i _ => fit i))
      (allowancePos hg o)

#print axioms token_iff
#print axioms scalar_iff
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
