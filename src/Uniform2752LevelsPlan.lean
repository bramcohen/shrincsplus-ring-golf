import Uniform2752Levels
import Uniform2752Trees
import Uniform2752FullJoinFacts

/-! Built in isolation before landing. STEP 1: a `Levels.Plan` for each lower tree `ht i`.

Statements (the theorems are after the construction):

* `plan lw hlw i : Uniform2752.Reuse.Tree.Levels.Plan i ((JoinTails.widths i).get 0)`;
  `lw`/`hlw` are the limb-width parameter of `Levels.merge/full/level` (main fixes no value; it
  only changes `Plan.source`, not the shape, the counts or the certificate).
* `plan_widths`: the shape of the plan, read back as a `Uniform2752.Trees.Shape` (`toTrees`), is
  `Trees.ht i` (all moduli, child widths and caps), and its output is `widths i 0`.
* `plan_joins`: the list of full joins of the plan (`fullsP`, the mirror of `FullFacts.fulls`)
  is `FullFacts.fulls (ht i)`, of length `groupCount i - charges i`.
* `plan_leaf_flags`: the bottom flags agree, and the facts of `FullFacts` hold for the plan
  (`fulls_n_le`, `fulls_bottom`, `fulls_bottom_ht2`, `fulls_ht1`).
* `plan_counts`: `Plan.scarcity = charges i`, `Plan.groups = groupCount i`.

Method: `Pe i n s` is a plan together with the equations (shape, scarcity, groups) against the
`Trees` shape `s`; `tipE / fullE / level2E` lift `Levels.tip / full / level` with those equations
proved once, and `plan0/1/2` repeat the `let` structure of `Trees.ht0/1/2`, so the equations
come from types. No tree is evaluated. -/

namespace Uniform2752.LevelsPlan
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

/-- Read a `Reuse.Tree.Shape` as a `Trees.Shape` (same constructors). -/
def toTrees : Uniform2752.Reuse.Tree.Shape → Uniform2752.Trees.Shape
  | .leaf n => .leaf n
  | .join m n t a b => .join m n t (toTrees a) (toTrees b)

/-- Mirror of `FullFacts.Shape.isLeaf`. -/
def isLeafP : Uniform2752.Reuse.Tree.Shape → Bool
  | .leaf _ => true
  | .join _ _ _ _ _ => false

/-- Mirror of `FullFacts.fulls` on the shape of a plan. -/
def fullsP : Uniform2752.Reuse.Tree.Shape → List (Bool × ℕ × ℕ)
  | .leaf _ => []
  | .join m n t a b =>
    (if m = 1 then [(isLeafP a && isLeafP b, n, t)] else []) ++ fullsP a ++ fullsP b

/-- A plan together with its equations against the shape `s` of `Trees`. -/
abbrev Pe (i : Fin 3) (n : ℕ) (s : Uniform2752.Trees.Shape) :=
  {p : Uniform2752.Reuse.Tree.Levels.Plan i n //
    toTrees p.shape = s ∧ p.scarcity = Uniform2752.Trees.Shape.scarcity s ∧
      p.groups = Uniform2752.Trees.Shape.groups s}

/-- The certificate fixes the output width of the shape. -/
theorem out_of_cert {i : Fin 3} {s : Uniform2752.Reuse.Tree.Shape} {n x u : ℕ}
    (c : Uniform2752.Reuse.Tree.Cert i s n x u) :
    Uniform2752.Trees.Shape.out (toTrees s) = n := by
  cases c <;> rfl

theorem out_pe {i : Fin 3} {n : ℕ} {s : Uniform2752.Trees.Shape} (p : Pe i n s) :
    Uniform2752.Trees.Shape.out s = n := by
  have h := out_of_cert p.1.cert
  rwa [p.2.1] at h

/-- A leaf. -/
def tipE (i : Fin 3) (n : ℕ) (pos : 0 < n := by decide) : Pe i n (.leaf n) :=
  ⟨Uniform2752.Reuse.Tree.Levels.tip i n pos, rfl, rfl, rfl⟩

/-- A full join of a plan with itself (`Trees.full`). -/
def fullE (lw : Fin 3 → ℕ) (hlw : ∀ j, lw j = 119 ∨ lw j = 120) {i : Fin 3} {n : ℕ}
    {s : Uniform2752.Trees.Shape} (p : Pe i n s) (t : ℕ)
    (cap : n ≤ 10988 := by decide) (fits : t ≤ n * n := by decide) :
    Pe i t (Uniform2752.Trees.full s t) :=
  ⟨Uniform2752.Reuse.Tree.Levels.full lw hlw p.1 t cap fits, by
    show Uniform2752.Trees.Shape.join 1 n t (toTrees p.1.shape) (toTrees p.1.shape) =
      Uniform2752.Trees.full s t
    rw [p.2.1]
    unfold Uniform2752.Trees.full
    rw [out_pe p], by
    show p.1.scarcity + p.1.scarcity + 0 =
      Uniform2752.Trees.Shape.scarcity (Uniform2752.Trees.full s t)
    have h := p.2.2.1
    simp [Uniform2752.Trees.full, Uniform2752.Trees.Shape.scarcity, h], by
    show p.1.groups + p.1.groups + 1 =
      Uniform2752.Trees.Shape.groups (Uniform2752.Trees.full s t)
    have h := p.2.2.2
    simp [Uniform2752.Trees.full, Uniform2752.Trees.Shape.groups, h]⟩

/-- A charged join of `p` and `q` at depth `d` (`Trees.level`; `q := p` for the default). -/
def level2E (lw : Fin 3 → ℕ) (hlw : ∀ j, lw j = 119 ∨ lw j = 120) {i : Fin 3} {n : ℕ}
    {s s' : Uniform2752.Trees.Shape} (p : Pe i n s) (q : Pe i n s') (d : Fin 8) (m t : ℕ)
    (hm : 0 < m := by decide) (cap : n ≤ 10988 := by decide) (hm1 : m ≠ 1 := by decide)
    (hmd : m = (Uniform2752.JoinTails.moduli i).get d := by decide)
    (hnd : n = (Uniform2752.JoinTails.widths i).get d.succ := by decide)
    (htd : t = (Uniform2752.JoinTails.widths i).get d.castSucc := by decide) :
    Pe i t (Uniform2752.Trees.level s m t s') :=
  ⟨Uniform2752.Reuse.Tree.Levels.level lw hlw p.1 d m t q.1 hm cap hmd hnd htd, by
    show Uniform2752.Trees.Shape.join m n t (toTrees p.1.shape) (toTrees q.1.shape) =
      Uniform2752.Trees.level s m t s'
    rw [p.2.1, q.2.1]
    unfold Uniform2752.Trees.level
    rw [out_pe p], by
    show p.1.scarcity + q.1.scarcity + 1 =
      Uniform2752.Trees.Shape.scarcity (Uniform2752.Trees.level s m t s')
    have h := p.2.2.1
    have h' := q.2.2.1
    simp [Uniform2752.Trees.level, Uniform2752.Trees.Shape.scarcity, h, h', hm1], by
    show p.1.groups + q.1.groups + 1 =
      Uniform2752.Trees.Shape.groups (Uniform2752.Trees.level s m t s')
    have h := p.2.2.2
    have h' := q.2.2.2
    simp [Uniform2752.Trees.level, Uniform2752.Trees.Shape.groups, h, h']⟩

/-- `Trees.ht0`, mirrored let by let. Depth of each level: `7 .. 0` from the bottom. -/
def plan0 (lw : Fin 3 → ℕ) (hlw : ∀ j, lw j = 119 ∨ lw j = 120) :
    Pe (0 : Fin 3) 898520 Uniform2752.Trees.ht0 :=
  let a := fullE lw hlw (tipE (0 : Fin 3) 8) 64
  let b := level2E lw hlw a a 7 16 74
  let c := level2E lw hlw b b 6 16 129
  let d := level2E lw hlw c c 5 32 293
  let e := level2E lw hlw d d 4 128 448
  let f := level2E lw hlw e e 3 128 1214
  let g := level2E lw hlw f f 2 512 2430
  let h := level2E lw hlw g g 1 512 10611
  level2E lw hlw h h 0 124 898520

/-- `Trees.ht2`. -/
def plan2 (lw : Fin 3 → ℕ) (hlw : ∀ j, lw j = 119 ∨ lw j = 120) :
    Pe (2 : Fin 3) 1328199 Uniform2752.Trees.ht2 :=
  let a := fullE lw hlw (tipE (2 : Fin 3) 8) 64
  let b := level2E lw hlw a a 7 8 105
  let c := level2E lw hlw b b 6 32 135
  let d := level2E lw hlw c c 5 32 293
  let e := level2E lw hlw d d 4 120 458
  let f := level2E lw hlw e e 3 128 1237
  let g := level2E lw hlw f f 2 512 2482
  let h := level2E lw hlw g g 1 512 10988
  level2E lw hlw h h 0 90 1328199

/-- The three-level chain `next` of `Trees.ht1` (depths `6, 5, 4`). -/
def next1 (lw : Fin 3 → ℕ) (hlw : ∀ j, lw j = 119 ∨ lw j = 120) {s : Uniform2752.Trees.Shape}
    (p : Pe (1 : Fin 3) 81 s) :
    Pe (1 : Fin 3) 627
      (Uniform2752.Trees.level (Uniform2752.Trees.level
        (Uniform2752.Trees.level s 17 140) 32 344) 131 627) :=
  let x := level2E lw hlw p p 6 17 140
  let y := level2E lw hlw x x 5 32 344
  level2E lw hlw y y 4 131 627

/-- `Trees.ht1`, with the short branch `short`. -/
def plan1 (lw : Fin 3 → ℕ) (hlw : ∀ j, lw j = 119 ∨ lw j = 120) :
    Pe (1 : Fin 3) 1090041 Uniform2752.Trees.ht1 :=
  let base := fullE lw hlw (tipE (1 : Fin 3) 3) 9
  let a := fullE lw hlw base 69
  let b := level2E lw hlw a a 7 16 81
  let c := next1 lw hlw b
  let short := next1 lw hlw (fullE lw hlw base 81)
  let d := level2E lw hlw c c 3 256 1185
  let e := level2E lw hlw d d 2 512 2283
  let f := level2E lw hlw e e 1 512 9270
  let g := level2E lw hlw c short 3 256 1185
  let h := level2E lw hlw d g 2 512 2283
  level2E lw hlw f (level2E lw hlw e h 1 512 9270) 0 78 1090041

theorem width0 : (Uniform2752.JoinTails.widths 0).get 0 = 898520 := by decide
theorem width1 : (Uniform2752.JoinTails.widths 1).get 0 = 1090041 := by decide
theorem width2 : (Uniform2752.JoinTails.widths 2).get 0 = 1328199 := by decide

def planE (lw : Fin 3 → ℕ) (hlw : ∀ j, lw j = 119 ∨ lw j = 120) :
    (i : Fin 3) → Pe i ((Uniform2752.JoinTails.widths i).get 0) (Uniform2752.Trees.ht i)
  | 0 => by first | exact plan0 lw hlw | (rw [width0]; exact plan0 lw hlw)
  | 1 => by first | exact plan1 lw hlw | (rw [width1]; exact plan1 lw hlw)
  | 2 => by first | exact plan2 lw hlw | (rw [width2]; exact plan2 lw hlw)

/-- THE PLAN of the lower tree `ht i`. -/
def plan (lw : Fin 3 → ℕ) (hlw : ∀ j, lw j = 119 ∨ lw j = 120) (i : Fin 3) :
    Uniform2752.Reuse.Tree.Levels.Plan i ((Uniform2752.JoinTails.widths i).get 0) :=
  (planE lw hlw i).1

theorem plan_shape (lw : Fin 3 → ℕ) (hlw : ∀ j, lw j = 119 ∨ lw j = 120) (i : Fin 3) :
    toTrees (plan lw hlw i).shape = Uniform2752.Trees.ht i :=
  (planE lw hlw i).2.1

/-- Widths: the shape of the plan is `Trees.ht i` (moduli, child widths, caps), output `widths i 0`. -/
theorem plan_widths (lw : Fin 3 → ℕ) (hlw : ∀ j, lw j = 119 ∨ lw j = 120) (i : Fin 3) :
    toTrees (plan lw hlw i).shape = Uniform2752.Trees.ht i ∧
      Uniform2752.Trees.Shape.out (toTrees (plan lw hlw i).shape) =
        (Uniform2752.JoinTails.widths i).get 0 :=
  ⟨plan_shape lw hlw i, by rw [plan_shape]; exact Uniform2752.Trees.out_ht i⟩

/-- The counts of the plan. -/
theorem plan_counts (lw : Fin 3 → ℕ) (hlw : ∀ j, lw j = 119 ∨ lw j = 120) (i : Fin 3) :
    (plan lw hlw i).scarcity = Uniform2752.Trees.charges i ∧
      (plan lw hlw i).groups = Uniform2752.Trees.groupCount i := by
  have h := (planE lw hlw i).2.2
  have c := Uniform2752.Trees.counts i
  exact ⟨h.1.trans c.1, h.2.trans c.2⟩

theorem fullsP_eq (s : Uniform2752.Reuse.Tree.Shape) :
    fullsP s = Uniform2752.LowClash.FullFacts.fulls (toTrees s) := by
  have hl : ∀ a : Uniform2752.Reuse.Tree.Shape,
      isLeafP a = Uniform2752.LowClash.FullFacts.Shape.isLeaf (toTrees a) := by
    intro a
    cases a <;> rfl
  induction s with
  | leaf n => rfl
  | join m n t a b iha ihb =>
    simp only [fullsP, toTrees, Uniform2752.LowClash.FullFacts.fulls, hl, iha, ihb]

/-- Joins: the full joins `(bottom, child width, output width)` of the plan are those of `ht i`. -/
theorem plan_joins (lw : Fin 3 → ℕ) (hlw : ∀ j, lw j = 119 ∨ lw j = 120) (i : Fin 3) :
    fullsP (plan lw hlw i).shape =
        Uniform2752.LowClash.FullFacts.fulls (Uniform2752.Trees.ht i) ∧
      (fullsP (plan lw hlw i).shape).length =
        Uniform2752.Trees.groupCount i - Uniform2752.Trees.charges i := by
  have e : fullsP (plan lw hlw i).shape =
      Uniform2752.LowClash.FullFacts.fulls (Uniform2752.Trees.ht i) := by
    rw [fullsP_eq, plan_shape]
  exact ⟨e, by rw [e]; exact Uniform2752.LowClash.FullFacts.fulls_length i⟩

/-- Leaf flags: the bottom flags agree with `ht i`, and `n ≤ 9` for every full join. -/
theorem plan_leaf_flags (lw : Fin 3 → ℕ) (hlw : ∀ j, lw j = 119 ∨ lw j = 120) (i : Fin 3) :
    (fullsP (plan lw hlw i).shape).map (fun x => x.1) =
        (Uniform2752.LowClash.FullFacts.fulls (Uniform2752.Trees.ht i)).map (fun x => x.1) ∧
      ∀ x ∈ fullsP (plan lw hlw i).shape, x.2.1 ≤ 9 := by
  have e := (plan_joins lw hlw i).1
  refine ⟨by rw [e], ?_⟩
  intro x hx
  rw [e] at hx
  exact Uniform2752.LowClash.FullFacts.fulls_n_le i x hx

theorem plan_leaf_flags_0 (lw : Fin 3 → ℕ) (hlw : ∀ j, lw j = 119 ∨ lw j = 120) :
    ∀ x ∈ fullsP (plan lw hlw 0).shape, x.1 = true ∧ x.2.1 = 8 := by
  intro x hx
  rw [(plan_joins lw hlw 0).1] at hx
  exact Uniform2752.LowClash.FullFacts.fulls_bottom x hx

theorem plan_leaf_flags_1 (lw : Fin 3 → ℕ) (hlw : ∀ j, lw j = 119 ∨ lw j = 120) :
    ∀ x ∈ fullsP (plan lw hlw 1).shape,
      (x.1 = true ∧ x.2.1 = 3) ∨ (x.1 = false ∧ x.2.1 = 9) := by
  intro x hx
  rw [(plan_joins lw hlw 1).1] at hx
  exact Uniform2752.LowClash.FullFacts.fulls_ht1 x hx

theorem plan_leaf_flags_2 (lw : Fin 3 → ℕ) (hlw : ∀ j, lw j = 119 ∨ lw j = 120) :
    ∀ x ∈ fullsP (plan lw hlw 2).shape, x.1 = true ∧ x.2.1 = 8 := by
  intro x hx
  rw [(plan_joins lw hlw 2).1] at hx
  exact Uniform2752.LowClash.FullFacts.fulls_bottom_ht2 x hx

/-- Every charged join of the plan is one of the eight certificates of its tree. -/
theorem plan_levels_certified (lw : Fin 3 → ℕ) (hlw : ∀ j, lw j = 119 ∨ lw j = 120)
    (i : Fin 3) : ∀ x ∈ (toTrees (plan lw hlw i).shape).levels, ∃ d : Fin 8,
    x = ((Uniform2752.JoinTails.moduli i).get d, (Uniform2752.JoinTails.widths i).get d.succ,
      (Uniform2752.JoinTails.widths i).get d.castSucc) := by
  intro x hx
  rw [plan_shape] at hx
  exact Uniform2752.Trees.levels_certified i x hx

#print axioms Uniform2752.LevelsPlan.out_of_cert
#print axioms Uniform2752.LevelsPlan.fullE
#print axioms Uniform2752.LevelsPlan.level2E
#print axioms Uniform2752.LevelsPlan.plan0
#print axioms Uniform2752.LevelsPlan.plan1
#print axioms Uniform2752.LevelsPlan.plan2
#print axioms Uniform2752.LevelsPlan.plan
#print axioms Uniform2752.LevelsPlan.plan_widths
#print axioms Uniform2752.LevelsPlan.plan_counts
#print axioms Uniform2752.LevelsPlan.plan_joins
#print axioms Uniform2752.LevelsPlan.plan_leaf_flags
#print axioms Uniform2752.LevelsPlan.plan_levels_certified

end

end Uniform2752.LevelsPlan
