import Uniform2752LevelsPlan

/-! Statement and proofs; built by the lead before landing. Paths into the shape of `plan lw hlw i`.

Statement (`plan_handle`, in words): take the plan `plan lw hlw i` of the lower tree `ht i`, and a
path (a list of left/right steps) from the root of its shape. If the path ends at a node `t` of the
shape (`Shape.sub (plan lw hlw i).shape p = some t`), then
* `t` is the same node of `Trees.ht i`: `subT (Trees.ht i) p = some (toTrees t)`;
* `t` carries a certificate: `Cert i t n' x' u'` for some output width, scarcity and group count;
* for every replay of the root source, the node `t` is itself replayed: a `Run Ω t ys` exists
  (the sub-source, at the level of `Run`, which is all that `Source.replay` keeps);
* a leaf reached is a tip: the certificate gives output width `n`, scarcity `0`, groups `0`;
* (hypothesis `SubPlans`) there is a `Plan i n'` whose shape is `t`, equal to the whole plan at
  the empty path, and whose source is `Source.tip n pos` at a leaf.

Proved from main, no hypothesis: `sub_append`, `toTrees_sub`, `plan_sub_trees`, `cert_sub`,
`plan_sub_cert`, `run_sub`, `plan_sub_run`, `plan_leaf_path`.

Not constructible from main, kept as the one named hypothesis `SubPlans`: `Levels.Plan` stores only
`shape`, `scarcity`, `groups`, `cert` and `source`; `Source.combine` hides its two children (`J`,
`A`, `xs` are built from them but not recorded), so there is no projection from a plan's `source`
to the source of one join. `SubPlans` says that the plans from which the root was assembled are
available at every path of the shape (with the leaf clause on tips); it is the content of the
`let` chain of `plan0 / plan1 / plan2`, which `Pe` forgets. -/

namespace Uniform2752.PlanPaths
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open Alias29.Shortage (Ans)

/-- One step down a join: to the left child or to the right child. -/
inductive Dir where
  | left
  | right

/-- A path from the root of a shape. -/
abbrev Path : Type := List Uniform2752.PlanPaths.Dir

/-- The node of a `Reuse.Tree.Shape` reached by a path (`none` if the path leaves the tree). -/
def Shape.sub : Uniform2752.Reuse.Tree.Shape → Uniform2752.PlanPaths.Path →
    Option Uniform2752.Reuse.Tree.Shape
  | s, [] => some s
  | .leaf _, _ :: _ => none
  | .join _ _ _ a _, Uniform2752.PlanPaths.Dir.left :: p => Uniform2752.PlanPaths.Shape.sub a p
  | .join _ _ _ _ b, Uniform2752.PlanPaths.Dir.right :: p => Uniform2752.PlanPaths.Shape.sub b p

/-- The same on `Trees.Shape`. -/
def subT : Uniform2752.Trees.Shape → Uniform2752.PlanPaths.Path → Option Uniform2752.Trees.Shape
  | s, [] => some s
  | .leaf _, _ :: _ => none
  | .join _ _ _ a _, Uniform2752.PlanPaths.Dir.left :: p => Uniform2752.PlanPaths.subT a p
  | .join _ _ _ _ b, Uniform2752.PlanPaths.Dir.right :: p => Uniform2752.PlanPaths.subT b p

@[simp] theorem sub_nil (s : Uniform2752.Reuse.Tree.Shape) :
    Uniform2752.PlanPaths.Shape.sub s [] = some s := by
  cases s <;> simp [Uniform2752.PlanPaths.Shape.sub]

@[simp] theorem subT_nil (s : Uniform2752.Trees.Shape) :
    Uniform2752.PlanPaths.subT s [] = some s := by
  cases s <;> simp [Uniform2752.PlanPaths.subT]

theorem sub_append (s : Uniform2752.Reuse.Tree.Shape) (p q : Uniform2752.PlanPaths.Path) :
    Uniform2752.PlanPaths.Shape.sub s (p ++ q) =
      (Uniform2752.PlanPaths.Shape.sub s p).bind
        (fun t => Uniform2752.PlanPaths.Shape.sub t q) := by
  induction p generalizing s with
  | nil => simp
  | cons d p ih =>
    cases s with
    | leaf n => rfl
    | join m n t a b =>
      cases d
      · exact ih a
      · exact ih b

/-- `toTrees` commutes with taking the node at a path. -/
theorem toTrees_sub : ∀ (p : Uniform2752.PlanPaths.Path) (s : Uniform2752.Reuse.Tree.Shape),
    Uniform2752.PlanPaths.subT (Uniform2752.LevelsPlan.toTrees s) p =
      (Uniform2752.PlanPaths.Shape.sub s p).map Uniform2752.LevelsPlan.toTrees
  | [], s => by simp
  | _ :: _, .leaf _ => rfl
  | Uniform2752.PlanPaths.Dir.left :: p, .join _ _ _ a _ =>
    Uniform2752.PlanPaths.toTrees_sub p a
  | Uniform2752.PlanPaths.Dir.right :: p, .join _ _ _ _ b =>
    Uniform2752.PlanPaths.toTrees_sub p b

/-- A certificate of a shape gives a certificate of every node of it. -/
theorem cert_sub {i : Fin 3} : ∀ (p : Uniform2752.PlanPaths.Path)
    (s : Uniform2752.Reuse.Tree.Shape) (n x u : ℕ),
    Uniform2752.Reuse.Tree.Cert i s n x u → ∀ t : Uniform2752.Reuse.Tree.Shape,
    Uniform2752.PlanPaths.Shape.sub s p = some t → ∃ n' x' u' : ℕ,
      Uniform2752.Reuse.Tree.Cert i t n' x' u'
  | [], s, n, x, u, hc, t, ht => by
    have h : s = t := Option.some.inj ((Uniform2752.PlanPaths.sub_nil _).symm.trans ht)
    subst h
    exact ⟨n, x, u, hc⟩
  | _ :: _, .leaf _, _, _, _, _, t, ht =>
    absurd ht (by simp [Uniform2752.PlanPaths.Shape.sub])
  | Uniform2752.PlanPaths.Dir.left :: p, .join _ _ _ a _, _, _, _, hc, t, ht => by
    cases hc with
    | join l r st => exact Uniform2752.PlanPaths.cert_sub p a _ _ _ l t ht
  | Uniform2752.PlanPaths.Dir.right :: p, .join _ _ _ _ b, _, _, _, hc, t, ht => by
    cases hc with
    | join l r st => exact Uniform2752.PlanPaths.cert_sub p b _ _ _ r t ht

/-- A replay of a shape gives a replay of every node of it. -/
theorem run_sub {Ω : Type} : ∀ (p : Uniform2752.PlanPaths.Path)
    (s : Uniform2752.Reuse.Tree.Shape) {α : Type} (xs : Ω → List α),
    Uniform2752.Reuse.Tree.Run Ω s xs → ∀ t : Uniform2752.Reuse.Tree.Shape,
    Uniform2752.PlanPaths.Shape.sub s p = some t →
      ∃ (β : Type) (ys : Ω → List β), Uniform2752.Reuse.Tree.Run Ω t ys
  | [], s, α, xs, h, t, ht => by
    have e : s = t := Option.some.inj ((Uniform2752.PlanPaths.sub_nil _).symm.trans ht)
    subst e
    exact ⟨α, xs, h⟩
  | _ :: _, .leaf _, _, _, _, t, ht =>
    absurd ht (by simp [Uniform2752.PlanPaths.Shape.sub])
  | Uniform2752.PlanPaths.Dir.left :: p, .join _ _ _ a _, _, _, h, t, ht => by
    cases h with
    | join j width w left right out hout =>
      exact Uniform2752.PlanPaths.run_sub p a _ left t ht
  | Uniform2752.PlanPaths.Dir.right :: p, .join _ _ _ _ b, _, _, h, t, ht => by
    cases h with
    | join j width w left right out hout =>
      exact Uniform2752.PlanPaths.run_sub p b _ right t ht

/-- The node of `Trees.ht i` at a path is the image of the node of the plan's shape. -/
theorem plan_sub_trees (lw : Fin 3 → ℕ) (hlw : ∀ j, lw j = 119 ∨ lw j = 120) (i : Fin 3)
    (p : Uniform2752.PlanPaths.Path) :
    Uniform2752.PlanPaths.subT (Uniform2752.Trees.ht i) p =
      (Uniform2752.PlanPaths.Shape.sub (Uniform2752.LevelsPlan.plan lw hlw i).shape p).map
        Uniform2752.LevelsPlan.toTrees := by
  rw [← Uniform2752.LevelsPlan.plan_shape lw hlw i]
  exact Uniform2752.PlanPaths.toTrees_sub p _

/-- Every node of the plan's shape has a certificate. -/
theorem plan_sub_cert (lw : Fin 3 → ℕ) (hlw : ∀ j, lw j = 119 ∨ lw j = 120) (i : Fin 3)
    (p : Uniform2752.PlanPaths.Path) (t : Uniform2752.Reuse.Tree.Shape)
    (ht : Uniform2752.PlanPaths.Shape.sub (Uniform2752.LevelsPlan.plan lw hlw i).shape p =
      some t) :
    ∃ n' x' u' : ℕ, Uniform2752.Reuse.Tree.Cert i t n' x' u' :=
  Uniform2752.PlanPaths.cert_sub p _ _ _ _ (Uniform2752.LevelsPlan.plan lw hlw i).cert t ht

/-- Every node of the plan's shape is replayed by every replay of the root source. -/
theorem plan_sub_run (lw : Fin 3 → ℕ) (hlw : ∀ j, lw j = 119 ∨ lw j = 120) (i : Fin 3)
    (p : Uniform2752.PlanPaths.Path) (t : Uniform2752.Reuse.Tree.Shape)
    (ht : Uniform2752.PlanPaths.Shape.sub (Uniform2752.LevelsPlan.plan lw hlw i).shape p =
      some t)
    {Ω E : Type} [Fintype E] [Nonempty E]
    (e : Ω ≃ E × (((Uniform2752.LevelsPlan.plan lw hlw i).source).J → Ans)) :
    ∃ (β : Type) (ys : Ω → List β), Uniform2752.Reuse.Tree.Run Ω t ys :=
  Uniform2752.PlanPaths.run_sub p _ _
    ((Uniform2752.LevelsPlan.plan lw hlw i).source.replay e) t ht

/-- A leaf reached by a path is a tip: output width `n`, scarcity `0`, groups `0`. -/
theorem plan_leaf_path (lw : Fin 3 → ℕ) (hlw : ∀ j, lw j = 119 ∨ lw j = 120) (i : Fin 3)
    (p : Uniform2752.PlanPaths.Path) (n : ℕ)
    (ht : Uniform2752.PlanPaths.Shape.sub (Uniform2752.LevelsPlan.plan lw hlw i).shape p =
      some (Uniform2752.Reuse.Tree.Shape.leaf n)) :
    Uniform2752.Reuse.Tree.Cert i (Uniform2752.Reuse.Tree.Shape.leaf n) n 0 0 := by
  obtain ⟨n', x', u', hc⟩ := Uniform2752.PlanPaths.plan_sub_cert lw hlw i p _ ht
  cases hc
  exact Uniform2752.Reuse.Tree.Cert.leaf n

/-- THE MISSING PIECE, as a hypothesis. `Levels.Plan` keeps only the root `shape`, `scarcity`,
`groups`, `cert`, `source`; `Source.combine` hides its two children, so main has no projection
from `Plan.source` to the source of one join. `SubPlans lw hlw i` says that for every node `t`
of the shape of `plan lw hlw i` there is a plan `q` of shape `t` (the plan from which that node
was assembled), that at the empty path it is the plan itself, and that at a leaf its source is
`Source.tip n pos`. It is what `plan0 / plan1 / plan2` do by their `let` chain and `Pe` forgets;
with it, `Source.address` of a leaf join is `tip_address_injective` of `AddressMap`. -/
def SubPlans (lw : Fin 3 → ℕ) (hlw : ∀ j, lw j = 119 ∨ lw j = 120) (i : Fin 3) : Prop :=
  ∀ (p : Uniform2752.PlanPaths.Path) (t : Uniform2752.Reuse.Tree.Shape),
    Uniform2752.PlanPaths.Shape.sub (Uniform2752.LevelsPlan.plan lw hlw i).shape p = some t →
    ∃ (n' : ℕ) (q : Uniform2752.Reuse.Tree.Levels.Plan i n'), q.shape = t ∧
      (p = [] → HEq q (Uniform2752.LevelsPlan.plan lw hlw i)) ∧
      (∀ (n : ℕ), t = Uniform2752.Reuse.Tree.Shape.leaf n →
        ∃ pos : 0 < n, HEq q.source (Uniform2752.Reuse.Tree.Source.tip n pos))

/-- THE HANDLE ON A NODE. For a valid path `p` of `plan lw hlw i` ending at the node `t`:
`t` is the node of `Trees.ht i` at `p` (through `toTrees`), it has a certificate, every replay of
the root source replays it, and (given `SubPlans`) it is the shape of a plan, the whole plan at
the root, with a tip source at every leaf. -/
theorem plan_handle (lw : Fin 3 → ℕ) (hlw : ∀ j, lw j = 119 ∨ lw j = 120) (i : Fin 3)
    (hsub : Uniform2752.PlanPaths.SubPlans lw hlw i)
    (p : Uniform2752.PlanPaths.Path) (t : Uniform2752.Reuse.Tree.Shape)
    (ht : Uniform2752.PlanPaths.Shape.sub (Uniform2752.LevelsPlan.plan lw hlw i).shape p =
      some t) :
    Uniform2752.PlanPaths.subT (Uniform2752.Trees.ht i) p =
        some (Uniform2752.LevelsPlan.toTrees t) ∧
      (∃ n' x' u' : ℕ, Uniform2752.Reuse.Tree.Cert i t n' x' u') ∧
      (∀ {Ω E : Type} [Fintype E] [Nonempty E]
        (e : Ω ≃ E × (((Uniform2752.LevelsPlan.plan lw hlw i).source).J → Ans)),
        ∃ (β : Type) (ys : Ω → List β), Uniform2752.Reuse.Tree.Run Ω t ys) ∧
      (∃ (n' : ℕ) (q : Uniform2752.Reuse.Tree.Levels.Plan i n'), q.shape = t) := by
  refine ⟨?_, Uniform2752.PlanPaths.plan_sub_cert lw hlw i p t ht, ?_, ?_⟩
  · rw [Uniform2752.PlanPaths.plan_sub_trees lw hlw i p, ht]
    rfl
  · intro Ω E _ _ e
    exact Uniform2752.PlanPaths.plan_sub_run lw hlw i p t ht e
  · obtain ⟨n', q, hq, _, _⟩ := hsub p t ht
    exact ⟨n', q, hq⟩

#print axioms Uniform2752.PlanPaths.sub_append
#print axioms Uniform2752.PlanPaths.toTrees_sub
#print axioms Uniform2752.PlanPaths.cert_sub
#print axioms Uniform2752.PlanPaths.run_sub
#print axioms Uniform2752.PlanPaths.plan_sub_trees
#print axioms Uniform2752.PlanPaths.plan_sub_cert
#print axioms Uniform2752.PlanPaths.plan_sub_run
#print axioms Uniform2752.PlanPaths.plan_leaf_path
#print axioms Uniform2752.PlanPaths.plan_handle

end

end Uniform2752.PlanPaths
