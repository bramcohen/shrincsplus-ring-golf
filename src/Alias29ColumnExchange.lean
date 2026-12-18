import Alias29ColumnSecurity
namespace Short2755.Primary.RootGame.Alias29.External.Experiment
open ShrincsGolfCandidate.CodeW
open _root_.Alias29.Shortage (Ans)
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option exponentiation.threshold 10000

/-- Sites may be chosen from the original table provided those choices are
unchanged under all replacements of the selected entries. -/
structure Placement (D J : Type) where
  pick : (D → Ans) → J ↪ D
  fixed : ∀ x y, (∀ d, (∀ j, pick x j ≠ d) → y d = x d) → pick y = pick x

namespace Placement
variable {D J : Type} (p : Placement D J)

def install (x : D → Ans) (v : J → Ans) (d : D) :=
  @dite Ans (∃ i, p.pick x i = d) (Classical.propDecidable _) (fun h => v h.choose) (fun _ => x d)

theorem fresh (x : D → Ans) (v : J → Ans) (i : J) :
    p.install x v (p.pick x i) = v i := by
  have e : ∃ j, p.pick x j = p.pick x i := ⟨i,rfl⟩
  rw [install,dif_pos e,(p.pick x).injective e.choose_spec]

theorem same (x : D → Ans) (v : J → Ans) : p.pick (p.install x v) = p.pick x := by
  apply p.fixed
  intro d h
  exact dif_neg (not_exists.mpr h)

def exchange (z : (D → Ans) × (J → Ans)) :=
  (p.install z.1 z.2,fun i => z.1 (p.pick z.1 i))

theorem involutive : Function.Involutive p.exchange := by
  rintro ⟨x,v⟩
  apply Prod.ext
  · funext d
    change p.install (p.install x v) (fun i => x (p.pick x i)) d = x d
    rcases Classical.em (∃ j, p.pick x j = d) with e|e
    · obtain ⟨i,rfl⟩ := e
      have t := p.fresh (p.install x v) (fun i => x (p.pick x i)) i
      rw [p.same] at t
      exact t
    · have n : ¬∃ j, p.pick (p.install x v) j = d := by rw [p.same];exact e
      rw [install,dif_neg n,install,dif_neg e]
  · funext i
    change p.install x v (p.pick (p.install x v) i) = v i
    rw [p.same,p.fresh]

theorem refresh [Fintype D] [Fintype J] [DecidableEq D] [DecidableEq J] (f : (D → Ans) → ℚ) :
    umean (D → Ans) f = umean (D → Ans) fun x =>
      umean (J → Ans) fun v => f (p.install x v) := by
  let e : Equiv.Perm ((D → Ans) × (J → Ans)) :=
    ⟨p.exchange,p.exchange,p.involutive,p.involutive⟩
  rw [←umean_prod_fst (B:=J → Ans) f,←umean_equiv e (fun x => f x.1),umean_prod]
  rfl

theorem pair [Fintype D] [DecidableEq D] (l : Placement D Sites) (r : Placement D Unit)
    (f : (D → Ans) → ℚ) :
    umean (D → Ans) f = umean (D → Ans) fun x =>
      umean (Sites → Ans) fun v => umean Ans fun y => f (r.install (l.install x v) (fun _ => y)) := by
  rw [r.refresh,l.refresh]
  apply umean_congr
  intro x
  apply umean_congr
  intro v
  let e : Ans ≃ (Unit → Ans) := ⟨fun y _ => y,fun g => g (),fun _ => rfl,fun _ => rfl⟩
  exact (umean_equiv e (fun g => f (r.install (l.install x v) g))).symm
#print axioms pair
end Placement
end
end Short2755.Primary.RootGame.Alias29.External.Experiment
