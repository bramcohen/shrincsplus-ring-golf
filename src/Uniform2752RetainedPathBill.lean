import Uniform2752RetainedOwners

/-! RetainedContact2752 §9. A free or compulsory slot changes at
most one block of a fixed timeline. Expand that block by name and
bound both components along the same route. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Physical.Data
open Finset FirstCover
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {q : ℕ} (p : Data q)

def entry (k : Fin 3) (j : ℕ) (t : p.Timeline) (c : Change) (z : Fin 11) :=
  ∑ x, p.blockCost k j t (fun _ _ => false) c z x

def update (k : Fin 3) (j : ℕ) (t : p.Timeline) (z : Fin 11) :=
  (∑ a, p.initial.free j (Front.slot z a) * p.entry k j t (.free (Front.slot z a)) z) +
  (∑ a, p.initial.force j (Front.slot z a) * p.entry k j t (.forced (Front.slot z a)) z)

def IsLocal (k : Fin 3) (j : ℕ) (t : p.Timeline) : Prop :=
  ∀ z a i, i ≠ z →
    p.entry k j t (.free (Front.slot z a)) i = p.entry k j t .normal i ∧
    p.entry k j t (.forced (Front.slot z a)) i = p.entry k j t .normal i

theorem blocks (k : Fin 3) (j : ℕ) (t : p.Timeline) (locality : p.IsLocal k j t) :
    mixture p.initial j (p.price k j t 0) =
      (p.initial.normal * ∏ z, p.entry k j t .normal z +
        altered univ (p.entry k j t .normal) (p.update k j t)) * p.factor k t 0 := by
  let w := p.entry k j t .normal
  have replace (c : Change) (z : Fin 11) (h : ∀ i, i ≠ z → p.entry k j t c i = w i) :
      p.price k j t 0 c =
        p.entry k j t c z * (∏ i ∈ univ.erase z, w i) * p.factor k t 0 := by
    change (∏ i, p.entry k j t c i) * _ = _
    rw [← mul_prod_erase _ _ (mem_univ z)]
    exact congrArg (fun r => p.entry k j t c z * r * p.factor k t 0)
      (prod_congr rfl fun i hi => h i (mem_erase.mp hi).1)
  have free (z a) := replace (.free (Front.slot z a)) z (fun i hi => (locality z a i hi).1)
  have force (z a) := replace (.forced (Front.slot z a)) z (fun i hi => (locality z a i hi).2)
  rw [mixture,add_assoc,add_mul]
  refine congrArg₂ (· + ·) (mul_assoc _ _ _).symm ?_
  simp only [Front.total,free,force,altered,update,add_mul,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun z _ => sum_congr rfl fun a _ => ?_
  dsimp only [w]
  ring

variable {S A : Type}

/-- A check on a *single* route. Keep the terminal test separate
and consume each block exactly once. -/
inductive Tracks (w : PairVec S) (x y : Fin 11 → ℚ) (g : ℚ) :
    Finset (Fin 11) → (ts : List (Paths.Step S A)) → S → Paths.Route ts → Prop
  | done (i : S) (r : Paths.Route ([] : List (Paths.Step S A)))
      (plain : g ≤ w.1 i) (empty : 0 ≤ w.2 i) : Tracks w x y g ∅ [] i r
  | more (z : Fin 11) (s : Finset (Fin 11)) (fresh : z ∉ s)
      (t : Paths.Step S A) (ts : List (Paths.Step S A)) (i : S) (r : Paths.Route (t::ts))
      (plain : x z ≤ t.x i (r 0).1 (r 0).2) (changed : y z ≤ t.y i (r 0).1 (r 0).2)
      (tail : Tracks w x y g s ts (r 0).1 (fun j => r j.succ)) :
      Tracks w x y g (insert z s) (t::ts) i r

theorem Tracks.bound {w : PairVec S} {x y : Fin 11 → ℚ} {g : ℚ}
    {s : Finset (Fin 11)} {ts : List (Paths.Step S A)} {i : S} {r : Paths.Route ts}
    (h : Tracks w x y g s ts i r) (hx : ∀ z, 0 ≤ x z) (hy : ∀ z, 0 ≤ y z) (hg : 0 ≤ g) :
    (∏ z ∈ s, x z)*g ≤ (Paths.amount w ts i r).1 ∧
      altered s x y * g ≤ (Paths.amount w ts i r).2 := by
  induction h with
  | done i r a b => simpa [Paths.amount,altered] using And.intro a b
  | more z s fresh t ts i r a b _ ih =>
    have l : 0 ≤ (∏ z ∈ s, x z)*g := mul_nonneg (prod_nonneg fun j _ => hx j) hg
    have u : 0 ≤ altered s x y * g := mul_nonneg
      (sum_nonneg fun j _ => mul_nonneg (hy j) (prod_nonneg fun k _ => hx k)) hg
    rw [prod_insert fresh,altered_insert s x y z fresh,Paths.amount,
      add_mul,mul_assoc,mul_assoc,mul_assoc,add_comm (y z * _)]
    exact ⟨mul_le_mul a ih.1 l (t.x0 _ _ _),
      add_le_add (mul_le_mul a ih.2 u (t.x0 _ _ _)) (mul_le_mul b ih.1 l (t.y0 _ _ _))⟩

namespace Positions

variable {p : Data q} [Fintype p.Shift] {k : Fin 3} {t : p.Timeline}
    {j : ℕ} {b : Bool}

theorem path_price (u : Positions p k j b t) (locality : p.IsLocal k j t)
    (nn : ∀ c z, 0 ≤ p.entry k j t c z)
    (v w : PairVec S) (hv : 0 ≤ v)
    (ts : List (Paths.Step S A)) (r : Paths.Full ts)
    (start : (q.choose (p.incoming t) : ℚ) * p.factor k t 0 ≤ v.1 r.1)
    (normal : v.1 r.1 * p.initial.normal ≤ v.2 r.1)
    (tr : Tracks w (p.entry k j t .normal) (p.update k j t)
      (p.guard t u.h u.count) univ ts r.1 r.2) :
    u.charge ≤ Paths.cost v w ts r := by
  have upd (z : Fin 11) : 0 ≤ p.update k j t z := add_nonneg
    (sum_nonneg fun a _ => mul_nonneg (p.initial.free0 j _) (nn _ _))
    (sum_nonneg fun a _ => mul_nonneg (p.initial.force0 j _) (nn _ _))
  have g : 0 ≤ p.guard t u.h u.count := by
    unfold guard
    apply le_min (by norm_num)
    apply sum_nonneg
    intro n _
    unfold denom rate
    positivity
  have bound := tr.bound (nn .normal) upd g
  have l : 0 ≤ (∏ z, p.entry k j t .normal z) * p.guard t u.h u.count :=
    mul_nonneg (prod_nonneg fun _ _ => nn _ _) g
  have h : 0 ≤ altered univ (p.entry k j t .normal) (p.update k j t) *
      p.guard t u.h u.count :=
    mul_nonneg (sum_nonneg fun z _ => mul_nonneg (upd z) (prod_nonneg fun _ _ => nn _ _)) g
  have a := mul_le_mul start bound.2 h (hv.1 r.1)
  have k0 := (mul_le_mul_of_nonneg_right start p.initial.normal0).trans normal
  have c := mul_le_mul k0 bound.1 l (hv.2 r.1)
  unfold charge
  rw [p.blocks k j t locality]
  refine le_trans (le_of_eq ?_) (add_le_add a c)
  ring

end Positions

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Physical.Data
