import Uniform2754HighSourceOrderedEventOrdEarlyTrace

/-! Inject the active subtrees into the occurrence bits retained by
the generator. An address may be dropped if no window label below
it is reachable without passing through a root. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Shape
open Finset RunChain ForestMass ForestJoint Choice
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

def active : Shape → List Bool → Bool
  | off, _ => false
  | on _ _, [] => true
  | on l _, false::p => active l p
  | on _ r, true::p => active r p

theorem active_ext {u v : Shape} (h : ∀ p, active u p = active v p) : u = v := by
  induction u generalizing v with
  | off =>
    cases v
    · rfl
    · exact False.elim (by simpa [active] using h [])
  | on l r hl hr =>
    cases v with
    | off => exact False.elim (by simpa [active] using h [])
    | on x y =>
      have h1 : l = x := hl fun p => h (false::p)
      have h2 : r = y := hr fun p => h (true::p)
      rw [h1,h2]

variable (R : ℕ → Slice) (W : Finset Pin)

def retained : ℕ → ℕ → Site → Prop
  | 0, _, _ => False
  | n+1, t, c => c ∉ R (t+1) ∧
      ((t+1,c) ∈ W ∨ retained n (t+1) (step c false) ∨ retained n (t+1) (step c true))

def address : ℕ → ℕ → Site → List Bool → Prop
  | n, t, c, [] => retained R W n t c
  | 0, _, _, _::_ => False
  | n+1, t, c, b::p => retained R W (n+1) t c ∧ address n (t+1) (step c b) p

variable {R W} {E : Field} {A : Finset Pin} {x c : Site} {n t : ℕ} {l r : Shape}

theorem on_mem : on l r ∈ trees (n+1) ↔ l ∈ trees n ∧ r ∈ trees n := by
  simp [trees, show ∀ p, pair p = on p.1 p.2 from fun _ => rfl]

theorem visit_valid (h : (visit R E A (on l r) t x c).cost ≠ 0) :
    c ∉ R (t+1) ∧
    (if (t+1,c) ∈ A then (gates R A).legal t x c else ¬(l = off ∧ r = off)) ∧
    (visit R E A l (t+1) c (step c false)).cost ≠ 0 ∧
    (visit R E A r (t+1) c (step c true)).cost ≠ 0 := by
  rw [visit] at h
  simp only [both, ne_eq, mul_eq_zero, not_or] at h
  obtain ⟨hk,hl,hr⟩ := h
  have hv : c ∉ R (t+1) ∧
      (if (t+1,c) ∈ A then (gates R A).legal t x c else ¬(l = off ∧ r = off)) := by
    by_contra hbad
    exact hk (if_neg hbad)
  exact ⟨hv.1,hv.2,hl,hr⟩

theorem retained_of_cost (ha : A ⊆ W) {z : Shape} (hz : z ∈ trees n)
    (hc : (visit R E A z t x c).cost ≠ 0) (hu : z ≠ off) :
    retained R W n t c := by
  induction n generalizing z t x c with
  | zero => simp [trees, hu] at hz
  | succ n ih =>
    cases z with
    | off => exact False.elim (hu rfl)
    | on l r =>
      obtain ⟨hl,hr⟩ := on_mem.mp hz
      obtain ⟨hn,hv,hw,hk⟩ := visit_valid hc
      rw [retained]
      refine ⟨hn,?_⟩
      by_cases h : (t+1,c) ∈ A
      · exact Or.inl (ha h)
      rw [if_neg h] at hv
      right
      by_cases he : l = off
      · exact Or.inr (ih hr hk (fun he' => hv ⟨he,he'⟩))
      exact Or.inl (ih hl hw he)

theorem active_address (ha : A ⊆ W) {z : Shape} (hz : z ∈ trees n)
    (hc : (visit R E A z t x c).cost ≠ 0)
    (p : List Bool) (hp : active z p = true) : address R W n t c p := by
  have hu : z ≠ off := by rintro rfl; simp [active] at hp
  induction p generalizing n z t x c with
  | nil => rw [address]; exact retained_of_cost ha hz hc hu
  | cons b p ih =>
    cases n with
    | zero => simp [trees,hu] at hz
    | succ n =>
      rw [address]
      refine ⟨retained_of_cost ha hz hc hu,?_⟩
      cases z with
      | off => exact False.elim (hu rfl)
      | on l r =>
        obtain ⟨hl,hr⟩ := on_mem.mp hz
        obtain ⟨_,_,hw,hk⟩ := visit_valid hc
        cases b
        · exact ih hl hw hp (by rintro rfl; simp [active] at hp)
        · exact ih hr hk hp (by rintro rfl; simp [active] at hp)

theorem code_injective (ha : A ⊆ W) {u v : Shape}
    (hu : u ∈ trees n) (hv : v ∈ trees n)
    (hcu : (visit R E A u t x c).cost ≠ 0) (hcv : (visit R E A v t x c).cost ≠ 0)
    (he : ∀ p, address R W n t c p → active u p = active v p) : u = v := by
  apply active_ext
  intro p
  by_cases h : address R W n t c p
  · exact he p h
  have h1 : active u p ≠ true := fun he => h (active_address ha hu hcu p he)
  have h2 : active v p ≠ true := fun he => h (active_address ha hv hcv p he)
  simp_all only [Bool.not_eq_true]

#print axioms code_injective
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Shape
