import HonestRetryTape

/-! Section 3.2. Refresh the next salt draw and selected outside answers
on the *same* finite table and tape. The choice of coordinates may use
the new salt answer, with the counters and history fixed per invocation.
All earlier draws and every protected outside answer stay in place. -/

namespace Uniform2752.Refresh
open scoped Classical BigOperators NNRat
noncomputable section
set_option autoImplicit false

variable {I A E : Type} {N : ℕ}

/-- A complete outside table and the tape of message answers. -/
abbrev Sample (I A : Type) (N : ℕ) := (I → A) × (Fin N → A)

/-- One salt answer and a source of fresh outside answers. -/
abbrev Draw (I A : Type) := A × (I → A)

def paint (keep : Set I) (x u : I → A) : I → A :=
  fun i => if i ∈ keep then x i else u i

theorem paintFree (keep : Set I) (x u : I → A) :
    Set.EqOn (paint keep x u) x keep := fun _ hi => if_pos hi

theorem paintNew (keep : Set I) (x u : I → A) :
    Set.EqOn (paint keep x u) u keepᶜ := fun _ hi => if_neg hi

private theorem twice (keep : Set I) (x u : I → A) :
    paint keep (paint keep x u) (paint keep u x) = x := by
  funext i
  unfold paint
  split <;> rfl

variable [NeZero N]

/-- `n` is the number of attempts *after* this one. -/
def pos (N : ℕ) [NeZero N] (n : ℕ) : Fin N :=
  ⟨N - (n+1), by have := NeZero.pos N; omega⟩

def refresh (keep : A → Set I) (n : ℕ) (x : Sample I A N) (o : Draw I A) :
    Sample I A N :=
  (paint (keep o.1) x.1 o.2, Function.update x.2 (pos N n) o.1)

theorem current (keep : A → Set I) (n : ℕ) (x : Sample I A N) (o : Draw I A) :
    (refresh keep n x o).2 (pos N n) = o.1 := by
  simp [refresh]

/-- At remaining fuel `r`, the first `N - r` draws have been seen. -/
structure Free (locked : Set I) (r : ℕ) (x y : Sample I A N) : Prop where
  outside : Set.EqOn y.1 x.1 locked
  earlier : ∀ i : Fin N, i.val < N - r → y.2 i = x.2 i

theorem refreshFree {locked : Set I} {keep : A → Set I}
    (safe : ∀ a, locked ⊆ keep a) (n : ℕ) (x : Sample I A N) (o : Draw I A) :
    Free locked (n+1) x (refresh keep n x o) := by
  refine ⟨(paintFree _ _ _).mono (safe o.1), ?_⟩
  intro i hi
  exact Function.update_of_ne (show i ≠ pos N n from fun e =>
    (Nat.ne_of_lt hi) (congrArg Fin.val e)) _ _

variable [AddCommMonoid E] [Module ℚ≥0 E]

private theorem uniform {X U : Type} [Fintype X] [Fintype U] [Nonempty U]
    (e : Equiv.Perm (X × U)) (G : X → E) :
    (𝔼 x, 𝔼 u, G (e (x,u)).1) = 𝔼 x, G x := by
  have h := Fintype.expect_equiv e (fun z => G (e z).1) (fun z => G z.1) (fun _ => rfl)
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_product] at h
  simpa only [Fintype.expect_const] using h

variable [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]

/-- Used with a separate salt average for the signing charge. -/
theorem paintMean (keep : Set I) (G : (I → A) → E) :
    (𝔼 x, 𝔼 u, G (paint keep x u)) = 𝔼 x, G x := by
  let swap (z : (I → A) × (I → A)) := (paint keep z.1 z.2, paint keep z.2 z.1)
  have inv : Function.Involutive swap := fun _ => Prod.ext (twice _ _ _) (twice _ _ _)
  exact uniform inv.toPerm G

/-- Use two permutations in order. First exchange the fresh salt with
the current tape cell. Then the *new* cell chooses the outside exchanges.
Doing both as one involution would in general choose the wrong mask on
the return trip. -/
theorem refreshMean (keep : A → Set I) (n : ℕ) (G : Sample I A N → E) :
    (𝔼 x, 𝔼 o, G (refresh keep n x o)) = 𝔼 x, G x := by
  let salt (z : Sample I A N × Draw I A) : Sample I A N × Draw I A :=
    ((z.1.1, Function.update z.1.2 (pos N n) z.2.1), z.1.2 (pos N n), z.2.2)
  have back : Function.Involutive salt := by
    intro z
    simp [salt]
  let swap (z : Sample I A N × Draw I A) : Sample I A N × Draw I A :=
    let K := keep (z.1.2 (pos N n))
    ((paint K z.1.1 z.2.2, z.1.2), z.2.1, paint K z.2.2 z.1.1)
  have inv : Function.Involutive swap := by
    intro z
    simp only [swap, twice]
  have eq (x : Sample I A N) (o : Draw I A) :
      refresh keep n x o = (back.toPerm.trans inv.toPerm (x,o)).1 := by
    change _ = (swap (salt (x,o))).1
    simp [refresh, swap, salt]
  simp only [eq]
  exact uniform _ G

#print axioms refreshMean
#print axioms paintMean
#print axioms refreshFree
end
end Uniform2752.Refresh
