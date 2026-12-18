import Uniform2754HighSourceOrderedEventOrdPin
/-!
Labelled product form for the pinned sum `GCp`: definitions and the statement (danieljperry-c1).
No `sorry`.  Additive.  Imports `...OrderedEventOrdPin` (and through it Amine's `...SpecialGC`).

Definitions: `Pin`, `pinsOf`, `latePins`, `kidFac`, `Splits`, `SplitsR`, `Labelling`, `rootPartner`.

The theorem to prove is stated in the comment at the end of the file (it typechecks; the proof
follows Amine's `GCs_le` with labels).
-/


namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

/-- A pin: a forced node `(date, site)`. -/
abbrev Pin := ℕ × Site

/-- The pins of the pin family `Q` based at date `t`: `(t + i, x)` for `x ∈ Q i`. -/
def pinsOf (t : ℕ) {n : ℕ} (Q : Fin (n + 1) → Finset Site) : Finset Pin :=
  Finset.univ.biUnion fun i : Fin (n + 1) => (Q i).image fun x => (t + i.val, x)

/-- The pins of `P` at dates after `t`. -/
def latePins (t : ℕ) (P : Finset Pin) : Finset Pin := P.filter fun p => t < p.1

/-- The kid factor of the site `x` at date `t` for the kid labels `g`: an unlabelled kid is
optional (`1 + pp S ∅`), a labelled kid is mandatory (`pp S (g c)`). -/
def kidFac (q : ℚ) (r F : ℕ → ℚ) (S : Finset Pin → ℕ → Site → ℚ) (t : ℕ) (x : Site)
    (g : Site → Finset Pin) : ℚ :=
  ∏ c ∈ kids {x}, if g c = ∅ then 1 + pp q r F t * S ∅ (t + 1) c
    else pp q r F t * S (g c) (t + 1) c

/-- The splittings of the pin set `A` among the kids of `x`: `g` vanishes off `kids {x}`, the
labels of distinct kids are disjoint, and their union is `A`. -/
def Splits (x : Site) (A : Finset Pin) (g : Site → Finset Pin) : Prop :=
  (∀ c, c ∉ kids {x} → g c = ∅) ∧ (∀ c ∈ kids {x}, ∀ c' ∈ kids {x}, c ≠ c' → Disjoint (g c) (g c')) ∧
    (kids {x}).biUnion g = A

/-- The splittings of `B0` among the kids of the roots `R`. -/
def SplitsR (R : Finset Site) (B0 : Finset Pin) (g : Site → Finset Pin) : Prop :=
  (∀ c, c ∉ kids R → g c = ∅) ∧ (∀ c ∈ kids R, ∀ c' ∈ kids R, c ≠ c' → Disjoint (g c) (g c')) ∧
    (kids R).biUnion g = B0

/-- A labelling of the slice `T` (date `t`) with root remainder `B`: the labels of the nodes of
`T` and `B` partition the pins `P`, labels vanish off `T`, the pin of a node of `T` at date `t`
lies in its own label, and `B` holds only later pins. -/
def Labelling (t : ℕ) (P : Finset Pin) (T : Finset Site) (ℓ : Site → Finset Pin)
    (B : Finset Pin) : Prop :=
  (∀ x, x ∉ T → ℓ x = ∅) ∧ (∀ x ∈ T, ℓ x ⊆ P) ∧ B ⊆ P ∧
    (∀ x ∈ T, ∀ y ∈ T, x ≠ y → Disjoint (ℓ x) (ℓ y)) ∧ (∀ x ∈ T, Disjoint (ℓ x) B) ∧
    (∀ p ∈ P, (∃ x ∈ T, p ∈ ℓ x) ∨ p ∈ B) ∧
    (∀ x ∈ T, ∀ p ∈ ℓ x, p.1 = t → p.2 = x) ∧ (∀ p ∈ B, t < p.1)

/-- A node is a partner of a root (in either direction). -/
def rootPartner (R : Finset Site) (x : Site) : Prop := sh x ∈ R ∨ ∃ y ∈ R, sh y = x


/-
/-- The labelled product form.  `S A t x` is the potential of a node `x` at date `t` carrying the
pins `A`; `Rc n t B` is the root potential for the pins `B` created from the roots of dates `t..`.
The ordinary bond `(x, sh x)` is charged to the node `x` of the ordered pair. -/
theorem GCp_le_labelled {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (hroot1 : ∀ t, (roots t).card ≤ 1)
    (P : Finset Pin) (S : Finset Pin → ℕ → Site → ℚ) (Rc : ℕ → ℕ → Finset Pin → ℚ)
    (hS0 : ∀ A t x, 0 ≤ S A t x) (hRc0 : ∀ n t B, 0 ≤ Rc n t B)
    (hHit : ∀ t x, x ∈ roots t → 1 + a t ≤ S ∅ t x)
    (hForced : ∀ t x (A : Finset Pin), x ∉ roots t → (t, x) ∈ P → (t, x) ∉ A →
      (∀ p ∈ A, t < p.1) →
      (1 + b t) ^ (if (t, sh x) ∈ P then 1 else 0) * bumpS (b t) (roots t) x *
        ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A), kidFac q r F S t x g
        ≤ S (insert (t, x) A) t x)
    (hEv : ∀ t x (A : Finset Pin), x ∉ roots t → (t, x) ∉ P → rootPartner (roots t) x →
      (∀ p ∈ A, t < p.1) →
      (1 + b t) * ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A),
        kidFac q r F S t x g ≤ S A t x)
    (hGenC : ∀ t x (A : Finset Pin), x ∉ roots t → (t, x) ∉ P → ¬ rootPartner (roots t) x →
      A ≠ ∅ → (∀ p ∈ A, t < p.1) →
      ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A), kidFac q r F S t x g
        ≤ S A t x)
    (hGen0 : ∀ t x, x ∉ roots t → (t, x) ∉ P → ¬ rootPartner (roots t) x →
      (∏ c ∈ kids {x}, (1 + pp q r F t * S ∅ (t + 1) c)) - 1 ≤ S ∅ t x)
    (hRcZ : ∀ t, 1 ≤ Rc 0 t ∅)
    (hRcS : ∀ n t (B : Finset Pin), (∀ p ∈ B, t < p.1) →
      ∑ B0 ∈ B.powerset, ∑ g ∈ (Fintype.piFinset fun _ : Site => B0.powerset).filter
          (SplitsR (roots t) B0),
        (∏ x ∈ roots t, kidFac q r F S t x g) * Rc n (t + 1) (B \ B0) ≤ Rc (n + 1) t B) :
    ∀ (n t : ℕ) (T : Finset Site) (Q : Fin (n + 1) → Finset Site), pinsOf t Q = P →
      GCp q r F roots a b n t T Q ≤
        ∑ ℓ ∈ Fintype.piFinset (fun _ : Site => P.powerset), ∑ B ∈ P.powerset,
          if Labelling t P T ℓ B then (∏ x ∈ T, S (ℓ x) t x) * Rc n t B else 0 := by
-/

end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
