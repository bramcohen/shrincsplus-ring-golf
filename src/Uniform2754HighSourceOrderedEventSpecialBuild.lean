import Uniform2754HighSourceOrderedEventSpecialTab
import Uniform2754HighSourceOrderedEventCk1
/-!
The explicit table and its checks by construction (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

`tabAux m d e` is the table `m` steps below the top date 46 (`tabAux 0 = 0`): the entry at date `t = 45 - m`, site `d`, orientation `e`
is the largest over the next bit `c` of
* the generic value `ceil (kS / D^3) - D` (`kS` the scaled kid factor),
* `D + aN t` at the root site (`d = epsv e`, `t >= 1`),
* `ceil ((D + bN t) kS / D^4)` at a partner of the root (`t >= 1`).
`buildTab` is the table by date; `GamF` the root factors.
`buildTab_ok` : for every `D > 0` and every `ppN`, `aN`, `bN`, the table satisfies `TabOK` (pure reasoning, no evaluation).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

/-- One entry of the table, for the next bit `c`, from the next date's table `nx`. -/
def ent (D : ℕ) (ppN aN bN : ℕ → ℕ) (t : ℕ) (nx : ℕ → Bool → ℕ) (d : ℕ) (e c : Bool) : ℕ :=
  max (max ((kS' D (ppN t) nx d c + D ^ 3 - 1) / D ^ 3 - D)
        (if 1 ≤ t ∧ d = epsv e then D + aN t else 0))
    (if 1 ≤ t ∧ (d = (epsv e + 1025) % 2049 ∨ d = (epsv e + 1024) % 2049) then
      ((D + bN t) * kS' D (ppN t) nx d c + D ^ 4 - 1) / D ^ 4 else 0)

def tabAux (D : ℕ) (ppN aN bN : ℕ → ℕ) : ℕ → ℕ → Bool → ℕ
  | 0, _, _ => 0
  | m + 1, d, e =>
      max (ent D ppN aN bN (45 - m) (tabAux D ppN aN bN m) d e false)
          (ent D ppN aN bN (45 - m) (tabAux D ppN aN bN m) d e true)

def buildTab (D : ℕ) (ppN aN bN : ℕ → ℕ) (t d : ℕ) (e : Bool) : ℕ :=
  if t ≤ 45 then tabAux D ppN aN bN (46 - t) d e else 0

def GamF (D : ℕ) (ppN aN bN : ℕ → ℕ) (t : ℕ) : ℕ :=
  if 1 ≤ t ∧ t ≤ 45 then
    max (D ^ 4)
      (max (max (kS D ppN (buildTab D ppN aN bN) t (epsv false) false)
                (kS D ppN (buildTab D ppN aN bN) t (epsv false) true))
           (max (kS D ppN (buildTab D ppN aN bN) t (epsv true) false)
                (kS D ppN (buildTab D ppN aN bN) t (epsv true) true)))
  else D ^ 4

section B
variable (D : ℕ) (ppN aN bN : ℕ → ℕ)

theorem tabAux_next {t : ℕ} (ht : t ≤ 45) :
    tabAux D ppN aN bN (45 - t) = fun d c => buildTab D ppN aN bN (t + 1) d c := by
  funext d c
  unfold buildTab
  by_cases h : t + 1 ≤ 45
  · rw [if_pos h]
    have : 46 - (t + 1) = 45 - t := by omega
    rw [this]
  · rw [if_neg h]
    have : t = 45 := by omega
    subst this
    simp [tabAux]

theorem build_unfold {t : ℕ} (ht : t ≤ 45) (d : ℕ) (e : Bool) :
    buildTab D ppN aN bN t d e =
      max (ent D ppN aN bN t (buildTab D ppN aN bN (t + 1)) d e false)
          (ent D ppN aN bN t (buildTab D ppN aN bN (t + 1)) d e true) := by
  have h1 : buildTab D ppN aN bN t d e = tabAux D ppN aN bN ((45 - t) + 1) d e := by
    unfold buildTab
    rw [if_pos ht]
    have : 46 - t = (45 - t) + 1 := by omega
    rw [this]
  rw [h1]
  show max (ent D ppN aN bN (45 - (45 - t)) (tabAux D ppN aN bN (45 - t)) d e false)
      (ent D ppN aN bN (45 - (45 - t)) (tabAux D ppN aN bN (45 - t)) d e true) = _
  have e1 : 45 - (45 - t) = t := by omega
  rw [e1, tabAux_next D ppN aN bN ht]

theorem build_ge_ent {t : ℕ} (ht : t ≤ 45) (d : ℕ) (e c : Bool) :
    ent D ppN aN bN t (buildTab D ppN aN bN (t + 1)) d e c ≤ buildTab D ppN aN bN t d e := by
  rw [build_unfold D ppN aN bN ht]
  cases c
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem buildTab_ok (hD : 0 < D) :
    TabOK D (buildTab D ppN aN bN) aN bN ppN (GamF D ppN aN bN) := by
  have hD3 : 0 < D ^ 3 := by positivity
  have hD4 : 0 < D ^ 4 := by positivity
  refine ⟨hD, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- hA
    intro t ht d _ e c
    have h1 := build_ge_ent D ppN aN bN ht d e c
    have hk := le_ceil_div (kS D ppN (buildTab D ppN aN bN) t d c) (D ^ 3) hD3
    have h2 : (kS' D (ppN t) (buildTab D ppN aN bN (t + 1)) d c + D ^ 3 - 1) / D ^ 3 - D ≤
        buildTab D ppN aN bN t d e :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h1
    have h3 : (kS' D (ppN t) (buildTab D ppN aN bN (t + 1)) d c + D ^ 3 - 1) / D ^ 3 ≤
        buildTab D ppN aN bN t d e + D := by omega
    calc kS D ppN (buildTab D ppN aN bN) t d c
        ≤ D ^ 3 * ((kS D ppN (buildTab D ppN aN bN) t d c + D ^ 3 - 1) / D ^ 3) := hk
      _ ≤ D ^ 3 * (buildTab D ppN aN bN t d e + D) := Nat.mul_le_mul_left _ h3
  · -- hB
    intro t ht1 ht e
    have h1 := build_ge_ent D ppN aN bN ht (epsv e) e false
    have h2 : D + aN t ≤ ent D ppN aN bN t (buildTab D ppN aN bN (t + 1)) (epsv e) e false := by
      unfold ent
      refine le_trans ?_ (le_max_left _ _)
      refine le_trans ?_ (le_max_right _ _)
      rw [if_pos ⟨ht1, rfl⟩]
    exact le_trans h2 h1
  · -- hC
    intro t ht1 ht d _ e c hd
    have h1 := build_ge_ent D ppN aN bN ht d e c
    have hk := le_ceil_div ((D + bN t) * kS D ppN (buildTab D ppN aN bN) t d c) (D ^ 4) hD4
    have h2 : ((D + bN t) * kS D ppN (buildTab D ppN aN bN) t d c + D ^ 4 - 1) / D ^ 4 ≤
        ent D ppN aN bN t (buildTab D ppN aN bN (t + 1)) d e c := by
      unfold ent
      refine le_trans ?_ (le_max_right _ _)
      rw [if_pos ⟨ht1, hd⟩]
      exact le_rfl
    calc (D + bN t) * kS D ppN (buildTab D ppN aN bN) t d c
        ≤ D ^ 4 * (((D + bN t) * kS D ppN (buildTab D ppN aN bN) t d c + D ^ 4 - 1) / D ^ 4) := hk
      _ ≤ D ^ 4 * buildTab D ppN aN bN t d e :=
          Nat.mul_le_mul_left _ (le_trans h2 h1)
  · -- hG
    intro t ht1 ht e c
    unfold GamF
    rw [if_pos ⟨ht1, ht⟩]
    cases e <;> cases c <;> simp only [le_max_iff, le_refl, true_or, or_true]
  · -- hG1
    intro t
    unfold GamF
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  · -- hEnd
    intro t ht d e
    unfold buildTab
    rw [if_neg (by omega)]

end B

#print axioms buildTab_ok
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
