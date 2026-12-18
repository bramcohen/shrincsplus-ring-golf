import Uniform2754ChainBinsProfile
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Group
open Finset Contacts Paired.ChainHistory Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] [DecidableEq H]

def pool (s : H → Kind) (c : Kind) := univ.filter fun j => s j = c

def active (s : H → Kind) (c : Kind) (r : H → Paired.Choice) :=
  (pool s c).filter fun j => (r j).shape ≠ .dark

abbrev Keys (u b : ℕ) (s : H → Kind) := (j : H) → Fin (choices u b (s j)).length

def route {u b : ℕ} {s : H → Kind} (k : Keys u b s) (j : H) :=
  (choices u b (s j)).get (k j)

def weight (b i : ℕ) (s : H → Kind) (G : Table H) (r : H → Paired.Choice) :=
  (∑ z : H → Fin (radix b), row b (fun j => (r j).run) z i
    (G (fun j => stepKind (s j) (r j)))) / (radix b : ℚ)^Fintype.card H

def sector (u b : ℕ) (s : H → Kind) (A W L : Finset H) :=
  (univ : Finset (Keys u b s)).filter fun k =>
    active s .free (route k) = A ∧ active s .older (route k) = W ∧ active s .fresh (route k) = L

def bill (u b : ℕ) (s : H → Kind) (t : H → Fin 4) (G : Table H) (i : ℕ)
    (A W L : Finset H) :=
  ∑ k ∈ sector u b s A W L, (∏ j, tariff u b (t j) (s j) (route k j)) *
    weight b i s G (route k)

theorem partition (u b : ℕ) (s : H → Kind) (t : H → Fin 4) (G : Table H) (i : ℕ) :
    profile u b s t G i = ∑ A ∈ (pool s .free).powerset, ∑ W ∈ (pool s .older).powerset,
      ∑ L ∈ (pool s .fresh).powerset, bill u b s t G i A W L := by
  unfold bill sector
  simp_rw [sum_filter]
  have move {B : Type} (S T U : Finset (Finset H)) (J : Finset B)
      (f : Finset H → Finset H → Finset H → B → ℚ) :
      (∑ a ∈ S, ∑ w ∈ T, ∑ l ∈ U, ∑ k ∈ J, f a w l k) =
        ∑ k ∈ J, ∑ a ∈ S, ∑ w ∈ T, ∑ l ∈ U, f a w l k := by
    simp_rw [sum_comm (s:=U) (t:=J),sum_comm (s:=T) (t:=J)]
    rw [sum_comm]
  rw [move]
  unfold profile pricing
  rw [sum_div]
  apply sum_congr rfl
  intro k _
  have yes (c : Kind) : active s c (route k) ∈ (pool s c).powerset :=
    mem_powerset.mpr (filter_subset _ _)
  simp only [ite_and,←sum_ite_irrel]
  simp [sum_ite_eq,yes,weight,route,←mul_div_assoc,mul_sum]

def grouped (n w h : ℕ) (f : ℕ → ℕ → ℕ → ℚ) :=
  ∑ a ∈ range (n+1), (n.choose a:ℚ) *
    ∑ q ∈ range (w+1), (w.choose q:ℚ) *
      ∑ l ∈ range (h+1), (h.choose l:ℚ) * f a q l

omit [Fintype H] [DecidableEq H] in
theorem compress (S : Finset H) (f : ℕ → ℚ) :
    (∑ A ∈ S.powerset, f A.card) = ∑ a ∈ range (S.card+1), (S.card.choose a:ℚ)*f a := by
  rw [sum_powerset]
  apply sum_congr rfl
  intro a _
  rw [sum_powersetCard,nsmul_eq_mul]

theorem assemble (u b : ℕ) (s : H → Kind) (t : H → Fin 4) (G : Table H) (i : ℕ)
    (f : ℕ → ℕ → ℕ → ℚ)
    (h : ∀ A ⊆ pool s .free, ∀ W ⊆ pool s .older, ∀ L ⊆ pool s .fresh,
      bill u b s t G i A W L ≤ f A.card W.card L.card) :
    profile u b s t G i ≤ grouped (pool s .free).card (pool s .older).card (pool s .fresh).card f := by
  rw [partition]
  refine le_trans (sum_le_sum fun A ha => sum_le_sum fun W hw => sum_le_sum fun L hl =>
    h A (mem_powerset.mp ha) W (mem_powerset.mp hw) L (mem_powerset.mp hl)) ?_
  unfold grouped
  simp_rw [←compress]
  exact le_rfl

end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Group
