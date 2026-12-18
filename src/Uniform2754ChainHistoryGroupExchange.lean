import Uniform2754ChainHistoryGroupTag
import Uniform2754ChainHistoryGroupPerm
import Uniform2754ChainHistoryGroupRates
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Group
open Finset Contacts Paired.ChainHistory Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
variable {H : Type} [Fintype H] [DecidableEq H]

def permKeys (u b : ℕ) (s : H → Kind) (e : Equiv.Perm H) :
    Keys u b s ≃ Keys u b (s ∘ e) where
  toFun k j := k (e j)
  invFun k j := Fin.cast (by simp) (k (e.symm j))
  left_inv k := by funext j; apply Fin.ext; exact congrArg (fun x => (k x).val) (e.apply_symm_apply j)
  right_inv k := by funext j; apply Fin.ext; exact congrArg (fun x => (k x).val) (e.symm_apply_apply j)

theorem activePerm {s : H → Kind} {e : Equiv.Perm H} {A B : Finset H}
    (c : Kind) (r : H → Paired.Choice) (sub : ∀ j, e j ∈ A ↔ j ∈ B) :
    active s c r = A ↔ active (s ∘ e) c (r ∘ e) = B := by
  rw [Finset.ext_iff,Finset.ext_iff,e.surjective.forall (p:=fun x => x ∈ active s c r ↔ x ∈ A)]
  simp only [active,pool,mem_filter,mem_univ,Function.comp_apply,sub]

theorem exchange {s v : H → Kind} {A W L A' W' L' : Finset H}
    (a : A ⊆ pool s .free) (w : W ⊆ pool s .older) (l : L ⊆ pool s .fresh)
    (a' : A' ⊆ pool v .free) (w' : W' ⊆ pool v .older) (l' : L' ⊆ pool v .fresh)
    (sizes : ∀ c, (pool s c).card = (pool v c).card)
    (ea : A.card = A'.card) (ew : W.card = W'.card) (el : L.card = L'.card)
    (u b : ℕ) (G : Table H) (symm : Symm G) (i : ℕ) (t : Fin 4) :
    subtotal u b s (fun _ => t) G i A W L =
      subtotal u b v (fun _ => t) G i A' W' L' := by
  obtain ⟨e,rfl,m⟩ := transport (selectedSub a w l) (selectedSub a' w' l') sizes
    (by intro c; cases c <;> simp [selected,ea,ew,el])
  unfold subtotal
  apply sum_equiv (permKeys u b s e)
  · intro k
    have eq : route (permKeys u b s e k) = route k ∘ e := rfl
    simp only [sector,mem_filter,mem_univ,true_and,eq]
    exact and_congr (activePerm .free (route k) (m .free))
      (and_congr (activePerm .older (route k) (m .older))
        (activePerm .fresh (route k) (m .fresh)))
  intro k _
  have eq : route (permKeys u b s e k) = route k ∘ e := rfl
  rw [eq,weightPerm b i s G symm,ea,ew,el]
  exact congrArg (fun x => x * weight b i s G (route k)) (Equiv.prod_comp e
    (fun j => localCost (spikeW A'.card W'.card L'.card) (spikeH L'.card) t (s j) (route k j))).symm

theorem oneProfile (u b : ℕ) (s : H → Kind) (t : H → Fin 4) (G : Table H)
    (i : ℕ) (A W L : Finset H) :
    ∃ d : Fin 4, subtotal u b s t G i A W L = subtotal u b s (fun _ => d) G i A W L := by
  have choose : ∃ d : Fin 4, L.card = 1 → ∀ j ∈ L, t j = d := by
    by_cases h : L.card=1
    · obtain ⟨j,rfl⟩ := card_eq_one.mp h
      exact ⟨t j,by simp⟩
    exact ⟨0,fun z => (h z).elim⟩
  obtain ⟨d,hd⟩ := choose
  refine ⟨d,sum_congr rfl ?_⟩
  intro k hk
  apply congrArg (fun x => x * weight b i s G (route k))
  apply prod_congr rfl
  intro j _
  by_cases f : s j=.fresh
  · by_cases n : (route k j).shape=.dark
    · simp [localCost,n]
    by_cases h : L.card=1
    · have m : j ∈ L := by rw [←(mem_filter.mp hk).2.2.2];simp [active,pool,f,n]
      rw [hd h j m]
    simp [f,localCost,normalizedRate,spikeH,h]
  cases e : s j <;> simp [localCost,normalizedRate]
  contradiction

#print axioms exchange
#print axioms oneProfile
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Group
