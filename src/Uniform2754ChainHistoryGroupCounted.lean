import Uniform2754ChainHistoryGroupDest
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Group
open Finset Contacts Paired.ChainHistory
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] [DecidableEq H]

abbrev CountTable := (Kind → ℕ) → ℕ → ℚ

def counted (G : CountTable) : Table H := fun s => G (population s)

theorem countedSymm (G : CountTable) : Symm (H:=H) (counted G) := by
  intro e s
  have p : population (s ∘ e) = population s := by
    funext c
    simp only [population,card_filter]
    exact Equiv.sum_comp e (fun j => if s j=c then 1 else (0:ℕ))
  exact congrArg G p

-- Only active labels and their ranks occur in this row.
def activeRow (u b : ℕ) (s : H → Kind) (P : Finset H) (t l : ℕ) (sw : Bool)
    (d : Fin 4) (G : CountTable) (i : ℕ) :=
  ∑ k : Pick u b s P,
    (∏ j : ↥P, localCost sw (spikeH l) d (s j.val) (emit k j)) *
      ((∑ z, row b (fun j => (emit k j).run) z i (G (advance (population s)
        (population (fun j => output (emit k j))) t l))) / (Paths.radix b:ℚ)^P.card)

theorem countedRow (u b : ℕ) (s : H → Kind) (d : Fin 4) (G : CountTable) (i : ℕ)
    {A W L : Finset H} (a : A ⊆ pool s .free) (w : W ⊆ pool s .older) (l : L ⊆ pool s .fresh) :
    subtotal u b s (fun _ => d) (counted G) i A W L =
      activeRow u b s (roster s A W L) (A.card+W.card) L.card (spikeW A.card W.card L.card) d G i := by
  rw [subtotalSlim u b s d _ i a w l]
  unfold slim activeRow counted
  apply sum_congr rfl
  intro k _
  rw [destination a w l (emit k) (fun j => (k j).property)]

theorem rowRepresentative {u b : ℕ} {s : H → Kind} (G : CountTable) {i : ℕ}
    {A W L : Finset H} (a : A ⊆ pool s .free) (w : W ⊆ pool s .older) (l : L ⊆ pool s .fresh)
    {m n o : ℕ} (ea : A.card = m) (ew : W.card = n) (el : L.card = o) {C : ℚ}
    (h : ∀ d : Fin 4, activeRow u b s (roster s A W L) (m+n) o (spikeW m n o) d G i ≤ C) :
    Representative u b s (counted G) i m n o C := by
  refine ⟨s,A,W,L,fun _ => rfl,a,w,l,ea,ew,el,fun d => ?_⟩
  rw [countedRow u b s d G i a w l,ea,ew,el]
  exact h d

#print axioms countedRow
#print axioms rowRepresentative
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Group
