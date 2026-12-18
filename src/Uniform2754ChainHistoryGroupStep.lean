import Uniform2754ChainHistoryGroupTriangle
import Uniform2754ChainHistoryGroupExchange
import Uniform2754ChainBinsValid
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Group
open Finset Contacts Paired.ChainHistory Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] [DecidableEq H]

-- The two ordinary counts a and q contribute a single t=a+q. The one
-- exceptional W profile uses its own row. H is l throughout.
abbrev Rows := ℕ → ℕ → Bool → ℚ
def estimate (u b : ℕ) (R : Rows) (a q l : ℕ) :=
  scalar u b a q l * R (a+q) l (spikeW a q l)

def Cover (u b : ℕ) (s : H → Kind) (G : Table H) (i : ℕ) (R : Rows) :=
  ∀ a ≤ (pool s .free).card, ∀ q ≤ (pool s .older).card, ∀ l ≤ (pool s .fresh).card,
    ∃ (v : H → Kind) (A W L : Finset H),
      (∀ c, (pool s c).card = (pool v c).card) ∧
      A ⊆ pool v .free ∧ W ⊆ pool v .older ∧ L ⊆ pool v .fresh ∧
      A.card = a ∧ W.card = q ∧ L.card = l ∧
      ∀ d : Fin 4, subtotal u b v (fun _ => d) G i A W L ≤ R (a+q) l (spikeW a q l)

def total (u b : ℕ) (s : H → Kind) (R : Rows) :=
  diagonal (pool s .free).card (pool s .older).card (pool s .fresh).card (estimate u b R)

theorem toRows {u b : ℕ} {G : Table H} {s : H → Kind} {i : ℕ} {R : Rows}
    (symm : Symm G) (nz : ∀ s j, 0 ≤ G s j) (cover : Cover u b s G i R) (t : H → Fin 4) :
    profile u b s t G i ≤ total u b s R := by
  rw [total,←diagonalEq]
  apply assemble
  intro A a W w L l
  obtain ⟨v,A',W',L',sizes,a',w',l',ea,ew,el,cert⟩ :=
    cover _ (card_le_card a) _ (card_le_card w) _ (card_le_card l)
  obtain ⟨d,e⟩ := oneProfile u b s t G i A W L
  refine (scaleBill u b s t G nz i A W L).trans ?_
  rw [e,exchange a w l a' w' l' sizes ea.symm ew.symm el.symm u b G symm i d]
  exact mul_le_mul_of_nonneg_left (cert d) (scalarPos ..)

theorem groupedStep {X : Type} {u b : ℕ} (hu : Width u) (p : X → Path)
    (key : X → Fin u) (v : Word44) {F G : Table H}
    (symm : Symm G) (nz : ∀ s j, 0 ≤ G s j)
    (ok : ∀ s, valid b s → ∀ i, i ≤ 65 → ∃ R, Cover u b s G i R ∧ total u b s R ≤ F s i) :
    Step p key v b F G := by
  apply validStep hu p key v nz
  intro s hs t i hi
  obtain ⟨R,c,k⟩ := ok s hs i hi
  exact (toRows symm nz c t).trans k

#print axioms groupedStep
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Group
