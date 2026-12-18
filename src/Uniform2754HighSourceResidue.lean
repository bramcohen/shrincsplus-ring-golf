import Uniform2754HighSourceFar
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

variable (k : Fin 3) {n : ℕ} (x : Ticket) (i : ℕ) (g : List Cover.Tile)
    (f : Fin g.length ↪ Fin n)
def demanded (a : Fin n) (y : Ticket) :=
  ∀ j, f j=a → occupied k x i (g.get j) y

def unused := (univ : Finset (Fin n)) \ (univ.image f)

theorem unusedCard : (unused g f).card=n-g.length := by
  rw [unused,card_sdiff_of_subset (subset_univ _),card_image_of_injective _ f.injective,
    card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]

theorem spareFollow (j : ℕ) (hj : j≤46) (a : Fin n) (h : a ∈ unused g f) :
    probability (fun b => history (demanded k x i g f) b ∧ follows k x (b a) j) ≤
      probability (history (demanded k x i g f)) * (1/((Event.width k:ℚ)*2^j)) := by
  let P := fun (_ : Fin n) y => follows k x y j
  let c := fun (_ : Fin n) => 1/((Event.width k:ℚ)*2^j)
  have no (l) : f l≠a := fun e => (mem_sdiff.mp h).2 (mem_image.mpr ⟨l,mem_univ _,e⟩)
  have e : demanded k x i g f a = (fun _ => True) := by funext y;simp [demanded,no]
  have u (d) (hd : d ∈ ({a} : Finset (Fin n))) :
      probability (fun y => demanded k x i g f d y ∧ P d y) ≤
      probability (demanded k x i g f d) * c d := by
    rw [mem_singleton.mp hd,e]
    have one : probability (fun _ : Ticket => True) = 1 := by simp [probability,Masks.ind,avgConst]
    rw [one,one_mul]
    simpa [P,c] using followMass k x j hj
  have r := historyHit _ _ (Subset.refl _) _ _ _ u
  rw [prod_singleton] at r
  refine le_trans ?_ r
  apply probMono
  intro b hb
  refine ⟨hb.1,?_⟩
  intro d hd
  rw [mem_singleton.mp hd]
  exact mem_filter.mpr ⟨mem_singleton_self _,hb.2⟩
#print axioms spareFollow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
