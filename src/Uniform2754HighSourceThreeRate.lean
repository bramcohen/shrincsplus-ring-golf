import Uniform2754HighSourceSurvivor
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

variable (k : Fin 3) {n : ℕ} (x : Ticket) (i : ℕ) (g : List Cover.Tile)
    (f : Fin g.length ↪ Fin n)
def threeRate := ((Event.width k-1:ℕ):ℚ) / Event.width k * (degreeScale k.val (i+1)/2048)

theorem tileRate (early : i<8) (z : Cover.Tile) (age : z.1≤1) (left : 0≤z.2)
    (right : z.2 ≤ Geometry.size z.1) :
    probability (occupied k x i z) ≤ threeRate k i := by
  let a : Cover.Mark (Fin 1) := ⟨z.1,z.2,0⟩
  have b := offMarker k i x a left right (by unfold a;dsimp;omega)
  rw [offMean] at b
  refine le_trans ?_ b
  apply probMono
  intro y h
  refine ⟨?_,h⟩
  intro eq
  exact earlyFar k x y (j:=0) (by omega) (by omega) age left
    (right.trans (Geometry.size_mono age)) h (Fin.ext (congrArg (@Fin.val (Event.width k)) eq))

theorem demandedRate (early : i<8) (tr : g ∈ Cover.triples) :
    probability (history (demanded k x i g f)) ≤ threeRate k i ^ g.length := by
  let S := univ.image f
  have card : S.card = g.length := by rw [show S=univ.image f from rfl,
    card_image_of_injective _ f.injective,card_univ,Fintype.card_fin]
  have out (a) (u : a ∈ univ \ S) : probability (demanded k x i g f a)=1 := by
    have no (l) : f l≠a := fun e => (mem_sdiff.mp u).2 (mem_image.mpr ⟨l,mem_univ _,e⟩)
    simp [probability,demanded,no,Masks.ind,avgConst]
  rw [historyProb,←prod_sdiff (subset_univ S),prod_eq_one out,one_mul,←card,←prod_const]
  apply prod_le_prod (fun _ _ => probNN _)
  intro a u
  obtain ⟨j,_,rfl⟩ := mem_image.mp u
  have bound : ∀ r ∈ Cover.triples, ∀ z ∈ r, z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ Geometry.size z.1 := by decide
  obtain ⟨l,v,w⟩ := bound g tr _ (List.get_mem g j)
  exact le_trans (probMono (fun y h => h j rfl)) (tileRate k x i early (g.get j) l v w)
#print axioms demandedRate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
