import Uniform2754HighSourcePrior
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000
section
section
section
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
variable (k : Fin 3) (x y : Ticket)
theorem earlyFar {i j : ℕ} {z : Cover.Tile} (lo : j ≤ i) (early : i+1+z.1-j ≤ 9)
    (age : z.1≤1) (left : 0≤z.2) (right : z.2≤2)
    (hit : occupied k x i z y) : (Event.path k y).site j ≠ (Event.path k x).site j := by
  intro e
  let X := Event.path k x
  let Y := Event.path k y
  let u := i+1+z.1
  have gy := tapeReach Y.site Y.dir Y.follows j (u-j)
  have gx := tapeReach X.site X.dir X.follows j (u-j)
  rw [show j+(u-j)=u by unfold u;omega] at gy gx
  have d := tapeGap gy gx
  rw [show Y.site j=X.site j from e,sub_self] at d
  obtain ⟨m,w,v,h,_⟩ := gapBound d (m:=0) (by decide) (by decide)
  have b : size (u-j) ≤ 512 := (size_mono early).trans (by decide)
  have t := tapeReach X.site X.dir X.follows (i+1) z.1
  obtain ⟨a,g,c,r⟩ := t
  rw [X.follows i] at r
  change (firstFrame k x i).atSite z.1 (Y.site u) _ at hit
  unfold firstFrame FrameOf.atSite Sibling orient at hit
  simp only [X, Y, u, Geometry.same, step] at hit w r
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp age with q|q <;>
    rw [q] at hit w r c <;>
    cases d : (Event.path k x).dir i <;>
    simp [d,size] at hit r c w
  all_goals omega
#print axioms earlyFar
end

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

variable (k : Fin 3) {n : ℕ} (x : Ticket) (i : ℕ) (g : List Cover.Tile)
    (f : Fin g.length ↪ Fin n)
theorem survivalCap (hi : i<44) (j : ℕ) (prior : j < i)
    (small : Event.width k * 2^(j+1) ≤ 1024) (age : i+2-j ≤ 9)
    (tr : g ∈ Cover.triples) :
    priceBoxes (frontRule k x i g hi f).yes ≤
      probability (history (demanded k x i g f)) *
        ((n-g.length:ℕ) * (1/((Event.width k:ℚ)*2^j))) := by
  have bound : ∀ r ∈ Cover.triples, ∀ z ∈ r, z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 2 := by decide
  let A := fun (a : Fin n) (b : Bucket n) =>
    history (demanded k x i g f) b ∧ follows k x (b a) j
  rw [←(frontRule k x i g hi f).pass.total]
  refine le_trans (bucketUnion _ (unused g f) A _ ?_ (spareFollow k x i g f j (by omega))) ?_
  · rintro b ⟨first,marks⟩
    obtain ⟨a,w,_⟩ := earlierSurvivor k x b first prior small
    have occ (l) : occupied k x i (g.get l) (b (f l)) := marks l (by simp)
    refine ⟨a,mem_sdiff.mpr ⟨mem_univ _,?_⟩,?_,w⟩
    · intro e
      obtain ⟨l,_,rfl⟩ := mem_image.mp e
      obtain ⟨d,u,v⟩ := bound g tr _ (List.get_mem g l)
      exact earlyFar k x _ prior.le (by omega) d u v (occ l) (w j le_rfl)
    intro c l e
    exact e ▸ occ l
  · rw [sum_const,nsmul_eq_mul,unusedCard]
    exact le_of_eq (mul_left_comm _ _ _)
#print axioms survivalCap
end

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
