import TrioEarlyFit
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 350000
set_option maxRecDepth 9000
open Cert (exactMean)

namespace Window
open Trio.Joint (wire Wire encode offset)
namespace Early
def rRates : Rates := ⟨68/2048,2,2*(68/2048),68/2048,6/2048,12/2048⟩
def rMain (y u : ℕ) := u%2049 ∈ outer y
def fringe (n : ℕ) := band (toss n+2048) 3
def recover (y x : ℕ) := 64*y+((x+2049-64*y%2049)%2049)
def shadows (y v : ℕ) :=
    (rightSet y ∩ tri v).biUnion (fun x => fringe (recover y x))
def rNext (y u v : ℕ) := u%2049 ∈ shadows y v ∧ nearby u v
theorem shadowCount (y v : ℕ) : (shadows y v).card ≤ 6 := by
  apply card_biUnion_le.trans
  apply (sum_le_sum fun x _ => show (fringe (recover y x)).card ≤ 3 from
      card_image_le.trans (card_range _).le).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (rightTwo y v)
theorem inverse (u v : ℕ) (h : nearby u v) :
    v%2049 ∈ displacements.image (fun t => (u+2049-t)%2049) := by
  obtain ⟨d,hd,e⟩ := h
  have lt : d<2049 := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hd
    exact Nat.mod_lt _ (by decide)
  exact mem_image.mpr ⟨d,hd,by omega⟩
theorem fringeMem (n u : ℕ) (h : supplies n u) : u%2049 ∈ fringe n := by
  change toss n%2049=u%2049 ∨ toss n%2049=toss u%2049 at h
  rcases h with e|e
  · exact mem_image.mpr ⟨1,by simp,by omega⟩
  have move : toss u=u+1 ∨ toss u+1=u := by unfold toss; omega
  rcases move with a|a
  · exact mem_image.mpr ⟨0,by simp,by omega⟩
  exact mem_image.mpr ⟨2,by simp,by omega⟩
theorem rMem (n u : ℕ) (h : supplies n u) : rMain (n/64) u := by
  obtain ⟨d,hd,e⟩ := mem_image.mp (fringeMem n u h)
  have ht := mem_range.mp hd
  have l : toss n/64 = n/64 := by unfold toss; omega
  refine mem_image.mpr ⟨1+toss n%64+d,mem_range.mpr (by omega),?_⟩
  rw [←e,show 64*(n/64)+2047+(1+toss n%64+d) = toss n+2048+d by omega]
theorem rNextMem (n u v : ℕ) (h : supplies n u) (ne : n%2049≠u%2049) (c : close n v) :
    rNext (n/64) u v := by
  unfold rNext
  refine And.intro ?_ (witnessNear n u v h ne c).2
  rw [shadows,mem_biUnion]
  refine ⟨n%2049,?_,?_⟩
  · rw [mem_inter]
    exact ⟨endMem n,(triMem _ _).mp c⟩
  have inv : recover (n/64) (n%2049)=n := by unfold recover; omega
  rw [inv]
  exact fringeMem n u h
variable {q : ℕ} (S : Finset (Fin q)) (o : Fin q → ℕ)
def back (j : Fin q) (d : Draw) := if j ∈ S then 2048*o j+d.val else o j
def rightPool (y : ℕ) := model rRates (back S o) (rMain y) (rMain y) (rNext y)
attribute [local irreducible] shadows

private theorem point (y u v : ℕ) (h : rMain y u ∧ rNext y u v) : u%2049 ∈ shadows y v := by
  rw [rNext] at h
  exact And.left (And.right h)
private theorem inv (y u v : ℕ) (h : rNext y u v) :
    v%2049 ∈ displacements.image (fun t => (u+2049-t)%2049) :=
  inverse u v (And.right h)
theorem rightFits (y : ℕ) : Fits S rRates (rightPool S o y) := by
  have inj (j) (hj : j ∈ S) : Function.Injective (fun d => back S o j d%2049) := by
    intro a b e
    have := a.isLt
    have := b.isLt
    simp only [back,if_pos hj] at e
    exact Fin.ext (by omega)
  have m (j) (hj : j ∈ S) :
      umean Draw (fun d => flag (rMain y (back S o j d))) ≤ rRates.p := by
    apply (atomImage _ (outer y) (inj j hj) _ fun d h => h).trans
    change _ ≤ (68:ℚ)/2048
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_image_le.trans (card_range _).le)) (by norm_num)
  refine modelFit S rRates (back S o) (rMain y) (rMain y) (rNext y)
    (by constructor <;> norm_num [rRates]) (Or.inr rfl) ?_ m ?_ m ?_ ?_
  · intro _ _ _ h
    norm_num [rRates] at h
  · intro j hj
    simp only [or_self,umean_mul_left]
    exact mul_le_mul_of_nonneg_left (m j hj) (by norm_num [rRates])
  · intro j hj v
    apply (atomImage _ (shadows y v) (inj j hj)
      (fun d => rMain y (back S o j d) ∧ rNext y (back S o j d) v) (fun d hd => point y (back S o j d) v hd)).trans
    change _ ≤ (6:ℚ)/2048
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (shadowCount y v)) (by norm_num)
  · intro k hk u
    apply (atomImage _ (displacements.image (fun t => (u+2049-t)%2049))
      (inj k hk) (fun d => rNext y u (back S o k d)) (fun d h => inv y u (back S o k d) h)).trans
    change _ ≤ (12:ℚ)/2048
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_image_le.trans few)) (by norm_num)
#print axioms rightFits
end Early
end Window
end
end Short2755.Primary.TrioCross
