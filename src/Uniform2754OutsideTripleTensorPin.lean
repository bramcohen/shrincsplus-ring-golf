import Uniform2754OutsideTripleTensorPoint
import Uniform2754OutsideTripleHistoricalGuard
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Tensor
open Finset Contacts PhysicalRanks Batch Paths Returns
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
variable {n : ℕ} (k : Fin 3) (j : ℕ) (r : Ticket) (v : Names n) (a : Bucket n)

def time (j : ℕ) (s : Fin 3) : Fin 3 → ℕ := ![j+1+far s,j+1+1,j+1+near s]
def req (s : Fin 3) : Fin 3 → Site → Prop :=
  ![(fun x => (firstFrame k r j).atSite (far s) x 1024),
    (fun x => (firstFrame k r j).atSite 1 x 1025),
    (fun x => (firstFrame k r j).atSite (near s) x (1024+size (near s)))]

theorem placed (h : pins j k a r v) :
    ∀ i,req k j r v.1 i ((Event.path k (a (v.2 i))).site (time j v.1 i)) := by
  have e := h.2
  intro i
  fin_cases i
  · exact e.1.2.2
  · exact e.2.1.2.2
  exact e.2.2.2.2

def guardFactor (s : Fin 3) := Returns.coarse j k s * (2050 / 2048)^3
theorem groupBound (hj : j ≤ 27) :
    (avg fun a => Masks.ind (pins j k a r v)) ≤
    guardFactor k j v.1 * (avg fun a => Masks.ind (guardEvent k n a r)) := by
  have ht (i) : time j v.1 i ≤ 29 := by
    have l := (shapes v.1).1
    have u := (shapes v.1).2.1
    fin_cases i <;> simp [time] <;> omega
  have one (i) : ∀ x y, req k j r v.1 i x → req k j r v.1 i y → x=y := by
    intro x y hx hy
    fin_cases i <;> exact determined hx hy
  have H := singleAssignment k r v.2 _ _ ht one
  let d := fun i => marginal k (time j v.1 i) * (2050/2048)
  have e : (∏ i,d i) = guardFactor k j v.1 := by
    rw [Fin.prod_univ_three]
    change marginal k (j+1+far v.1) * (2050/2048) * (marginal k (j+1+1) * (2050/2048)) *
      (marginal k (j+1+near v.1) * (2050/2048)) = _
    unfold guardFactor Returns.coarse
    ring
  rw [←e]
  refine le_trans (avgMono ?_) H
  intro x
  by_cases h : pins j k x r v
  · have u : guardEvent k n x r := h.1.1.1.2
    have b := placed k j r v x h
    simp [Masks.ind,h,u,b]
  simp only [Masks.ind,if_neg h]
  split <;> split <;> norm_num

#print axioms groupBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Tensor
