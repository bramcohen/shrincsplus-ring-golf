import Uniform2754CompleteMenuValue
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 1000000

namespace Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open Forest.Physical.CarrierBridge
variable {n s j B q f : ℕ} {k : Fin 3} {J : Type} [Fintype J]
open Rolling Colors CarrierTapePaid CarrierClose

open CarrierSupply CarrierRolled CarrierAccept

/-- Once the two reuse choices have been made the remaining state is
(survivors, total reused, held, unchosen from b, unchosen from c and d). -/
def withdraw (p : Rolling.Census) (j l : ℕ) : Rolling.Census :=
  ⟨p.centers,j+l,p.a,p.b-j,p.c+p.d-l⟩

def sourceOf (w : Rolling.Census) : Rolling.Census :=
  ⟨w.centers,w.b,w.a+w.c,w.d,0⟩

variable {p z : Rolling.Census} {j₁ l : ℕ}

theorem withdraw_load (hj : j₁ ≤ p.b) (hl : l ≤ p.c+p.d) :
    (withdraw p j₁ l).load = p.load := by
  simp only [withdraw,Rolling.Census.load]
  omega

theorem withdraw_changed (e : Bool) (w : Rolling.Block) (_hj : j₁ ≤ p.b) (_hl : l ≤ p.c+p.d) :
    Rolling.changed e w (sourceOf (withdraw p j₁ l)) (j₁+l) 0 =
    Rolling.changed e w p j₁ l := by
  simp [Rolling.changed,sourceOf,withdraw]

theorem withdraw_advance (e : Bool) (σ : CarrierAccept.Shape)
    (hj : j₁ ≤ p.b) (hl : l ≤ p.c+p.d) :
    advanceNum n e σ (sourceOf (withdraw p j₁ l)) z (j₁+l) 0 =
    advanceNum n e σ p z j₁ l := by
  have a : Rolling.admissible (unitOf σ) (sourceOf (withdraw p j₁ l)) (j₁+l) 0 ↔
      Rolling.admissible (unitOf σ) p j₁ l := by
    simp [Rolling.admissible,sourceOf,withdraw,hj,hl]
  simp only [advanceNum,a,withdraw_changed _ _ hj hl,add_zero]

def KeepsHead (W : MenuGrid) := ∀ p t : Rolling.Census, p.centers = t.centers →
    p.a = t.a → p.b+p.c+p.d = t.b+t.c+t.d → W p = W t

theorem menu_head (n d : ℕ) (A : RankNumbers) (B : SlotNumbers) :
    KeepsHead (menuNumbers n A B d) := by
  intro p t ctr a h
  have e : p.load = t.load := by unfold Rolling.Census.load; omega
  funext σ
  have same : CarrierFinite.fitsSize n p σ ↔ CarrierFinite.fitsSize n t σ := by
    simp only [CarrierFinite.fitsSize,e,ctr,h]
  rw [menuNumbers,menuNumbers]
  by_cases b : CarrierFinite.fitsSize n p σ ∧ shapeValid σ
  · rw [if_pos b,if_pos ⟨same.mp b.1,b.2⟩]
    simp only [slotAt,h]
  rw [if_neg b,if_neg (fun x => b ⟨same.mpr x.1,x.2⟩)]

theorem withdraw_menu {W : MenuGrid} (h : KeepsHead W) (hj : j₁ ≤ p.b) (hl : l ≤ p.c+p.d) :
    W (sourceOf (withdraw p j₁ l)) = W p := by
  refine h _ _ rfl rfl ?_
  simp only [sourceOf,withdraw]
  omega

def transferAt (n d : ℕ) (W : MenuGrid) (w z : Rolling.Census) :=
  ∑ σ ∈ candidateRows d (sourceOf w) z,
    W (sourceOf w) σ * advanceNum n (decide (d=32)) σ (sourceOf w) z w.a 0

theorem candidate_of_payment (e : ℕ) (σ : CarrierAccept.Shape) (hv : shapeValid σ)
    (pay : advanceNum n (decide (e=32)) σ p z j₁ l ≠ 0) : σ ∈ candidateRows e p z := by
  simp only [advanceNum] at pay
  split at pay
  next h =>
    obtain ⟨hj,hc,hl,ha,hr,eq⟩ := inverseRow _ p z σ hv j₁ l h.1 h.2
    refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨j₁,?_,mem_biUnion.mpr
      ⟨_,mem_range.mpr (Nat.lt_succ_of_le ha),mem_image.mpr
        ⟨_,mem_range.mpr (Nat.lt_succ_of_le (hl ▸ hr)),eq.symm⟩⟩⟩,hv⟩
    cases he : decide (e=32)
    · exact mem_singleton.mpr (hc he)
    · exact mem_range.mpr (Nat.lt_succ_of_le hj)
  exact (pay rfl).elim

theorem transfer_eq {W : MenuGrid} (h : KeepsHead W) (d : ℕ)
    (hj : j₁ ≤ p.b) (hl : l ≤ p.c+p.d) :
    transferAt n d W (withdraw p j₁ l) z =
      ∑ σ ∈ candidateRows d p z, W p σ * advanceNum n (decide (d=32)) σ p z j₁ l := by
  let t := sourceOf (withdraw p j₁ l)
  let A := candidateRows d t z
  let B := candidateRows d p z
  let F := fun σ => W p σ * advanceNum n (decide (d=32)) σ p z j₁ l
  have both (σ) (m : σ ∈ A ∪ B) (ne : F σ ≠ 0) : σ ∈ A ∧ σ ∈ B := by
    have hv : shapeValid σ := (mem_union.mp m).elim
      (fun a => (mem_filter.mp a).2) (fun b => (mem_filter.mp b).2)
    have pay : advanceNum n (decide (d=32)) σ p z j₁ l ≠ 0 := right_ne_zero_of_mul ne
    exact ⟨candidate_of_payment d σ hv (j₁:=j₁+l) (l:=0)
      (by unfold t; rw [withdraw_advance _ _ hj hl];exact pay),candidate_of_payment d σ hv pay⟩
  unfold transferAt
  simp only [withdraw_menu h hj hl,show (withdraw p j₁ l).a = j₁+l from rfl,
    withdraw_advance _ _ hj hl]
  change (∑ σ ∈ A, F σ) = ∑ σ ∈ B, F σ
  trans ∑ σ ∈ A ∪ B, F σ
  · apply sum_subset subset_union_left
    exact fun σ m no => Classical.byContradiction fun ne => no (both σ m ne).1
  · symm
    apply sum_subset subset_union_right
    exact fun σ m no => Classical.byContradiction fun ne => no (both σ m ne).2

#print axioms transfer_eq

end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
