import Uniform2754IncompleteTerminalPool
import Uniform2754IncompleteGuardExpand
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
variable {s : Finset (Fin n)} {e : Shape n}

def group (s : Finset (Fin n)) (c : s → Bool) :=
  (inventory 44 s).filter fun e => ∀ i : s, c i = decide ((e.2 i.val).offset = 0)

theorem centerFlag {v : Role} (a : allowed 44 v) (d : Bool) :
    decide ((GuardTile.tile v d).1 = 0) = decide (v.offset = 0) := by
  rcases GuardTile.cases44 a with ⟨l,o,_⟩|⟨l,o,_⟩ <;>
    rcases o with o|o|o <;> simp only [GuardTile.tile,l,o] <;> cases d <;> rfl

theorem branchBill {c : s → Bool} (h : e ∈ group s c) (b : s → Bool) :
    fixedBill c (GuardTile.encode s ⟨e,b⟩) = ((1:ℚ)/4)^s.card *
      (GuardTile.guardMass (GuardTile.start e.1) (fun i : s => GuardTile.tile (e.2 i.val) (b i)) / 4) := by
  obtain ⟨m,f⟩ := mem_filter.mp h
  have ok := (GuardTile.admissible m).2.1
  rw [fixedBillAt,Fintype.card_coe]
  · rfl
  · exact fun i => GuardTile.tileActive (ok i i.property) _
  exact fun i => (f i).trans (centerFlag (ok i i.property) _).symm

theorem groupBound (s : Finset (Fin n)) (c : s → Bool) (small : s.card ≤ 4) :
    (∑ e ∈ group s c, ∑ b ∈ GuardTile.branches s e, ((1:ℚ)/4)^s.card *
      (GuardTile.guardMass (GuardTile.start e.1) (fun i : s => GuardTile.tile (e.2 i.val) (b i)) / 4)) ≤
      ((Partial.edges c).factorial : ℚ) *
        (_root_.Uniform2754.IncompleteRows.fee (Partial.heads c) (Partial.edges c) : ℚ) := by
  rw [←fixedPool c (by simpa using small)]
  let X := (group s c).sigma (fun e => GuardTile.branches s e)
  have sub : X ⊆ GuardTile.expanded s := by
    intro y hy
    obtain ⟨a,b⟩ := mem_sigma.mp hy
    exact mem_sigma.mpr ⟨(mem_filter.mp a).1,b⟩
  rw [sum_sigma' (σ:=fun _ : Shape n => s → Bool)]
  refine le_trans (b:=∑ y ∈ X, fixedBill c (GuardTile.encode s y)) ?_ ?_
  · apply le_of_eq
    apply sum_congr rfl
    intro y hy
    exact (branchBill (mem_sigma.mp hy).1 y.2).symm
  rw [←sum_image (f:=fixedBill c) ((GuardTile.inject s).mono sub)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => fixedBillNN c y)

#print axioms groupBound
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
