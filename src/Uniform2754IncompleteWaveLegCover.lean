import Uniform2754IncompleteWaveLastLeg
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
namespace EarlyCut
variable {k : Fin 3} {r : Ticket} {b : Bucket n} {B : ℕ}

theorem legCover (small : n ≤ 28) (branch : B = 28 ∨ B = 32) (regular : Event.regular k b r)
    (pen : ℚ≥0) (P : Leg n → Prop)
    (lift : ∀ u : Stage n, u.Seen k r b B → ∀ z ∈ u.choices B pen,
      u.matched (Event.tapes k b) (Event.path k r) B z →
      ∃ l : Leg n, l.z = z ∧ P l) :
    ∃ A : Finset (Leg n), (∀ l ∈ A, P l) ∧ 1 ≤ ∑ l ∈ A, l.z.weight := by
  obtain ⟨u,v,h,m,c⟩ := slipCover small branch regular
  let test := u.matched (Event.tapes k b) (Event.path k r) B
  let D := (u.choices B pen).filter test
  have pick (i : D) : ∃ l : Leg n, l.z = i.val ∧ P l :=
    lift u ⟨v,h,m⟩ i.val (mem_filter.mp i.property).1 (mem_filter.mp i.property).2
  choose f hf using pick
  let _ : DecidableEq (Leg n) := Classical.typeDecidableEq _
  refine ⟨D.attach.image f,?_,?_⟩
  · intro l hl
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    exact (hf i).2
  have inj : Function.Injective f := by
    intro i j eq
    exact Subtype.ext ((hf i).1.symm.trans ((congrArg Leg.z eq).trans (hf j).1))
  rw [sum_image inj.injOn]
  refine (c pen).trans (le_of_eq ?_)
  rw [←sum_filter]
  change ∑ z ∈ D, z.weight = _
  rw [←sum_attach D Slip.weight]
  exact sum_congr rfl fun i _ => by rw [(hf i).1]

#print axioms legCover
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
