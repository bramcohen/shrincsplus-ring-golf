import Uniform2754IncompleteWaveUnion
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
variable {inner : Bool} {i : ℕ} {x : ℤ} {a : Fin n}

theorem firstTiers (time : horizon inner h) (u : present f p t inner h i x a) :
    (tier inner i x = 0 ∧ i ≤ inner.toNat ∧ x = inner.toNat) ∨
      2+inner.toNat ≤ tier inner i x := by
  by_cases low : i ≤ 1 + inner.toNat
  · obtain ⟨_,_,z,m,c⟩ := u
    have modes : (inner = false ∧ h = 10) ∨ (inner = true ∧ h = 10) ∨
        (inner = false ∧ h = 11) := by
      rcases time with e|e
      · cases inner <;> simp [e]
      exact Or.inr (Or.inr e)
    rcases modes with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      norm_num at low <;> interval_cases i <;>
      norm_num [segment,leftEdge,spanUnits,stretch,FrameOf.covers,tier,edge,size] at m c ⊢ <;>
      first | omega | (split_ifs <;> omega)
  rw [tier,if_neg (by omega)]
  split <;> omega

theorem levelCases (time : horizon inner h) (a : Fin n) :
    (∃ i ≤ inner.toNat, present f p t inner h i inner.toNat a) ∨
      2+inner.toNat ≤ levelOf f p t inner h a := by
  unfold levelOf
  split
  next u =>
    rcases firstTiers time u.choose_spec with ⟨_,hi,e⟩ | l
    · exact Or.inl ⟨_,hi,e ▸ u.choose_spec⟩
    exact Or.inr l
  right
  have hh : 10 ≤ h := by unfold horizon at time; omega
  cases inner <;> simp <;> omega

#print axioms levelCases
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
