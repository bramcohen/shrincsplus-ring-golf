import Uniform2754IncompleteTerminalFiniteCover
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
variable {B : ℕ} {s U : Finset (Fin n)} {k : Fin 3} {p : ℕ → ℚ≥0 × ℚ≥0}
    {A : List Bool → Finset (Ledger n)}

def byPrefix (p : ℕ → ℚ≥0 × ℚ≥0) (B : ℕ) (s U : Finset (Fin n))
    (A : List Bool → Finset (Ledger n)) (bs : List Bool) (m l : MaskRow s) (z : EndRow s) :=
  ∑ c ∈ A bs, c.charge p B bs s U m l z

theorem LedgerCover.pointwise (h : LedgerCover p k B s U A) (hi : B ≤ 44) (sub : U ⊆ s)
    (m l : MaskRow s) (z : EndRow s) :
    value p k B U s m l z ≤
      ∑ bs ∈ words (44-B), (1 / 2^(44-B) : ℚ) * byPrefix p B s U A bs m l z := by
  let D := (inventory B s).filter fun e => realizes k B s e m l z
  have eq : value p k B U s m l z = ∑ e ∈ D, turnCharge p U s e := by
    simp only [D,value,sum_filter,Masks.ind,mul_ite,mul_one,mul_zero]
  rw [eq]
  apply chargeCover D _ _ _ (fun e bs => ∃ c ∈ A bs, c.covers p B bs s U m l z e)
    (fun _ _ => Ledger.turnNN ..)
  · intro e he
    obtain ⟨a,b⟩ := mem_filter.mp he
    exact h.cover m l z e a b
  intro bs _ C _ hc
  rw [byPrefix,mul_sum]
  apply chargeCover C _ _ _ (fun e c => c.covers p B bs s U m l z e)
    (fun _ _ => Ledger.turnNN ..) hc
  intro c mem E _ fit
  exact Ledger.coverLe hi sub (h.valid bs c mem).2 E fit

#print axioms LedgerCover.pointwise
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
