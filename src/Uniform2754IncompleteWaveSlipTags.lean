import Uniform2754IncompleteWaveSlipDraw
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
def Test.tagged (B : ℕ) : Test → Prop
  | .central i inner date => 1 ≤ i ∧ i ≤ 4 ∧ (inner = true → i < 4) ∧ date = B+i
  | .band i inner d w _ => 1 ≤ i ∧ i ≤ 4 ∧ (inner = true → i < 4) ∧
      2+inner.toNat ≤ d ∧ d ≤ 8 ∧ w.e = decide (i+d ≤ 4)

def Scheme.tagged (B : ℕ) : Scheme → Prop
  | .grant | .fail => True
  | .test t => t.tagged B
  | .scale _ u => u.tagged B
  | .add u v => u.tagged B ∧ v.tagged B
  | .join u v => u.tagged B ∧ ∀ j, (v j).tagged B

def Slip.tagged (B : ℕ) : Slip n → Prop
  | .empty => True
  | .pick t _ => t.tagged B
  | .scale _ u | .side _ u => u.tagged B
  | .pair u v => u.tagged B ∧ v.tagged B

theorem Scheme.slipTags {B : ℕ} {u : Scheme} {A : Finset (Fin n)} {z : Slip n}
    (h : u.tagged B) (m : z ∈ u.slips A) : z.tagged B := by
  induction u generalizing A z with
  | grant => simp [slips] at m; subst z; trivial
  | fail => simp [slips] at m
  | test t =>
    obtain ⟨_,_,rfl⟩ := mem_image.mp m
    exact h
  | scale c u ih =>
    obtain ⟨_,hz,rfl⟩ := mem_image.mp m
    have e := ih h hz
    exact e
  | add u v ih jh =>
    rcases mem_union.mp m with a | a
    · obtain ⟨_,hz,rfl⟩ := mem_image.mp a
      have e := ih h.1 hz
      exact e
    obtain ⟨_,hz,rfl⟩ := mem_image.mp a
    have e := jh h.2 hz
    exact e
  | join u v ih jh =>
    obtain ⟨⟨s,t⟩,hz,rfl⟩ := mem_image.mp m
    obtain ⟨a,b⟩ := mem_sigma.mp hz
    exact ⟨ih h.1 a,jh _ (h.2 _) b⟩

#print axioms Scheme.slipTags
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
