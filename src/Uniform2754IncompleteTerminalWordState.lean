import Uniform2754IncompleteTerminalWordRead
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
open _root_.Uniform2754.IncompleteLaw (Spec)
open Partial.EndWord (tableMask)
variable (S : Spec) (p : ℕ → ℚ≥0 × ℚ≥0) (b : ℕ) (paid : Bool) (K V u : Finset (Fin n))
    (j : ℕ) (x : Fin n → Choice) (σ : LabelOrder V)

def liveSet (s : Finset (Fin n)) (x : Fin n → Choice) :=
  s.filter fun i => survives (x i).1 = true

def maskState (s : Finset (Fin n)) (x : Fin n → Choice) (M : ℕ) :=
  ∀ l, M.testBit l = true ↔ (15:ℕ).testBit l = true ∧
    ∀ i ∈ s, (tableMask (x i).1 (x i).2).testBit l = true

theorem wordMask : maskState (K ∪ V) x (recorded S p b paid K V u j x σ).mask := by
  intro l
  rw [(afterRead S p b paid K V u j x σ).bit,(beforeRead S K j x).bit]
  simp only [contribution,old,arrivals,outcomes,mem_union]
  constructor
  · rintro ⟨⟨a,h⟩,g⟩
    exact ⟨a,fun i hi => hi.elim (h i) (g i)⟩
  rintro ⟨a,h⟩
  exact ⟨⟨a,fun i hi => h i (.inl hi)⟩,fun i hi => h i (.inr hi)⟩

theorem boolSum (s : Finset (Fin n)) (f : Fin n → Bool) :
    ∑ i ∈ s, (f i).toNat = (s.filter fun i => f i = true).card := by
  have e : (s.filter fun i => f i = true).card = ∑ i ∈ s.filter (fun i => f i = true), (1:ℕ) := by simp
  rw [e,sum_filter]
  apply sum_congr rfl
  intro i _
  cases f i <;> simp

theorem wordMarks :
    (recorded S p b paid K V u j x σ).marks = (V ∩ u).card := by
  rw [(afterRead S p b paid K V u j x σ).marks,(beforeRead S K j x).marks]
  simp only [contribution,Bool.toNat_false,sum_const_zero,zero_add]
  rw [boolSum]
  congr 1
  ext i
  rw [mem_filter,mem_inter,decide_eq_true_iff]

theorem wordLive (dis : Disjoint K V) :
    (recorded S p b paid K V u j x σ).live = (liveSet (K ∪ V) x).card := by
  rw [(afterRead S p b paid K V u j x σ).live,(beforeRead S K j x).live]
  simp only [contribution,old,arrivals,outcomes,zero_add]
  rw [←sum_union dis,boolSum]
  rfl

#print axioms wordMask
#print axioms wordMarks
#print axioms wordLive
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
