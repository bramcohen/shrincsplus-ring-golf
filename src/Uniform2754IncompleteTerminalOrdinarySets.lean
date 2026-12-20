import Uniform2754IncompleteTerminalHandoff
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
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
namespace Terminal
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}
variable {x y : Fin n → Choice}

def ordinarySet (B : ℕ) (k : Fin 3) (r : Ticket) (b : Bucket n) (s : Finset (Fin n)) :=
  s.filter fun i => ordinary B k r (b i)

theorem usedSlot {v : Run} (h : v.valid) :
    v ≠ .dark ↔ ∃ i, i < 4 ∧ v.atSlot i ≠ .silent := by
  constructor
  · intro ne
    cases v with
    | dark => contradiction
    | initial d =>
      refine ⟨0,by decide,?_⟩
      simp only [Run.atSlot]
      split_ifs <;> first | decide | omega
    | joins i j =>
      change i < j ∧ j ≤ 4 at h
      exact ⟨i,by omega,by simp [Run.atSlot]⟩
    | visit i | send i => exact ⟨i,h,by simp [Run.atSlot]⟩
  rintro ⟨i,_,a⟩ rfl
  exact a rfl

theorem activeIff {w : ℕ} (a : modelsAt k r b s w x) (i : Fin n) :
    i ∈ active s x ↔ i ∈ s ∧ ∃ j, w ≤ j ∧ j < w+4 ∧
      Reentry.event (Event.path k (b i)) (Event.path k r) j ≠ .silent := by
  rw [active,mem_filter]
  apply and_congr_right
  intro m
  have h := a i m
  rw [usedSlot h.1]
  constructor
  · rintro ⟨l,hl,v⟩
    exact ⟨w+l,by omega,by omega,by change slot _ _ w l ≠ _; rwa [h.2 _ hl]⟩
  rintro ⟨j,l,u,v⟩
  have lt : j-w < 4 := by omega
  refine ⟨j-w,lt,?_⟩
  rwa [←h.2 _ lt,slot,Nat.add_sub_of_le l]

theorem ordinary40 (d : modelsAt k r b s 40 y) :
    ordinarySet 40 k r b s = active s y := by
  ext i
  rw [activeIff d,ordinarySet,mem_filter]
  rfl

theorem ordinary36 (a : modelsAt k r b s 36 x) (d : modelsAt k r b s 40 y) :
    ordinarySet 36 k r b s = active s x ∪ added s y false := by
  rw [activeUnion a d]
  ext i
  rw [ordinarySet,mem_filter,mem_union,activeIff a,activeIff d]
  constructor
  · rintro ⟨m,j,l,h,v⟩
    by_cases e : j < 40
    · exact .inl ⟨m,j,l,e,v⟩
    exact .inr ⟨m,j,by omega,h,v⟩
  rintro (⟨m,j,l,h,v⟩ | ⟨m,j,l,h,v⟩) <;> exact ⟨m,j,by omega,by omega,v⟩

#print axioms ordinary40
#print axioms ordinary36
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
