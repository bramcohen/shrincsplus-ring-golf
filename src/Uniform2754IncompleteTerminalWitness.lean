import Uniform2754IncompleteTerminalEnd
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
variable {T F : Finset (Fin n)}

def guardShape (k : Fin 3) (r : Ticket) (b : Bucket n) (T F : Finset (Fin n)) (e : Shape n) :=
  e.1 = readBits r 44 2 ∧ (∀ i ∈ T ∪ F, contact k 44 r (b i) (e.2 i)) ∧
  (∀ i ∈ T, e.2 i = ⟨0,0,readBits (b i) 44 2⟩) ∧
  (∀ i ∈ F, 1024 ≤ (e.2 i).offset ∧ (e.2 i).offset ≤ 1024+size (e.2 i).lag) ∧
  ∀ i ∉ T ∪ F, e.2 i = ⟨0,0,[]⟩

theorem shapeExists (surv : T ⊆ survivor k r b s) (new : F = newcomer k r b s) :
    ∃ e, guardShape k r b T F e := by
  have pick (i : Fin n) : ∃ v : Role,
      (i ∈ T ∪ F → contact k 44 r (b i) v) ∧
      (i ∈ T → v = ⟨0,0,readBits (b i) 44 2⟩) ∧
      (i ∈ F → 1024 ≤ v.offset ∧ v.offset ≤ 1024+size v.lag) ∧
      (i ∉ T ∪ F → v = ⟨0,0,[]⟩) := by
    by_cases c : i ∈ T
    · have eq := (mem_filter.mp (surv c)).2
      refine ⟨_,fun _ => centerContact eq,fun _ => rfl,fun h => ?_,fun h => (h (mem_union_left _ c)).elim⟩
      rw [new] at h
      exact ((mem_filter.mp h).2.2 eq).elim
    by_cases a : i ∈ F
    · obtain ⟨w,hit,l⟩ := freshContact (mem_filter.mp (show i ∈ newcomer k r b s by rwa [←new])).2
      exact ⟨w,fun _ => hit,fun h => (c h).elim,fun _ => l,fun h => (h (mem_union_right _ a)).elim⟩
    exact ⟨⟨0,0,[]⟩,fun h => (not_or.mpr ⟨c,a⟩ (mem_union.mp h)).elim,
      fun h => (c h).elim,fun h => (a h).elim,fun _ => rfl⟩
  choose v h using pick
  exact ⟨(readBits r 44 2,v),rfl,fun i => (h i).1,fun i => (h i).2.1,
    fun i => (h i).2.2.1,fun i => (h i).2.2.2⟩

theorem inList {B : ℕ} {V : Finset (Fin n)} {e : Shape n}
    (len : e.1.length = 46-B) (fc : ∀ i ∈ V, firstContact k B r (b i) (e.2 i))
    (off : ∀ i ∉ V, e.2 i = ⟨0,0,[]⟩) : e ∈ inventory B V := by
  apply mem_product.mpr
  refine ⟨wordsMem len,Fintype.mem_piFinset.mpr ?_⟩
  intro i
  by_cases hi : i ∈ V
  · rw [if_pos hi]
    exact inFrontier (fc i hi)
  rw [if_neg hi,mem_singleton]
  exact off i hi

theorem guardShape.mem {e : Shape n} (h : guardShape k r b T F e) :
    e ∈ group (T ∪ F) (isCenter T F) := by
  apply mem_filter.mpr
  constructor
  · have fc (i : Fin n) (hi : i ∈ T ∪ F) : firstContact k 44 r (b i) (e.2 i) := by
      have c := h.2.1 i hi
      refine ⟨c,fun w hw => ?_,fun w hw _ => ?_⟩ <;> rw [uniqueContact (by decide) c hw]
    exact inList (e:=e) (by rw [h.1,(readBitsOk r 44 2).1]) fc h.2.2.2.2
  intro i
  by_cases hi : i.val ∈ T
  · simp [isCenter,hi,h.2.2.1 _ hi]
  have l := (h.2.2.2.1 _ ((mem_union.mp i.property).resolve_left hi)).1
  simp [isCenter,hi,show (e.2 i.val).offset ≠ 0 by omega]

#print axioms shapeExists
#print axioms guardShape.mem
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
