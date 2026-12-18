import Uniform2754OrdinaryHistoryProbeTreeAll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Tree
theorem selected {x : Leaves} {n : ℕ} (h : x ∈ all n) : paths x ⊆ words n := by
  induction n generalizing x with
  | zero =>
    rw [all,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> simp [paths,words]
  | succ n ih =>
    obtain ⟨a,ha,b,hb,rfl⟩ := splitAll h
    rw [paths,words]
    intro t ht
    cases t with
    | nil => simp [extend] at ht
    | cons r t =>
      rw [memExtend] at ht ⊢
      split at ht <;> split <;> first | exact ih ha ht | exact ih hb ht | contradiction

theorem unique {x y : Leaves} {n : ℕ} (hx : x ∈ all n) (hy : y ∈ all n) (e : paths x=paths y) :
    x=y := by
  induction n generalizing x y with
  | zero =>
    rw [all,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp [paths] at *
  | succ n ih =>
    obtain ⟨a,ha,b,hb,rfl⟩ := splitAll hx
    obtain ⟨c,hc,d,hd,rfl⟩ := splitAll hy
    rw [paths,paths] at e
    have g (r : Bool) (z : List Bool) : (r::z ∈ extend (paths a) (paths b)) ↔ (r::z ∈ extend (paths c) (paths d)) := by rw [e]
    have p : paths a = paths c := by
      ext z
      simpa [memExtend] using g false z
    have q : paths b = paths d := by
      ext z
      simpa [memExtend] using g true z
    rw [ih ha hc p,ih hb hd q]

theorem signed (n : ℕ) (f : SetOfPaths → ℚ) :
    (∑ U ∈ (words n).powerset,(-1:ℚ)^U.card * f U) =
    ∑ x ∈ all n,(-1:ℚ)^count x * f (paths x) := by
  have h : (all n).image paths = (words n).powerset := by
    ext U
    rw [mem_image,mem_powerset]
    exact ⟨by rintro ⟨x,hx,rfl⟩;exact selected hx,existsTree⟩
  rw [←h,sum_image (fun _ hx _ hy e => unique hx hy e)]
  simp_rw [pathCount]
#print axioms signed
end Seam.Tree
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
