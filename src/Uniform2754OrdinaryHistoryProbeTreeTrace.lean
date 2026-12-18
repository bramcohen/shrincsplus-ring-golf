import Uniform2754OrdinaryHistoryProbeTreeSite
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Tree
theorem cutList (ys : List Bool) (n : ℕ) (h : n < ys.length) :
    ∃ xs b zs,ys=xs++b::zs ∧ xs.length=n := by
  induction n generalizing ys with
  | zero =>
    cases ys with
    | nil => simp at h
    | cons b zs => exact ⟨[],b,zs,rfl,rfl⟩
  | succ n ih =>
    cases ys with
    | nil => simp at h
    | cons c ys =>
      obtain ⟨xs,b,zs,e,l⟩ := ih ys (by simpa using h)
      exact ⟨c::xs,b,zs,by simp [e],by simp [l]⟩

theorem traceAddress (e : Boundary) (ys : List Bool) (t : ℕ) (x : Site)
    (k : layer e ≤ 9) (l : layer e < ys.length) :
    trace ys t x (t+layer e) = parentAt e x ↔ ∃ b zs,ys=address e b ++ zs := by
  obtain ⟨xs,b,zs,rfl,g⟩ := cutList ys _ l
  rw [traceIff e xs b zs t x g k]
  constructor
  · rintro ⟨c,h⟩
    exact ⟨c,zs,by simp [h]⟩
  rintro ⟨c,us,h⟩
  have u : xs++[b]++zs = address e c ++ us := by simpa using h
  have p := congrArg (List.take (layer e+1)) u
  have f : (xs++[b]).length=layer e+1 := by simp [g]
  have a : List.take (xs++[b]).length (xs++[b]++zs) = xs++[b] := List.take_left
  have z : List.take (address e c).length (address e c ++ us) = address e c := List.take_left
  rw [f] at a
  rw [addressLen] at z
  exact ⟨c,z.symm.trans (p.symm.trans a)⟩

theorem banIff {n : ℕ} {s : Leaves} (h : s ∈ all n) (e : Boundary)
    (t : ℕ) (x : Site) (lo : layer e < n) (hi : layer e ≤ 9) :
    e ∈ banned s ↔ ∃ ys ∈ paths s,trace ys t x (t+layer e)=parentAt e x := by
  rw [touches]
  constructor
  · rintro ⟨c,z,hz⟩
    exact ⟨_,hz,(traceAddress _ _ _ _ hi (by rw [List.length_append,addressLen];omega)).mpr ⟨c,z,rfl⟩⟩
  rintro ⟨ys,hy,e⟩
  have m := (memWords _ _).mp (selected h hy)
  obtain ⟨c,z,rfl⟩ := (traceAddress _ _ _ _ hi (by omega)).mp e
  exact ⟨c,z,hy⟩
#print axioms banIff
end Seam.Tree
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
