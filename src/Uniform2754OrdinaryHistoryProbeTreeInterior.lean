import Uniform2754OrdinaryHistoryProbeTreeFront
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Tree

def internal : ℕ → Finset Boundary
  | 0 => ∅
  | n+1 => merged n (internal n) (internal n)

theorem inside (e : Boundary) (n : ℕ) : e ∈ internal n ↔ layer e < n := by
  induction n generalizing e with
  | zero => simp [internal]
  | succ n ih =>
    rw [internal]
    cases e with
    | joint d => simp [merged,layer]
    | inside b e => cases b <;> simp [merged,layer,ih]

theorem limited {x : Leaves} {n : ℕ} (h : x ∈ all n) : banned x ⊆ internal n := by
  intro e he
  obtain ⟨c,z,hz⟩ := (touches _ _).mp he
  have g := (memWords _ _).mp (selected h hz)
  rw [List.length_append,addressLen] at g
  rw [inside]
  omega

theorem layerCount (n : ℕ) : (internal n).card + (n+1) = 2^n := by
  induction n with
  | zero => simp [internal]
  | succ n ih =>
    rw [internal,mergedCard,pow_succ]
    omega

theorem distinctIndex (e f : Boundary) (g : layer e=layer f) (h : index e=index f) :
    e=f := by
  induction e generalizing f with
  | joint d =>
    cases f with
    | joint i => simp [layer] at g;rw [g]
    | inside b f =>
      have s := indexBound f
      simp only [layer,Nat.succ.injEq] at g
      cases b <;> simp [index,g] at h <;> omega
  | inside a e ih =>
    have r := indexBound e
    cases f with
    | joint i =>
      simp only [layer,Nat.succ.injEq] at g
      cases a <;> simp [index,←g] at h <;> omega
    | inside b f =>
      have s := indexBound f
      simp only [layer,Nat.succ.injEq] at g
      rw [g] at r
      rw [index,index,g] at h
      have k : a=b := by cases a <;> cases b <;> simp at h ⊢ <;> omega
      subst b
      rw [ih f g (Nat.add_left_cancel h)]
#print axioms limited
#print axioms distinctIndex
end Seam.Tree
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
