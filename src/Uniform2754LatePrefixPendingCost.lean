import Uniform2754LatePrefixWaive

/-! The pending pair pays exactly the two factors used in the
direction average. The outer offset is always nonzero. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {s : State}
variable {μ : Fin n → ℕ} {p : ℚ} {i : Fin n}

open PairPrice

theorem waiting_set {l : Bool → Fin n} (e : due tr t = some l) (a : Bool) :
    waiting tr t = insert (l a) {l (!a)} := by
  ext u
  rw [due_wait]
  constructor
  · rintro ⟨m,z,eq,rfl⟩
    rw [e] at eq
    cases Option.some.inj eq
    cases z <;> cases a <;> simp
  · intro hit
    rcases mem_insert.mp hit with rfl|m
    · exact ⟨l,a,e,rfl⟩
    · exact ⟨l,!a,e,(mem_singleton.mp m).symm⟩

theorem due_ne (h : Legal k x y tr) {l : Bool → Fin n} (e : due tr t = some l) (a : Bool) :
    l a ≠ l (!a) := by
  obtain ⟨u,_,p⟩ := due_iff.mp e
  exact fun eq => (by cases a <;> decide : a ≠ !a) (pair_injective h u l p eq)

theorem pending_cost (h : Legal k x y tr) (t : ℕ) (b : Bool) :
    (∏ i ∈ waiting tr t, releaseCost k x y t (waived k x y tr t b) i) =
      (drawAt x y tr t).charge (queued tr t) b (previous x t) := by
  rw [←due_queued]
  cases e : due tr t with
  | none =>
    have nil : waiting tr t = ∅ := by ext i; simp [due_wait,e]
    rw [nil,prod_empty]
    rfl
  | some l =>
    let a := previous x t
    have ne := due_ne h e a
    rw [waiting_set e a,prod_insert (by simpa using ne),prod_singleton]
    have nz : gap k x (y (l (!a))) (t+1) ≠ 0 := by
      have big : 2 ≤ (gap k x (y (l (!a))) (t+1)).natAbs := (outer_hit h e).2
      omega
    have inner : l a ∉ waived k x y tr t b := by
      cases b
      · simp [waived,waive]
      · simpa only [waived,waive,if_true,e,mem_singleton] using ne
    have outer : l (!a) ∈ waived k x y tr t b ↔ b = true := by
      cases b <;> simp [waived,waive,e,a]
    simp only [releaseCost,inner,or_false,outer,nz,false_or]
    obtain ⟨u,time,p⟩ := due_iff.mp e
    subst t
    rw [pair_gap h p,pair_gap h p]
    simp only [Draw.charge,drawAt,e,Option.isSome_some,if_true]
    rfl

#print axioms pending_cost
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
