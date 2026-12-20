import Uniform2754LatePrefixGap
import Uniform2754LatePrefixWork

/-! The extra-release bit records a displacement of magnitude at least
two, from either a pending outer lane or a direct alternate send. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {i : Fin n}

def extraAt (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) :=
  ∃ i ∈ touched k x y tr t, 2 ≤ (gap k x (y i) (t+1)).natAbs

theorem pair_extra (h : Legal k x y tr) (q : queued tr t = true) :
    extraAt k x y tr t := by
  have pos : (waiting tr t).Nonempty := by rw [←card_pos,(mode_spec h t).1,q]; decide
  obtain ⟨i,hit⟩ := pos
  obtain ⟨u,p,z,rfl,e,rfl⟩ := (mem_filter.mp hit).2
  let a := Event.turn x u.val
  have wait : p (!a) ∈ waiting tr (u.val+1) :=
    mem_filter.mpr ⟨mem_univ _,u,p,!a,rfl,e,rfl⟩
  refine ⟨p (!a),mem_union.mpr (.inl (mem_union.mpr (.inr wait))),?_⟩
  rw [pair_gap h e]
  exact (PairPrice.offsets a _ true _).2.2.1

theorem single_extra (h : Legal k x y tr) {u : Fin j} {z : Bool}
    (e : tr u = some (.inl (i,z))) :
    2 ≤ (gap k x (y i) (u.val+1)).natAbs ↔ decision k x y tr u.val = .leave := by
  obtain ⟨far,_,_,offset⟩ := serves_pin _ _ _ _ (h.single u i z e).2.2
  have small : (directLift (Event.turn x u.val) z far).natAbs ≤ 4 := by
    rw [direct_size]; split_ifs <;> decide
  have lift := gap_eq small offset
  have eq : central k x y i (u.val+1) ↔ directLift (Event.turn x u.val) z far = 0 :=
    centered_lift small offset
  have choice : atTime tr u.val = some (.inl (i,z)) := by simpa [atTime,u.isLt] using e
  rw [lift,direct_size,decision,choice]
  simp only [eq]
  cases z <;> cases far <;> cases Event.turn x u.val <;> decide

theorem move_extra (h : Legal k x y tr) (t : ℕ) :
    (physicalMove k x y tr t).extra = true ↔ extraAt k x y tr t := by
  simp only [physicalMove,descriptor,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro (q|e)
    · exact pair_extra h q
    unfold decision at e
    cases choice : atTime tr t with
    | none => rw [choice] at e; simp only at e; split at e <;> contradiction
    | some a =>
      rw [choice] at e
      cases a with
      | inr p => cases e
      | inl a =>
        obtain ⟨i,z⟩ := a
        refine ⟨i,mem_union.mpr (.inr (singles_iff.mpr ⟨z,choice⟩)),?_⟩
        have lt : t < j := by by_contra no; simp [atTime,no] at choice
        have used : tr ⟨t,lt⟩ = some (.inl (i,z)) := by simpa [atTime,lt] using choice
        apply (single_extra h used).mpr
        simpa only [decision,choice] using e
  · rintro ⟨i,mem,big⟩
    rcases mem_union.mp mem with busy|single
    · rcases mem_union.mp busy with act|wait
      · rw [active_gap act] at big
        have small (a b : Bool) : ((a.toNat : ℤ) - b.toNat).natAbs ≤ 1 := by
          revert a b; decide +kernel
        exact (show False from (by decide : ¬ (2:ℕ) ≤ 1) (big.trans (small _ _))).elim
      · left
        have pos := card_pos.mpr (show (waiting tr t).Nonempty from ⟨_,wait⟩)
        rw [(mode_spec h t).1] at pos
        cases e : queued tr t <;> simp [e] at pos ⊢
    · obtain ⟨u,z,rfl,e⟩ := (mem_filter.mp single).2
      exact .inr ((single_extra h e).mp big)

#print axioms move_extra
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
