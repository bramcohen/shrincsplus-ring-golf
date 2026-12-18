import Uniform2754ChainLateProofTree
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

set_option maxRecDepth 12000
open Reentry.Paired Reentry.Paired.Forest Paths

theorem labelData {x y : Ticket} {v : Label k j} (h : hasLabel x y v) :
    singleEnd k x y j v.val.stop ∧ labelAt k j x y v.val.stop = v.val := by
  refine ⟨(mem_filter.mp h.1).2,?_⟩
  have e := congrArg Subtype.val h.2
  change labelAt k j x y (v.val.stop%(j+2)) = v.val at e
  rwa [Nat.mod_eq_of_lt (stopLe v)] at e

theorem slotRead {x y : Ticket} {v : Label k j} (h : hasLabel x y v)
    (b : Fin 11) (i : Fin 4) (le : 4*b.val+i.val ≤ j) :
    cutEvent k x y v.val.stop (4*b.val+i.val) = (v.val.rows b).run.atSlot i.val := by
  obtain ⟨m,eq⟩ := labelData h
  have off := m.2.1
  have e := congrArg (fun z => z.rows b) eq
  change (labelAt k j x y v.val.stop).rows b = v.val.rows b at e
  rw [← e]
  simp only [labelAt,dif_pos off]
  exact (shapeAt k x y (4*b.val) v.val.stop j off).choose_spec.2 i.val i.isLt le

theorem passAt {A : Passage} {p : Path} {m t : ℕ}
    (h : passes A t (p.site t) (Reentry.read p t m)) (i : ℕ) (lo : t ≤ i) (hi : i < t+m) :
    A i (p.site i) (p.dir i) := by
  induction m generalizing t with
  | zero => omega
  | succ m ih =>
    rw [passes] at h
    have first : Reentry.read p t (m+1) 0 = p.dir t := by simp [Reentry.read]
    rw [first] at h
    by_cases e : t=i
    · subst i; exact h.1
    have tail : (fun a : Fin m => Reentry.read p t (m+1) a.succ) =
        Reentry.read p (t+1) m := by
      funext a
      unfold Reentry.read
      congr 1
      simp
      omega
    rw [tail,← Path.follows] at h
    exact ih h.2 (by omega) (by omega)

def traced (x y : Ticket) (v : Label k j) :=
  rootAllowed x v ((Event.path k y).site 0) ∧
  ∀ t, t < v.val.stop → arcAllowed x v t ((Event.path k y).site t) ((Event.path k y).dir t)

theorem traceRows {x y : Ticket} {v : Label k j} (a : traced x y v)
    (hj : j < 44) (z : Ticket) (hz : hasLabel x z v) :
    cutEvent k x y v.val.stop = cutEvent k x z v.val.stop := by
  funext t
  by_cases lt : t < v.val.stop
  · obtain ⟨u,hu,s,d⟩ := a.2 t lt
    have l := (labelData hz).1.1
    let b : Fin 11 := ⟨t/4,by omega⟩
    let i : Fin 4 := ⟨t%4,by omega⟩
    have eq : 4*b.val+i.val = t := by unfold b i;simp;omega
    have same := (slotRead hu b i (by omega)).trans (slotRead hz b i (by omega)).symm
    rw [eq] at same
    refine Eq.trans ?_ same
    simp only [cutEvent,if_pos lt,Reentry.event,s,d]
  · simp [cutEvent,lt]

#print axioms traceRows
#print axioms passAt
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
