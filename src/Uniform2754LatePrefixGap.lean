import Uniform2754LatePrefixPhysicalMove

/-! Read a signed local displacement from the two child sites. It is
unique whenever the lane is observed, including on a pending date. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
open PairPrice
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {i : Fin n}

def gap (k : Fin 3) (x y : Ticket) (r : ℕ) : ℤ :=
  if h : ∃ d : ℤ, d.natAbs ≤ 4 ∧ shifted ((Event.path k x).site r)
      ((Event.path k y).site r) d then h.choose else 0

theorem gap_eq {v : Ticket} {d : ℤ} (small : d.natAbs ≤ 4)
    (site : shifted ((Event.path k x).site t) ((Event.path k v).site t) d) :
    gap k x v t = d := by
  have unique (e : ℤ) (bound : e.natAbs ≤ 4)
      (eq : shifted ((Event.path k x).site t) ((Event.path k v).site t) e) : e = d := by
    unfold shifted Geometry.same at site eq
    omega
  unfold gap
  split
  · rename_i h
    exact unique _ h.choose_spec.1 h.choose_spec.2
  · rename_i no
    exact (no ⟨d,small,site⟩).elim

theorem active_gap (hit : i ∈ active k x y tr t) :
    gap k x (y i) (t+1) = (Event.turn (y i) t).toNat - ((Event.turn x t).toNat : ℤ) := by
  have same := (mem_active.mp hit).2
  unfold central at same
  have bd (c : Bool) : c.toNat ≤ 1 := by cases c <;> decide
  have := bd (Event.turn (y i) t)
  have := bd (Event.turn x t)
  apply gap_eq (by omega)
  rw [Path.follows,Path.follows,same]
  change shifted (Alias29.step _ (Event.turn x t)) (Alias29.step _ (Event.turn (y i) t)) _
  unfold shifted Geometry.same
  simp only [Alias29.step]
  omega

theorem pair_gap (h : Legal k x y tr) {u : Fin j} {p : Bool → Fin n}
    (e : tr u = some (.inr p)) (z : Bool) :
    gap k x (y (p z)) (u.val+2) = PairPrice.delta (Event.turn x u.val) z
      (Event.turn (y (p z)) (u.val+1)) (Event.turn x (u.val+1)) := by
  obtain ⟨off,parent⟩ := (h.double u p e).2 z
  have bound (a b d c : Bool) : (PairPrice.delta a b d c).natAbs ≤ 4 := by
    revert a b d c
    decide +kernel
  exact gap_eq (bound _ _ _ _) (pendingChild _ _ _ _ off parent)

theorem service_gap (h : Legal k x y tr) {u : Fin j} {z : Bool}
    (e : tr u = some (.inl (i,z))) :
    ∃ far, gap k x (y i) (u.val+1) = directLift (Event.turn x u.val) z far ∧
      (Event.path k (y i)).site u.val = directSite (Event.path k x) u.val far ∧
      Event.turn (y i) u.val = serviceBit (Event.turn x u.val) z far := by
  obtain ⟨far,site,bit,lift⟩ := serves_pin _ _ _ _ (h.single u i z e).2.2
  exact ⟨far,gap_eq (by rw [direct_size]; split_ifs <;> decide) lift,site,bit⟩

#print axioms service_gap
#print axioms pair_gap
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
