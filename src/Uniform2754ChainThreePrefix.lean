import Uniform2754ChainThreeOuter
import Uniform2754ChainRepairPhysicalQuiet
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 28000
set_option Elab.async false

open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
namespace Grant

variable {k : Fin 3} {n : ℕ} {j : Fin 44} {r : Ticket} {s : Fin 3}
    {g : Fin 3 ↪ Fin n} {a : Bucket n}

theorem marked (pin : pins j.val k a r (s,g)) {l : Fin n} (h : l ∈ Set.range g) :
    ∃ d ≤ 1, ∃ x, Partial.markAt (Event.path k (a l)) (Event.path k r) j.val d x := by
  obtain ⟨u,rfl⟩ := h
  fin_cases u
  · exact ⟨Ordinary2754.Triple.far s,by unfold Ordinary2754.Triple.far; split <;> decide,
      0,pin.2.1⟩
  · exact ⟨1,le_rfl,1,pin.2.2.1⟩
  exact ⟨Ordinary2754.Triple.near s,by unfold Ordinary2754.Triple.near; split <;> decide,
    size (Ordinary2754.Triple.near s),pin.2.2.2⟩

theorem noPair (pin : pins j.val k a r (s,g)) {l : Fin n} (h : l ∈ Set.range g)
    {t : ℕ} (lo : j.val ≤ t+7) (hi : t ≤ j.val) :
    ¬Pair ((Event.path k (a l)).site t) (Sibling (Event.path k r) t) := by
  obtain ⟨d,hd,x,m⟩ := marked pin h
  intro p
  have q : Return.closeTo ((Event.path k (a l)).site (t+1)) ((Event.path k r).site (t+1)) 2 := by
    rw [Path.follows,Path.follows]
    exact Return.nearOther (Return.nearChild (Return.samePoint _) _ _) p _
  have z := Return.nearPath q (j.val+1+d-(t+1))
  rw [Nat.add_sub_of_le (by omega : t+1 ≤ j.val+1+d)] at z
  have lim := size_mono (by omega : j.val+1+d-(t+1) ≤ 8)
  change size (j.val+1+d-(t+1)) ≤ 256 at lim
  exact OrbitLimits.Suffix.AnyCut.Forest.Physical.away m (by omega) (by omega) z

theorem rankFree (pin : pins j.val k a r (s,g)) (u v : Fin n → ℕ → ℕ)
    (eq : ∀ l t, l ∉ Set.range g ∨ t/4 ≠ j.val/4 → u l t = v l t)
    (t : ℕ) (ht : t ≤ j.val) :
    Direct (Event.tapes k a) (Event.path k r) u (Event.digits r) t →
    Direct (Event.tapes k a) (Event.path k r) v (Event.digits r) t := by
  rintro (visit|⟨l,send,rank⟩)
  · exact .inl visit
  refine .inr ⟨l,send,?_⟩
  have safe : l ∉ Set.range g ∨ t/4 ≠ j.val/4 := by
    by_contra! bad
    apply noPair pin bad.1 (by omega) ht
    change _root_.Short2755.Primary.RootGame.Alias29.step
      ((Event.path k (a l)).site t) (!(Event.turn (a l) t)) = _ at send
    cases e : !(Event.turn (a l) t) <;> rw [e] at send <;> simp [Pair,←send]
  rwa [←eq l t safe]

/-- None of the three marked helpers can be a sender tested by the
prefix on the rank word containing the first failure. -/
theorem firstFree (pin : pins j.val k a r (s,g)) (v : Fin n → ℕ → ℕ)
    (eq : ∀ l t, l ∉ Set.range g ∨ t/4 ≠ j.val/4 → Event.digits (a l) t = v l t) :
    First (Event.tapes k a) (Event.path k r) v (Event.digits r) j.val := by
  obtain ⟨u,direct,imm,past⟩ := pin.1.1.2
  refine ⟨u,fun h => direct (rankFree pin v (Event.digits ∘ a)
    (fun l t ok => (eq l t ok).symm) j.val le_rfl h),imm,?_⟩
  intro t ht
  exact (past t ht).imp_left (rankFree pin (Event.digits ∘ a) v eq t ht.le)

#print axioms firstFree

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
