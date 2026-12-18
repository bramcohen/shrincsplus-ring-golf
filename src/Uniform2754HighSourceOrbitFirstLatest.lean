import Uniform2754HighSourceOrbitFirstContract
import Uniform2754HighSourceOrbitFirstFamily
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 2600
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
theorem existsLast (xs : Demand n) (a : Fin n) (u : a ∈ names xs) :
    ∃ z ∈ xs, z.key=a ∧ ∀ b∈xs, b.key=a → b.i ≤ z.i := by
  obtain ⟨x,h⟩ := pick xs a ((nameMembership xs a).mp u)
  let D := xs.toFinset.filter (fun z => z.key=a)
  have m : D.Nonempty := ⟨x,mem_filter.mpr ⟨List.mem_toFinset.mpr h.1,h.2.1⟩⟩
  obtain ⟨z,s,p⟩ := exists_max_image D Mark.i m
  obtain ⟨q,e⟩ := mem_filter.mp s
  exact ⟨z,List.mem_toFinset.mp q,e,fun b hb v =>
    p _ (mem_filter.mpr ⟨List.mem_toFinset.mpr hb,v⟩)⟩

def latest (xs : Demand n) (a : Fin n) : Mark (Fin n) :=
  if h : a∈names xs then (existsLast xs a h).choose else ⟨0,0,a⟩

theorem latestSpec (xs : Demand n) {a : Fin n} (h : a∈names xs) :
    latest xs a ∈ xs ∧ (latest xs a).key=a ∧ ∀ b∈xs, b.key=a → b.i ≤ (latest xs a).i := by
  rw [latest,dif_pos h]
  exact (existsLast xs a h).choose_spec

theorem earlyMark {j : ℕ} {i : Fin 63} {k : Fin 3} {r : Ticket} {y : ℤ} {xs : Demand n}
    (s : xs∈choices n j i k r y) {z : Mark (Fin n)} (m : z∈xs) : z.i < 11 := by
  obtain ⟨b,h,rfl⟩ := mem_image.mp s
  have v := (mem_filter.mp h).2
  rw [sideLists,dif_pos v] at m
  have u := v.2.choose_spec.choose_spec.1
  rcases List.mem_append.mp m with a|a
  · exact (Band.sided u.before z a).1.1
  exact (Band.sided u.after z a).1.1

def markedHistory (H : Family n) (xs : Demand n) (k : Fin 3) (r : Ticket) (j : ℕ) : Family n :=
  fun a x => H a x ∧ ∀ z∈xs, z.key=a → matchesAt k (Event.path k r) j z x

theorem releaseMark {j : ℕ} {i : Fin 63} {k : Fin 3} {r : Ticket} {y : ℤ} {xs : Demand n}
    (s : xs∈choices n j i k r y) (l : j < 26)
    {H : Family n} (vis : ∀ a, Exposed k (j+1) (H a)) (a : Fin n) :
    Exposed k (j+1+(latest xs a).i) (markedHistory H xs k r j a) := by
  refine ((vis a).later (Nat.le_add_right _ _)).both ?_
  intro v hv m x z h b hb e
  have u : a∈names xs := (nameMembership xs a).mpr (e ▸ owns hb)
  have t := (latestSpec xs u).2.2 b hb e
  have hi := earlyMark s hb
  unfold matchesAt
  rw [Wide.start k x v z (by omega) (by omega)]
  exact h b hb e

theorem releaseFresh {j : ℕ} {k : Fin 3} {r : Ticket} {xs : Demand n}
    {H : Family n} (vis : ∀ a, Exposed k (j+1) (H a)) {a : Fin n} (m : a∉names xs) :
    Exposed k (j+1) (markedHistory H xs k r j a) := by
  refine (vis a).both ?_
  intro v hv n x z h b hb e
  exact False.elim (m ((nameMembership xs a).mpr (e ▸ owns hb)))
#print axioms releaseMark
#print axioms releaseFresh
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
