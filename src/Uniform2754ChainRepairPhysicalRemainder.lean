import Uniform2754ChainRepairPhysicalQuiet
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest.Physical
open Paths
variable {j t d h : ℕ} {b : Bucket n} {y : Ticket}
variable {xs : List (Cover.Mark (Fin n))}

def prior (k : Fin 3) (y : Ticket) (t : ℕ) (a : Bucket d) :=
  Direct (Event.tapes k a) (Event.path k y) (Event.digits ∘ a) (Event.digits y) t ∨
  Immediate (Event.tapes k a) (Event.path k y) t

theorem residual (e : realization k y j h b xs) (hh : h≤11)
    (first : First (Event.tapes k b) (Event.path k y) (Event.digits ∘ b) (Event.digits y) j)
    (f : Fin d → Fin n) (surj : ∀ u,u∉owners xs → ∃ l,f l=u)
    (before : t < j) (lag : j+xs.length≤t+10) :
    prior k y t (b ∘ f) := by
  have prev := first.2.2.2 t before
  have earlier (u : Fin n)
      (pair : Pair ((Event.path k (b u)).site t) (Sibling (Event.path k y) t)) :
      ∃ l,f l=u :=
    surj u fun hu => (rosterQuiet e hh before lag hu).1 pair
  simp only [prior,Direct,Visited,GoodSend,Immediate,Event.tapes,Function.comp_apply] at prev ⊢
  rcases prev with (⟨u,p⟩|⟨u,p,q⟩)|m
  · rw [Path.follows] at p
    obtain ⟨l,a⟩ := earlier u
      (by unfold Pair;cases r : (Event.path k (b u)).dir t <;> rw [r] at p <;> simp [←p])
    exact Or.inl (Or.inl ⟨l,by rw [a,Path.follows];exact p⟩)
  · have pair : Pair ((Event.path k (b u)).site t) (Sibling (Event.path k y) t) := by
      unfold Pair
      cases r : !(Event.turn (b u) t) <;> rw [r] at p <;> simp [←p]
    obtain ⟨l,a⟩ := earlier u pair
    exact Or.inl (Or.inr ⟨l,by rw [a];exact p,by rw [a];exact q⟩)
  right
  intro c
  obtain ⟨u,p⟩ := m c
  obtain ⟨l,a⟩ := surj u fun hu => (rosterQuiet e hh before lag hu).2 c p
  exact ⟨l,by rw [a];exact p⟩

theorem residualFirst (e : realization k y j h b xs) (hh : h≤11)
    (first : First (Event.tapes k b) (Event.path k y) (Event.digits ∘ b) (Event.digits y) j)
    (f : Fin d → Fin n) (surj : ∀ u,u∉owners xs → ∃ l,f l=u)
    (short : j+xs.length≤10) :
    First (Event.tapes k (b ∘ f)) (Event.path k y)
      (Event.digits ∘ (b ∘ f)) (Event.digits y) j := by
  refine ⟨first.1,?_,?_,fun t m => residual e hh first f surj m (by omega)⟩
  · apply mt _ first.2.1
    rintro (⟨l,p⟩|⟨l,p,q⟩)
    · exact Or.inl ⟨f l,p⟩
    exact Or.inr ⟨f l,p,q⟩
  apply mt _ first.2.2.1
  intro main c
  obtain ⟨l,p⟩ := main c
  exact ⟨f l,p⟩

#print axioms residualFirst
end Forest.Physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

