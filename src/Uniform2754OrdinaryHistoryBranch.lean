import Uniform2754OrdinaryHistorySplitThree
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


variable {H : Type} (p : Tapes H) (w : Path) (u : H → ℕ → ℕ) (v : ℕ → ℕ)

def branchHit (h : H) : List Bool → ℕ → Site → Prop
  | [],_,_ => False
  | b::xs,t,x => Pair (p.pos h t) (step x b) ∨ branchHit h xs (t+1) (step x b)

theorem onBranch {n t : ℕ} {x : Site} :
    (Contacts.Joined p n (t+1) x ∨ Sent p t x) ↔
    (∀ ys : List Bool,ys.length=n → ∃ h,Pair (p.pos h t) x ∨ branchHit p h ys (t+1) x) := by
  induction n generalizing t x with
  | zero =>
    constructor
    · intro e _ _
      rw [Contacts.Joined] at e
      obtain ⟨h,g⟩ := suppliedChild p e
      exact ⟨h,Or.inl g⟩
    intro e
    obtain ⟨h,g|g⟩ := e [] rfl
    · exact joinedPair p 0 g
    exact False.elim g
  | succ n ih =>
    rw [Contacts.Joined]
    constructor
    · rintro (e|⟨h,e⟩) ys he
      · cases ys with
        | nil => simp at he
        | cons b ys =>
          obtain ⟨h,g⟩ := ih.mp (e b) ys (by simpa using he)
          exact ⟨h,Or.inr g⟩
      exact ⟨h,Or.inl (e ▸ pairStep _ _)⟩
    intro e
    by_cases s : ∃ h,Pair (p.pos h t) x
    · obtain ⟨h,g⟩ := s
      exact joinedPair p (n+1) g
    left
    intro b
    apply ih.mpr
    intro ys he
    obtain ⟨h,g|g⟩ := e (b::ys) (by simp [he])
    · exact False.elim (s ⟨h,g⟩)
    exact ⟨h,g⟩

theorem branchAll {n t : ℕ} {x : Site} :
    Contacts.Joined p (n+1) t x ↔ ∀ ys : List Bool,ys.length=n+1 → ∃ h,branchHit p h ys t x := by
  rw [Contacts.Joined]
  constructor
  · intro e ys he
    cases ys with
    | nil => simp at he
    | cons b ys => exact (onBranch p).mp (e b) ys (by simpa using he)
  intro e b
  exact (onBranch p).mpr (fun ys he => e (b::ys) (by simp [he]))

theorem prefixPass {i : ℕ} (hi : i<44)
    (h : Direct p w u v i ∨ Immediate p w i) : Valid p w u v i := by
  rcases h with (a|a)|a
  · exact Or.inl (visitedJoined p _ _ _ a)
  · exact Or.inr a
  left
  rw [show 45-i=44-i+1 by omega,Contacts.Joined]
  intro b
  obtain ⟨h,e⟩ := a b
  exact joinedPair p _ e

#print axioms branchAll
#print axioms prefixPass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
