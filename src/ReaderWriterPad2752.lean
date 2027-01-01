import ReaderSupply2752
import Uniform2752ReaderService

/-! Structural padding on arbitrary service paths. See R9aWriter2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter
open ShrincsGolf
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open ReaderService (pad reads)
open _root_.Alias29.Contest
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1000000
noncomputable section
variable {sz : Sizes} {K : Type} {p : Service sz (K × Coord)}
  {t : Raw sz Bool} {x : K × Coord → Label} {j i : ℕ}

def At (p : Service sz (K × Coord)) (t : Raw sz Bool) (x : K × Coord → Label)
    (j : ℕ) (u : Raw sz Bool) : Prop :=
  ∃ es rel, Run p t x j = ((u,es),rel)

theorem At.ask {q : Query} {k : BitVec 256 → Raw sz Bool}
    (atJ : At p t x j (.ask q k)) : ∃ v, At p t x (j+1) (k v) := by
  obtain ⟨es,rel,e⟩ := atJ
  unfold At
  rw [run_succ,e]
  exact ⟨_,_,_,rfl⟩

theorem At.sign {m : Message} {k : Option (Signature sz) → Raw sz Bool}
    (atJ : At p t x j (.sign m k)) : ∃ v, At p t x (j+1) (k v) := by
  obtain ⟨es,rel,e⟩ := atJ
  unfold At
  rw [run_succ,e]
  exact ⟨_,_,_,rfl⟩

theorem At.done {a : Bool} (atJ : At p t x j (.done a)) (le : j ≤ i) :
    At p t x i (.done a) := by
  induction i, le using Nat.le_induction with
  | base => exact atJ
  | succ i _ ih =>
    obtain ⟨es,rel,e⟩ := ih
    unfold At
    rw [run_succ,e]
    exact ⟨_,_,rfl⟩

theorem At.ofSign {u : Raw sz Bool} (atI : At p t x i u) (sg : IsSign p t x i) :
    ∃ m k, u = Raw.sign m k := by
  obtain ⟨es,rel,e⟩ := atI
  obtain ⟨m,k,es',rel',s⟩ := sg
  exact ⟨m,k,congrArg (fun z : RunState sz (K × Coord) => z.1.1) (e.symm.trans s)⟩

theorem At.block {u : Raw sz Bool} {B : ℕ} (atJ : At p t x j (reads starQuery u B)) :
    At p t x (j+B) u ∧ ∀ b < B, Star p t x (j+b) := by
  induction B generalizing j with
  | zero => exact ⟨atJ,fun b hb => absurd hb (Nat.not_lt_zero _)⟩
  | succ B ih =>
    rw [reads] at atJ
    obtain ⟨_,next⟩ := atJ.ask
    obtain ⟨last,stars⟩ := ih next
    refine ⟨by rwa [show j+B.succ = j+1+B by omega],?_⟩
    rintro (_|b) hb
    · obtain ⟨es,rel,e⟩ := atJ
      exact ⟨es,_,rel,e⟩
    · rw [show j+b.succ = j+1+b by omega]
      exact stars b (by omega)

theorem At.room {u : Raw sz Bool} {B : ℕ} (atJ : At p t x j (pad starQuery B u))
    (le : j ≤ i) (sg : IsSign p t x i) :
    j+B ≤ i ∧ ∀ b < B, Star p t x (i-B+b) := by
  induction u generalizing j with
  | done a =>
    rw [pad] at atJ
    obtain ⟨_,_,bad⟩ := (atJ.done le).ofSign sg
    cases bad
  | ask q k ih =>
    rw [pad] at atJ
    rcases le.eq_or_lt with eq|lt
    · subst i
      obtain ⟨_,_,bad⟩ := atJ.ofSign sg
      cases bad
    obtain ⟨v,next⟩ := atJ.ask
    obtain ⟨lo,stars⟩ := ih v next (by omega)
    exact ⟨by omega,stars⟩
  | sign m k ih =>
    rw [pad] at atJ
    obtain ⟨last,stars⟩ := atJ.block
    rcases lt_trichotomy i (j+B) with lt|eq|gt
    · obtain ⟨es,k',rel,e⟩ := stars (i-j) (by omega)
      rw [Nat.add_sub_of_le le] at e
      have ask : At p t x i (.ask starQuery k') := ⟨es,rel,e⟩
      obtain ⟨_,_,bad⟩ := ask.ofSign sg
      cases bad
    · exact ⟨eq.ge,by rwa [show i-B = j by omega]⟩
    obtain ⟨v,next⟩ := last.sign
    obtain ⟨lo,rest⟩ := ih v next (by omega)
    exact ⟨by omega,rest⟩

theorem pad_room (p : Service sz (K × Coord)) (u : Raw sz Bool)
    (x : K × Coord → Label) (B i : ℕ)
    (sg : IsSign p (pad starQuery B u) x i) :
    B ≤ i ∧ ∀ b < B, Star p (pad starQuery B u) x (i-B+b) := by
  have start : At p (pad starQuery B u) x 0 (pad starQuery B u) := ⟨_,_,rfl⟩
  simpa only [Nat.zero_add] using start.room (Nat.zero_le i) sg

#print axioms At.ask
#print axioms At.sign
#print axioms At.done
#print axioms At.ofSign
#print axioms At.block
#print axioms At.room
#print axioms pad_room
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter
