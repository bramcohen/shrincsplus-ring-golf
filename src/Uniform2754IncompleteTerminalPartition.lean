import Uniform2754IncompleteTerminalOwner
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
namespace Terminal
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}
open Partial
variable {j : ℕ} {xs : List (Mark (Fin n))} {i : Fin n}

def ordinary (B : ℕ) (k : Fin 3) (r x : Ticket) :=
  ∃ j, B ≤ j ∧ j < 44 ∧ Reentry.event (Event.path k x) (Event.path k r) j ≠ .silent

def fresh (k : Fin 3) (r x : Ticket) :=
  Affects (Event.terminal k x) (Event.terminal k r) ∧
    (Event.path k x).site 44 ≠ (Event.path k r).site 44

theorem directActive {x : Ticket} (lo : B ≤ j) (hi : j < 44) (d : directBit k r x j) :
    ordinary B k r x := by
  refine ⟨j,lo,hi,?_⟩
  have hit : step ((Event.path k x).site j) ((Event.path k x).dir j) = Sibling (Event.path k r) j ∨
      step ((Event.path k x).site j) (!((Event.path k x).dir j)) = Sibling (Event.path k r) j := by
    rcases d with ⟨_,v⟩ | ⟨_,v,_⟩
    · left
      rw [←(Event.path k x).follows]
      exact v
    exact Or.inr v
  unfold Sibling at hit
  unfold Reentry.event emit
  split_ifs <;> intro h <;> cases h
  tauto

theorem guardCase {x : Ticket} {a : Fin 4} (stop : B < 44)
    (g : probe k B r x (.last a)) : ordinary B k r x ∨ fresh k r x := by
  by_cases eq : (Event.path k x).site 44 = (Event.path k r).site 44
  · left
    refine ⟨43,by omega,by decide,?_⟩
    have live : (Reentry.event (Event.path k x) (Event.path k r) 43).live = true := by
      rw [eventCarry,Reentry.event,startEq]
      exact eq
    intro h
    rw [h] at live
    contradiction
  right
  refine ⟨?_,eq⟩
  change Masks.supplies _ _ a at g
  unfold Masks.supplies at g
  unfold Affects
  split_ifs at g
  · exact .inr (.inl g)
  · exact .inr (.inr (.inl g))
  exact g.imp_right fun h => .inr (.inr ⟨_,h⟩)

theorem freshQuietAt {x : Ticket} (lo : 36 ≤ B) (f : fresh k r x) :
    ¬ ordinary B k r x := by
  rintro ⟨j,l,h,v⟩
  have quiet := allQuiet (a:=Event.path k x) (w:=Event.path k r)
    (c:=col x) (b:=col r) f.1 f.2
  have eq := quiet.2 (j-36) (by omega)
  rw [slot,Nat.add_sub_of_le (by omega : 36 ≤ j)] at eq
  exact v eq

theorem repairQuiet (lo : 36 ≤ B) (lj : B ≤ j) (hj : j < 44) (h : repair k r b j xs)
    {m : Mark (Fin n)} (hm : m ∈ xs) : ¬ordinary B k r (b m.key) := by
  rintro ⟨a,l,u,v⟩
  obtain ⟨d,small,bound,x,edge,p⟩ := outsideRepair (by omega) hj h hm
  rw [Nat.add_sub_of_le (by omega : 36 ≤ j)] at p
  rcases le_or_gt a j with le|gt
  · exact v (priorSilent p small le (by omega))
  exact v (afterSilent p small edge gt (by omega))

#print axioms guardCase
#print axioms repairQuiet
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
