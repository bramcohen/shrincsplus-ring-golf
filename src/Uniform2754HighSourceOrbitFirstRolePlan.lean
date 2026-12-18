import Uniform2754HighSourceOrbitFirstRoleCover
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

variable {s : Finset Spot}

def schedule (a : ↥s ↪ Fin n) (i : Fin n) : Option Spot :=
  if e : ∃ z,a z=i then some e.choose.val else none

theorem scheduleIff (a : ↥s ↪ Fin n) (i : Fin n) (z : Spot) :
    schedule a i=some z ↔ ∃ p : ↥s, a p=i ∧ p.val=z := by
  unfold schedule
  split
  · rename_i h
    rw [Option.some.injEq]
    refine ⟨fun e => ⟨_,h.choose_spec,e⟩,?_⟩
    rintro ⟨p,e,rfl⟩
    exact congrArg Subtype.val (a.injective (h.choose_spec.trans e.symm))
  rename_i h
  exact ⟨fun e => by contradiction,fun ⟨p,e,_⟩ => (h ⟨p,e⟩).elim⟩

theorem scheduleTime (a : ↥s ↪ Fin n) {u : ℕ} (sub : s⊆slotsHere g u) (i : Fin n) :
    stamp (schedule a) i≤u := by
  unfold stamp
  cases e : schedule a i with
  | none => exact Nat.zero_le _
  | some z =>
     obtain ⟨p,_,rfl⟩ := (scheduleIff a i z).mp e
     exact ((slotsMem _).mp (sub p.property)).1.le

theorem serve {b : Bucket n} {A : Family n} (hb : history A b)
    (c : licensed f (Event.tapes k b) t g s) :
    ∃ a : ↥s ↪ Fin n, history (held k f t g A (schedule a)) b := by
  obtain ⟨a,h⟩ := c
  refine ⟨a,fun i => ⟨hb i,?_⟩⟩
  intro z e
  obtain ⟨p,rfl,rfl⟩ := (scheduleIff a i z).mp e
  exact h p

theorem frameStable {j : ℕ} (l : j<46) (k : Fin 3) (r : Ticket) :
    Exposed k (j+1) (fun x => firstFrame k x j = firstFrame k r j) := by
  intro v hv m x b e
  have d := Wide.before x v b (t:=j) hv l
  have u := Wide.start k x v b (t:=j) (by omega) (by omega)
  have a : (Event.path k (Wide.replace x v b)).dir j=(Event.path k x).dir j := d
  unfold firstFrame Sibling
  rw [u,a]
  exact e

theorem earlier {j : ℕ} {b : Bucket n} {A : Family n} {xs : Demand n}
    (hb : history A b) (e : firstFrame k x j = firstFrame k r j)
    (h : shape k (Event.path k x) j xs b) :
    history (markedHistory A xs k r j) b := by
  intro i
  refine ⟨hb i,?_⟩
  intro z m eq
  subst i
  unfold matchesAt
  change (firstFrame k r j).atSite _ _ _
  rw [←e]
  exact h z m
#print axioms serve
#print axioms frameStable
#print axioms earlier
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
