import Uniform2754LatePrefixErase
import Uniform2754LateSurvivalCensusPattern

/-! The erased trace together with the direction sample determines
the final pattern. No rank data are needed to decode the label. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

namespace Prefix
variable {a : Schedule n j} {b y : Bucket n} {i own : Fin n}

theorem logs_eq (a : Schedule n j) (i : Fin n) (u : ℕ) :
    Logged a i (u+1) ↔ logAt (some ∘ a) i (u+1) := by
  constructor
  · intro h
    cases h with
    | single t z e => exact .inl ⟨t,z,rfl,congrArg some e⟩
    | double t p z e q => exact .inr ⟨t,p,z,rfl,congrArg some e,q⟩
  · rintro (⟨t,z,rfl,e⟩ | ⟨t,p,z,rfl,e,q⟩)
    · exact .single t z (Option.some.inj e)
    · exact .double t p z (Option.some.inj e) q

def reduceAt (k : Fin 3) (x : Ticket) (y : Bucket n) (a : Schedule n j) : Trace n j :=
  Prefix.erase a (fun i => together k x (y i)) (Logged a)

def stop (k : Fin 3) (x : Ticket) (y : Bucket n) (tr : Trace n j) (i : Fin n) :=
  finalDate (seen (together k x (y i)) (logAt tr i)) (j+1)

theorem stop_eq (z : Exit k x b a own i)
    (endAt : stopped k x a i (b i) z.stopAt) (h : z.H (y i)) :
    stop k x y (reduceAt k x y a) i = z.stopAt := by
  obtain ⟨lo,hi,run,last⟩ := replayStop z endAt h
  obtain ⟨start,bound,_⟩ := anchorSpec a i
  exact erased_stop a (fun v => together k x (y v)) (Logged a) (logs_eq a) i
    start bound lo hi run last

def displacement (f : FrameOf) (s : Site) : ℤ :=
  if h : ∃ d : ℤ, -4 ≤ d ∧ d ≤ 4 ∧ f.atSite 0 s d then h.choose else 0

theorem displacement_eq {f : FrameOf} {s : Site} {d : ℤ}
    (lo : -4 ≤ d) (hi : d ≤ 4) (site : f.atSite 0 s d) :
    displacement f s = d := by
  unfold displacement
  have h : ∃ e : ℤ, -4 ≤ e ∧ e ≤ 4 ∧ f.atSite 0 s e := ⟨d,lo,hi,site⟩
  rw [dif_pos h]
  have unique (e : ℤ) (a : -4 ≤ e) (b : e ≤ 4) (c : f.atSite 0 s e) : e = d := by
    unfold FrameOf.atSite Geometry.same at site c
    omega
  exact unique _ h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2

def readLane (k : Fin 3) (j : ℕ) (x y : Ticket) (r : ℕ) : Lane :=
  if r = 0 then .unused else if together k x y r then .follow
  else .gone r (displacement (releaseFrame (Event.path k x) j r) ((Event.path k y).site r))

def decode (k : Fin 3) (x : Ticket) (y : Bucket n) (tr : Trace n j) : Pat n :=
  fun i => readLane k j x (y i) (stop k x y tr i)

theorem decode_eq (hj : j < 44) (s : ∀ i, Exit k x b a own i)
    (ends : ∀ i, stopped k x a i (b i) (s i).stopAt)
    (hy : history (recorded hj s).H y) :
    decode k x y (reduceAt k x y a) = patOf (recorded hj s) := by
  funext i
  have e : (s i).H (y i) := hy i
  unfold decode
  rw [stop_eq (s i) (ends i) e]
  simp only [patOf,recorded,mem_filter,mem_univ,true_and]
  cases hz : s i with
  | unused off clear => simp [readLane,Exit.stopAt,Exit.status]
  | follow same =>
    rw [hz] at e
    have fr : frozen k (j+1) (b i) (y i) := e
    have c : together k x (y i) (j+1) := (fr.1 _ le_rfl).trans same
    simp [readLane,Exit.stopAt,Exit.status,c]
  | gone r d ok latest =>
    rw [hz] at e
    have fr : frozen k r (b i) (y i) := e
    obtain ⟨pos,_,lo,hi,off,site,_⟩ := ok
    have c : ¬together k x (y i) r := fun h => off ((fr.1 _ le_rfl).symm.trans h)
    simp only [readLane, Exit.stopAt, Exit.status, Exit.offset, if_neg (by omega : r ≠ 0),
      if_neg c, if_true, fr.1 r le_rfl, displacement_eq lo hi site]

#print axioms decode_eq
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
