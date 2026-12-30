import ReaderPartialProbe2752
import Uniform2752ReaderMiddleSide

/-! PhysicalMenu2752.md, From a live middle request to StableAt. -/
namespace Uniform2754.Compiler.Tape.ReaderService.Account
open Outer.Joint.ExtMeterB.Seed
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Calls.Wire (Ring)
open ShrincsGolf (Sizes)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option exponentiation.threshold 550

structure Request (sz : Sizes) (D : Type) where
  active : Prop
  M : MData D
  hid : History sz → D → Prop
  es : History sz
  ring : Ring

namespace Request
variable {sz : Sizes} {D : Type} (u v : Request sz D)

def graph (p : D × Label) : Prop :=
  u.active ∧ selected u.M u.hid u.es u.ring = some (p.1,encode p.2) ∧ u.hid u.es p.1

def probe : Option (D × Label) :=
  if h : ∃ p, u.graph p then some h.choose else none

theorem probe_iff (p : D × Label) : u.probe = some p ↔ u.graph p := by
  unfold probe
  split
  next h =>
    rw [Option.some.injEq]
    refine ⟨fun e => e ▸ h.choose_spec,fun hp => ?_⟩
    have eq := Option.some.inj (h.choose_spec.2.1.symm.trans hp.2.1)
    exact Prod.ext (congrArg Prod.fst eq) (encode_eq.mp (congrArg Prod.snd eq))
  next h =>
    exact iff_of_false (by simp) (fun hp => h ⟨p,hp⟩)

theorem hit (x : D → Label) (on : u.active) (val : ∀ j, u.M.val j = encode (x j))
    (h : u.M.Hit u.hid u.es u.ring) :
    ∃ j, u.probe = some (j,x j) := by
  unfold MData.Hit at h
  cases e : u.M.kind u.ring <;> rw [e] at h
  · obtain ⟨j,hj,hidden,eq⟩ := h
    refine ⟨j,(u.probe_iff _).mpr ⟨on,?_,hidden⟩⟩
    simp [selected,e,hj,eq,val]
  · rcases h with ⟨left,eq⟩ | ⟨left,right,eq⟩
    · refine ⟨u.M.sel u.ring false,(u.probe_iff _).mpr ⟨on,?_,left.1⟩⟩
      simp [selected,e,left,eq,val]
    · refine ⟨u.M.sel u.ring true,(u.probe_iff _).mpr ⟨on,?_,right.1⟩⟩
      simp [selected,e,left,right,eq,val]
  · exact False.elim h

structure Same : Prop where
  active : v.active
  ring : v.ring = u.ring
  hidden : v.hid v.es = u.hid u.es
  kind : v.M.kind = u.M.kind
  unary : v.M.selU = u.M.selU
  half : v.M.sel = u.M.sel
  excluded : v.M.E = u.M.E

theorem transport (same : u.Same v) (p : D × Label) (hp : u.probe = some p) :
    v.probe = some p := by
  obtain ⟨_,sel,hid⟩ := (u.probe_iff p).mp hp
  refine (v.probe_iff p).mpr ⟨same.active,?_,by rw [same.hidden]; exact hid⟩
  simp only [selected,MData.Elig,same.ring,same.hidden,same.kind,same.unary,
    same.half,same.excluded] at sel ⊢
  exact sel

theorem stable [Fintype D] [DecidableEq D] (E : D → Finset Label)
    (req : (D → Label) → Request sz D)
    (prefixes : ∀ x ∈ box E, ∀ j, (req x).active → (req x).hid (req x).es j →
      ∀ y ∈ box E, (∀ k, k ≠ j → x k = y k) → (req x).Same (req y)) :
    Probe.StableAt E (fun x => (req x).probe) := by
  intro x hx j a hp y hy he
  have facts := ((req x).probe_iff (j,a)).mp hp
  exact transport _ _ (prefixes x hx j facts.1 facts.2.2 y hy he) (j,a) hp

#print axioms probe_iff
#print axioms hit
#print axioms transport
#print axioms stable
end Request
end
end Uniform2754.Compiler.Tape.ReaderService.Account
