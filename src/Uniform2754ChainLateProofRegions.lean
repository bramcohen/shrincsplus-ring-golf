import Uniform2754ChainLateProofCanonical
import Uniform2754ChainLateProofSnapshot
import Uniform2754ChainLateProofSelect
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


def generated (v : Population k n j x) (b : Bucket n) :=
  ∃ (h : prior k j x b) (a : Schedule n j) (f : Fin n)
    (s : ∀ i, Exit k x b a (selectedInner a (Event.path k x) f) i),
    (∀ t, selected k x b t.val (a t)) ∧ (∀ i, stopped k x a i (b i) (s i).stopAt) ∧ v = recorded h.1 s

def sound (v : Population k n j x) :=
  ∀ y, history v.H y → ∀ t < j, served k x y t

theorem realize (hn : 0 < n) {b : Bucket n} (h : prior k j x b) :
    ∃ v : Population k n j x, history v.H b ∧ sound v ∧ generated v b := by
  obtain ⟨a,ok⟩ := selectSchedule h
  choose s stop using canonical h ok ⟨0,hn⟩
  exact ⟨recorded h.1 s,fun i => (s i).self,(fun y e t ht => replayAll h.1 s ok e ⟨t,ht⟩),h,a,⟨0,hn⟩,s,ok,stop,rfl⟩

def physicalPop (k : Fin 3) (x : Ticket) (hn : 0 < n) (hj : j<44) (b : Bucket n) :
    Population k n j x :=
  if h : prior k j x b then (realize hn h).choose else coarse k x j hn hj fun _ => none

abbrev Region (n : ℕ) := Bucket n → Prop

variable (k : Fin 3) (hn : 0 < n) (hj : j < 44)
def regions (x : Ticket) : Finset (Region n) :=
  (univ.filter (prior k j x)).image (fun b : Bucket n => history (physicalPop k x hn hj b).H)

theorem regionSpec (x : Ticket) {H : Region n} (m : H ∈ regions k hn hj x) :
    ∃ v : Population k n j x, history v.H = H ∧ sound v ∧ ∃ b, H b ∧ generated v b := by
  obtain ⟨b,hb,rfl⟩ := mem_image.mp m
  have h : prior k j x b := (mem_filter.mp hb).2
  rw [physicalPop,dif_pos h]
  obtain ⟨hit,ok,gen⟩ := (realize hn h).choose_spec
  exact ⟨_,rfl,ok,b,hit,gen⟩

def representative (x : Ticket) (H : Region n) : Population k n j x :=
  if m : H ∈ regions k hn hj x then (regionSpec k hn hj x m).choose
  else coarse k x j hn hj (fun _ => none)

theorem represents (x : Ticket) {H : Region n} (m : H ∈ regions k hn hj x) :
    history (representative k hn hj x H).H = H ∧ sound (representative k hn hj x H) := by
  rw [representative,dif_pos m]
  exact ⟨(regionSpec k hn hj x m).choose_spec.1,(regionSpec k hn hj x m).choose_spec.2.1⟩

theorem builtFrom (x : Ticket) {H : Region n} (m : H ∈ regions k hn hj x) :
    ∃ b, H b ∧ generated (representative k hn hj x H) b := by
  rw [representative,dif_pos m]
  exact (regionSpec k hn hj x m).choose_spec.2.2

theorem regionCover (x : Ticket) (b : Bucket n) (h : prior k j x b) :
    ∃ H ∈ regions k hn hj x, history (representative k hn hj x H).H b := by
  let H := history (physicalPop k x hn hj b).H
  have m : H ∈ regions k hn hj x := mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ b,h⟩)
  refine ⟨H,m,?_⟩
  rw [(represents k hn hj x m).1]
  unfold H physicalPop
  rw [dif_pos h]
  exact (realize hn h).choose_spec.1
#print axioms regionCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
