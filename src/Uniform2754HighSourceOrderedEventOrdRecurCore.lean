import Uniform2754HighSourceOrderedEventOrdRecurPosition
import Uniform2754HighSourceOrderedEventOrdRecurEdges

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur.Input
open Finset
noncomputable section
local notation "C" => ZMod 2049
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

variable (a : Input) (root : Bool) (z : C → Cell) (e : C)

theorem scan_of (h : a.checks = true) : a.scan root (size root) = true := by
  simp only [checks,Bool.and_eq_true] at h
  cases root
  · exact h.1.2
  · exact h.1.1

theorem flat_of (h : a.checks = true) : a.flatChecks = true :=
  (Eq.mp (Bool.and_eq_true _ _) h).2

theorem zero_vec : (a.raw root 0).vec = a.base := rfl

theorem zero_flag : a.flag root 0 = .any := by
  cases root <;> simp [flag]

def Here (fb : Bool) (i : C) :=
  a.check fb (z i) (z (i+1)) (z (i+1+1)).flag = true

structure ZoneOK : Prop where
  inside : ∀ i : C, remAt e i < size root → z i = a.raw root (remAt e i)
  tail : ∀ i : C, remAt e i = 1 →
    (z (i+1)).vec = a.base ∧ (z (i+1)).flag = .any ∧ (z (i+1+1)).flag = .any
  boundary : ∀ i : C, remAt e i = size root →
    z i = a.zone root (size root) ∨
    (z i = a.raw root (size root) ∧ a.edge root = true)

theorem zone_here (h : a.checks = true) (g : a.ZoneOK root z e)
    (fb : Bool) (hfb : fb = true → a.busy = true)
    (i : C) (hi : remAt e i ≤ size root) : a.Here z fb i := by
  have hs : 15 ≤ size root := by cases root <;> decide
  obtain ⟨n,hn⟩ : ∃ n, remAt e i = n+1 := ⟨remAt e i-1,by have := rem_bounds e i; omega⟩
  have hb : a.check false (z i) (a.raw root n) (a.flag root (n-1)) = true := by
    have ht := a.scan_at root (a.scan_of root h) n (by omega)
    by_cases he : remAt e i = size root
    · rcases g.boundary i he with hh|⟨hh,ha⟩
      · rw [hh,← he,hn]; exact ht
      · have hh' := (Eq.mp (Bool.and_eq_true _ _) ha).2
        rw [← he,hn] at hh'; rw [hh,← he,hn]
        apply a.replace_next (e' := a.raw root n) hh' (by rw [Nat.add_sub_cancel])
        · rw [Nat.add_sub_cancel]
          exact fun _ h => h
        · exact fun _ _ => rfl
    · rw [g.inside i (by omega),hn]
      simpa only [zone,beq_eq_false_iff_ne.mpr (by omega : n+1 ≠ size root),
        Bool.false_eq_true,if_false] using ht
  have hv : (z (i+1)).vec = (a.raw root n).vec ∧
      (z (i+1)).flag = (a.raw root n).flag ∧ (z (i+1+1)).flag = a.flag root (n-1) := by
    by_cases hn0 : n = 0
    · subst n
      simpa only [raw,zero_flag,Nat.zero_sub,sweep] using g.tail i hn
    have he : remAt e (i+1) = n := by rw [rem_step,if_neg (by omega)]; omega
    rw [g.inside (i+1) (by omega),he]
    refine ⟨rfl,rfl,?_⟩
    by_cases hn1 : n = 1
    · rw [hn1] at he ⊢
      exact (g.tail (i+1) he).2.1.trans (a.zero_flag root).symm
    have he' : remAt e (i+1+1) = n-1 := by rw [rem_step,if_neg (by omega),he]
    rw [g.inside _ (show remAt e (i+1+1) < size root by omega),he']
    rfl
  have hg := a.replace_next (f' := (z (i+1+1)).flag) hb hv.1
    (by rw [hv.2.1]; exact fun _ h => h) (by rw [hv.2.2]; exact fun _ h => h)
  cases fb
  · exact hg
  have hng : (z i).good = false := by
    by_cases he : remAt e i = size root
    · rcases g.boundary i he with hh|⟨hh,_⟩ <;> simp [hh,zone,raw,hfb rfl]
    · simp [g.inside i (by omega),raw,hfb rfl]
  unfold Here
  simpa only [← hng] using a.ignore_price (fb' := true) hg

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur.Input
