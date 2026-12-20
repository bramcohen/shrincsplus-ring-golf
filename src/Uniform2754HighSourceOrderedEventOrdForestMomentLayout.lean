import Uniform2754HighSourceOrderedEventOrdForestMomentBridge
import Uniform2754HighSourceOrderedEventOrdRecurPosition

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment.Input
open Finset
open Date (Aligned)
open Date.Recur (remAt rem_eq rem_step rem_bounds rem_separate)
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
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment.Input

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment.Input
open Finset
open Date (Aligned)
open Date.Recur (remAt rem_eq rem_step rem_bounds rem_separate)
noncomputable section
local notation "C" => ZMod 2049
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

structure Layout (a : Input) where
  pos : Bool → ℕ
  valid : ∀ b, pos b = 0 ∨
    size b < pos b ∧ pos b ≤ size b + 900 ∧ a.met = true ∧ (b = true ∨ a.busy = true)

namespace Layout
variable {a : Input} (d : Layout a) (x t : C)

def fb := a.met && a.busy && d.pos true == 0 && d.pos false == 0

def basic (a : Input) := a.flat a.disc (!a.met)

def endAt (x t : C) (b : Bool) := if b then x+34 else t+1031

def cell (b : Bool) (n : ℕ) : Cell :=
  if n ≤ size b then
    if d.pos b = 0 then a.zone b n else a.raw b n
  else if n < d.pos b then a.scaled b
  else if n = d.pos b then a.anchor b
  else if d.fb && !b && 913 ≤ n && n ≤ 915 then
    {basic a with flag := .kid,good := n == 915}
  else basic a

def grid (i : C) : Cell :=
  let r := remAt (x+34) i
  let w := remAt (t+1031) i
  if r ≤ 969 then d.cell true r else if w ≤ 915 then d.cell false w else basic a

theorem active (hf : Aligned x t) (b : Bool) (i : C)
    (hi : remAt (endAt x t b) i ≤ size b + 900) :
    d.grid x t i = d.cell b (remAt (endAt x t b) i) := by
  have hh := rem_separate hf i
  cases b
  · change remAt (t+1031) i ≤ 915 at hi
    simp [grid,endAt,hi,show ¬remAt (x+34) i ≤ 969 by omega]
  · change remAt (x+34) i ≤ 969 at hi
    simp [grid,endAt,hi]

theorem inside (b : Bool) {n : ℕ} (hn : n < size b) : d.cell b n = a.raw b n := by
  simp [cell,hn.le,zone,show n ≠ size b by omega]

theorem outside (hf : Aligned x t) (b : Bool) (i : C)
    (hi : remAt (endAt x t b) i = 1) :
    d.grid x t (i+1) = basic a ∧ d.grid x t (i+1+1) = basic a := by
  have hp : i = endAt x t b := by
    have h := (rem_eq (endAt x t b) i (by decide : 0 < 2049)).mp hi
    exact (sub_eq_zero.mp (by simpa using h)).symm
  subst i
  obtain ⟨j,hj,hj',he⟩ := hf.1
  have h1 : ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      d.grid x t (endAt x t b + ↑k) = basic a := by
    intro k hk hk'
    have hsame : remAt (endAt x t b) (endAt x t b + ↑k) = 2049-k+1 := by
      apply (rem_eq _ _ (by omega)).mpr
      rw [Nat.cast_sub (by omega),show ((2049:ℕ):C) = 0 by decide]
      ring
    have hc (e : C) (m : ℕ) (hm : 970 ≤ m) (hm' : m < 2049)
        (h : e - (endAt x t b + ↑k) = (m:C)) :
        969 < remAt e (endAt x t b + ↑k) := by
      rw [(rem_eq _ _ hm').mpr h]
      omega
    cases b
    · have h := hc (x+34) (2049+26-(j+k)) (by omega) (by omega) (by
        simp only [endAt,Bool.false_eq_true,if_false]
        rw [Nat.cast_sub (by omega)]
        push_cast
        have hz : (2049:C) = 0 := by decide
        linear_combination -he - hz)
      unfold grid
      simp only [endAt,Bool.false_eq_true,if_false] at *
      split_ifs <;> first | rfl | omega
    · have h := hc (t+1031) (j-(26+k)) (by omega) (by omega) (by
        simp only [endAt,if_true]
        rw [Nat.cast_sub (by omega)]
        push_cast
        linear_combination he)
      unfold grid
      simp only [endAt,if_true] at *
      split_ifs <;> first | rfl | omega
  constructor
  · simpa using h1 1 le_rfl (by decide)
  · rw [add_assoc,one_add_one_eq_two]
    simpa using h1 2 (by decide) le_rfl

theorem zone_ok (hf : Aligned x t) (h : a.checks = true) (b : Bool) :
    a.ZoneOK b (d.grid x t) (endAt x t b) := by
  constructor
  · intro i hi
    rw [d.active x t hf b i (by omega),d.inside b hi]
  · intro i hi
    obtain ⟨h1,h2⟩ := d.outside x t hf b i hi
    rw [h1,h2]; exact ⟨rfl,rfl,rfl⟩
  · intro i hi
    rw [d.active x t hf b i (by omega),hi]
    by_cases hd : d.pos b = 0
    · left; simp [cell,hd]
    right
    refine ⟨by simp [cell,hd],?_⟩
    obtain ⟨_,_,hm,hb⟩ := (d.valid b).resolve_left hd
    have hh := a.flat_of h
    simp only [flatChecks,hm,Bool.not_true,Bool.false_or,Bool.and_eq_true] at hh
    rcases hb with rfl|hy
    · exact hh.2.1
    · cases b
      · simp only [hy,Bool.not_true,Bool.false_or,Bool.and_eq_true] at hh; exact hh.2.2.1
      · exact hh.2.1
end Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment.Input
