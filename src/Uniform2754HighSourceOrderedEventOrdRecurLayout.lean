import Uniform2754HighSourceOrderedEventOrdRecurCore

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur.Input
open Finset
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
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur.Input
