import Uniform2754HighSourceOrderedEventOrdForestMomentLines

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment
open Finset
noncomputable section
local notation "C" => ZMod 2049
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

namespace Input
variable (a : Input) (fb : Bool) (z : C → Cell)

def table : Table where
  u := a.u
  xi := a.xi
  lam := a.L
  credit := a.k
  kap := a.k
  cap := a.cap
  bg := a.bg
  q := a.q
  rate := a.rate
  root := a.extra
  disc := 1
  near i := (z i).near
  boost i := (z i).boost
  allow i k r n m := (z i).allows k r ∧ (z (i+1)).flag.ok n ∧ (z (i+1+1)).flag.ok m
  bad := univ.filter fun i => ¬ (z i).good
  vec i := (z i).vec
  bE := a.be
  bO := a.bo
  cost := a.cost fb
  force := a.forced

def Grid := ∀ i : C, a.check fb (z i) (z (i+1)) (z (i+1+1)).flag = true

theorem localChecks (g : a.Grid fb z) (i : C) :
    0 < (z i).boost ∧ (∀ j n, (a.table fb z).End i j n) ∧
    (∀ k r n m, (a.table fb z).allow i k r n m →
      a.link fb (z i) (z (i+1)) k r n m = true) := by
  have h := g i
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,both_iff] at h
  refine ⟨h.1.1,?_,?_⟩
  · intro j n
    have hv := h.1.2 j n
    simp only [finish,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,
      Bool.not_eq_true'] at hv
    refine ⟨hv.1.1,hv.1.2.1,hv.1.2.2,?_⟩
    intro hg
    have ht : (z i).good = true := by simpa [table] using hg
    exact hv.2.resolve_left (by simp [ht])
  · intro k r n m hl
    obtain ⟨hk,hn,hm⟩ := hl
    have ht := h.2 k r
    simp only [hk, Bool.not_true, Bool.false_or,both_iff] at ht
    have ht' := ht n
    simp only [hn,Bool.not_true,Bool.false_or,both_iff] at ht'
    simpa only [hm,Bool.not_true,Bool.false_or] using ht' m


theorem linked (g : a.Grid fb z) (i : C) (k r n m : Bool)
    (hl : (a.table fb z).allow i k r n m)
    (s : Table) (he : s = {a.table fb z with boost := s.boost})
    (hw : s.weight i k r n = a.weight (z i) k r n) : s.Local i k r n m := by
  have h := (a.localChecks fb z g i).2.2 k r n m hl
  simp only [link,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  unfold Table.Local
  rw [hw,he]
  refine ⟨h.1,?_⟩
  intro hg
  have ht : (z i).good = true := by simpa [table] using hg
  exact h.2.resolve_left (by simp [ht])

theorem ranges :
    0 ≤ a.u ∧ a.u ≤ 1 ∧ 1 ≤ a.xi ∧ 1 ≤ a.k ∧ 1 ≤ a.L ∧ a.k ≤ a.L := by
  have h : ∀ i : Fin 15, let p : Input := ⟨i,false,0⟩; 0 ≤ p.u ∧ p.u ≤ 1 ∧ 1 ≤ p.xi ∧ 1 ≤ p.k ∧ 1 ≤ p.L ∧ p.k ≤ p.L := by
    decide +kernel
  exact h a.date

def make (g : a.Grid fb z) (rates : (a.table fb z).Rates)
    (disc : ∀ i, (z i).disc = 1) : Cert where
  toTable := a.table fb z
  u0 := a.ranges.1
  u1 := a.ranges.2.1
  xi1 := a.ranges.2.2.1
  lam1 := a.ranges.2.2.2.2.1
  credit1 := a.ranges.2.2.2.1
  rates := rates
  positive i := (a.localChecks fb z g i).1
  ends i := (a.localChecks fb z g i).2.1
  checks i k r n m h := a.linked fb z g i k r n m h _ rfl
    (by simp only [Table.weight,table,weight,disc])

def model (g : a.Grid fb z) (rates : (a.table fb z).Rates)
    (d0 : 0 < a.disc) (d1 : a.disc ≤ 1) (mask : Finset C)
    (disc : ∀ i, (z i).disc = if i ∈ mask then a.disc else 1) : Arc.Model where
  s := a.table fb z
  mask := mask
  d := a.disc
  u0 := a.ranges.1
  u1 := a.ranges.2.1
  xi1 := a.ranges.2.2.1
  lam1 := a.ranges.2.2.2.2.1
  credit1 := a.ranges.2.2.2.1
  rates := rates
  one := rfl
  d0 := d0
  d1 := d1
  pos i := (a.localChecks fb z g i).1
  ends i := (a.localChecks fb z g i).2.1
  checks i k r n m h := by
    apply a.linked fb z g i k r n m h _ rfl
    simp only [Table.weight,table,weight,disc]
    by_cases hi : i ∈ mask <;> cases k <;> cases r <;> cases n <;> simp [hi]; ring

end Input
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment.Input
open Finset
noncomputable section
local notation "C" => ZMod 2049
set_option maxHeartbeats 1000000

variable (a : Input)

theorem scan_at (root : Bool) {len : ℕ} (h : a.scan root len = true)
    (n : ℕ) (hn : n < len) :
    a.check false (a.zone root (n+1)) (a.raw root n) (a.flag root (n-1)) = true := by
  induction len with
  | zero => omega
  | succ m ih =>
    rw [scan,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with e|l
    · exact e.symm ▸ h.1
    · exact ih h.2 l

/-- Only the endpoint of the current cell contributes to the cut charge. -/
theorem replace_next {fb : Bool} {c e e' : Cell} {f : Flag}
    (h : a.check fb c e f = true) (hv : e'.vec = e.vec)
    (he : ∀ j, e'.flag.ok j = true → e.flag.ok j = true)
    {f' : Flag} (hf : ∀ j, f'.ok j = true → f.ok j = true) :
    a.check fb c e' f' = true := by
  simp only [check,Bool.and_eq_true,both_iff] at h ⊢
  refine ⟨h.1,fun k r => ?_⟩
  by_cases b : c.allows k r = true
  · have t := h.2 k r
    simp only [b,Bool.not_true,Bool.false_or,both_iff] at t ⊢
    intro n
    by_cases en : e'.flag.ok n = true
    · have t' := t n
      simp only [en,he n en,Bool.not_true,Bool.false_or,both_iff] at t' ⊢
      intro m
      by_cases fn : f'.ok m = true
      · simpa only [fn,hf m fn,Bool.not_true,Bool.false_or,link,hv] using t' m
      · simp [fn]
    · simp [en]
  · simp [b]

theorem ignore_price {c e : Cell} {f : Flag} {fb fb' : Bool}
    (h : a.check fb c e f = true) :
    a.check fb' { c with good := false } e f = true := by
  simp only [check,Bool.and_eq_true,both_iff] at h ⊢
  refine ⟨⟨h.1.1,fun j n => ?_⟩,fun k r => ?_⟩
  · have hv := h.1.2 j n
    simp only [finish,Bool.and_eq_true] at hv
    simpa [finish] using hv.1
  · have ht := h.2 k r
    simp only [Bool.or_eq_true,both_iff,link,Bool.and_eq_true] at ht ⊢
    rcases ht with t | t
    · exact .inl t
    right
    intro n
    rcases t n with t | t
    · exact .inl t
    right
    intro m
    rcases t m with u | u
    · exact .inl u
    exact .inr ⟨u.1,by simp⟩

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment.Input
