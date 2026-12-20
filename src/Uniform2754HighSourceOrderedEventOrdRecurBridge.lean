import Uniform2754HighSourceOrderedEventOrdRecurCell
import Uniform2754HighSourceOrderedEventOrdLocalSlice

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur
open Finset
noncomputable section
local notation "C" => ZMod 2049
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

namespace Input
variable (a : Input) (fb : Bool) (z : C → Cell)

def table : Table where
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

def make (g : a.Grid fb z) (rates : (a.table fb z).Rates)
    (disc : ∀ i, (z i).disc = 1) : Cert where
  toTable := a.table fb z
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
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur
