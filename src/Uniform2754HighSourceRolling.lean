import Uniform2754OrdinaryHistoryProbeCenterPhysical
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

structure Census where
  centers : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq, Repr

def Census.load (s : Census) := s.centers+s.a+s.b+s.c+s.d
abbrev Table := Census → ℚ
def terminal (k h : ℕ) : Census := ⟨k,0,h,0,0⟩
def good (T : Table) := ∀ s, 0≤T s

abbrev Rates := List (ℚ × ℚ)
def unspent (x : ℚ × ℚ) : ℚ × ℚ := (x.1+12*x.2,x.2)
def ok (L : Rates) := ∀ a ∈ L,0 ≤ a.1 ∧ 0 ≤ a.2

theorem unspentLow {L : Rates} (low : ok L) : ok (L.map unspent) := by
  intro y h
  obtain ⟨x,a,rfl⟩ := List.mem_map.mp h
  have w := low x a
  exact ⟨add_nonneg w.1 (mul_nonneg (by norm_num) w.2),w.2⟩

theorem retire (L : Rates) (low : ok L) (F : ℕ → ℚ) (pos : ∀ i,0≤F i) (i : ℕ) :
    Signed.mix L F i ≤ Signed.mix (L.map unspent) F i ∧ 0 ≤ Signed.mix L F i := by
  induction L generalizing i with
  | nil => exact ⟨le_rfl,pos i⟩
  | cons a L ih =>
    have e := low a (by simp)
    have g : ok L := fun b hb => low b (by simp [hb])
    have x := ih g i
    have y := ih g (i+1)
    simp only [Signed.mix,List.map_cons,unspent]
    refine ⟨add_le_add ?_ (mul_le_mul_of_nonneg_left y.1 e.2),
      add_nonneg (mul_nonneg e.1 x.2) (mul_nonneg e.2 y.2)⟩
    have q : a.1 ≤ a.1+12*a.2 := le_add_of_nonneg_right (mul_nonneg (by norm_num) e.2)
    exact mul_le_mul q x.1 x.2 (e.1.trans q)

def ordered (T : Table) (k : ℕ) (L : Rates) :=
  Signed.mix L (fun h => (h.factorial:ℚ)*T (terminal k h)) 0

theorem transfer (T : Table) (pos : good T) (k : ℕ) (L : Rates) (low : ok L)
    (F : ℕ → ℚ) (cap : ∀ h, h ≤ L.length → F h ≤ (h.factorial:ℚ)*T (terminal k h)) :
    Signed.mix L F 0 ≤ ordered T k (L.map unspent) := by
  have a := Signed.mixLe L low 0 (fun h _ b => cap h (by simpa using b))
  exact a.trans (retire L low _ (fun i => mul_nonneg (by positivity) (pos _)) 0).1
#print axioms transfer
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
