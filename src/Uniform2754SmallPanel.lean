import Uniform2754ChainCompactEndLayout
import Uniform2754ChainCompactFullSplit
namespace Uniform2754.Small.Panel
open Finset Alias29.Radix ChainCompact ChainCompact.Full
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option exponentiation.threshold 200000
abbrev word (f : ℕ → ℕ) := encode (2^1536) 66 f

structure Price where
  value : ℕ
  limit : ℕ

def Carries (v : Price) (f : ℕ → ℕ) :=
  v.value = word f ∧ ∀ i < 66, f i ≤ v.limit

def flat (x : ℕ) : Price := ⟨x * End.assemble 1536 (fun _ => 1) 66,x⟩
def plus (x y : Price) : Price := ⟨x.value+y.value,x.limit+y.limit⟩
def scale (k : ℕ) (x : Price) : Price := ⟨k*x.value,k*x.limit⟩
def total (n : ℕ) (f : ℕ → Price) : Price :=
  ⟨End.sumN n (fun i => (f i).value),End.sumN n (fun i => (f i).limit)⟩
def mix (m w : ℕ) (a b : Price) : Price :=
  if m=0 ∨ w=0 then scale End.F a else if w=m then scale End.F b else
  scale (End.F/m) (plus (scale (m-w) a) (scale w b))

theorem constant (x : ℕ) : Carries (flat x) (fun _ => x) := by
  refine ⟨?_,fun _ _ => le_rfl⟩
  simp only [flat,End.assemble_eq,word,encode,mul_sum,one_mul]

theorem add {x y : Price} {f g : ℕ → ℕ} (hx : Carries x f) (hy : Carries y g) :
    Carries (plus x y) (fun i => f i + g i) := by
  refine ⟨?_,fun i hi => Nat.add_le_add (hx.2 i hi) (hy.2 i hi)⟩
  simp only [plus,hx.1,hy.1,word,encode,add_mul,sum_add_distrib]

theorem times (k : ℕ) {x : Price} {f : ℕ → ℕ} (hx : Carries x f) :
    Carries (scale k x) (fun i => k*f i) := by
  refine ⟨?_,fun i hi => Nat.mul_le_mul_left _ (hx.2 i hi)⟩
  simp only [scale,hx.1,word,encode,mul_sum,mul_assoc]

theorem summed {n : ℕ} {v : ℕ → Price} {f : ℕ → ℕ → ℕ}
    (h : ∀ j ≤ n, Carries (v j) (f j)) :
    Carries (total n v) (fun i => End.sumN n (fun j => f j i)) := by
  constructor
  · simp only [total,Clip.sum_eq,word,encode,sum_mul]
    rw [sum_comm (s:=range 66)]
    exact sum_congr rfl fun j hj => (h j (by simpa using hj)).1
  · intro i hi
    simp only [total,Clip.sum_eq]
    exact sum_le_sum fun j hj => (h j (by simpa using hj)).2 i hi

theorem blend (m w : ℕ) {x y : Price} {f g : ℕ → ℕ} (hx : Carries x f) (hy : Carries y g) :
    Carries (mix m w x y) (fun i => End.line m w (f i) (g i)) := by
  unfold mix End.line
  split_ifs
  · exact times _ hx
  · exact times _ hy
  · exact times _ (add (times _ hx) (times _ hy))

def weigh (c : Selection.Rates) (w cap : ℕ) (v : ℕ → ℕ → Price) :=
  total (min c.h cap) fun l => scale (c.h.choose l) <|
    total (min w (cap-l)) fun a => total (min (c.n-w) (cap-l-a)) fun b =>
      scale (w.choose a * 2^a * (c.n-w).choose b * c.p^b * c.d^(c.N-b)) (v l (a+b))

theorem weighed (c : Selection.Rates) (w cap : ℕ) {v : ℕ → ℕ → Price} {f : ℕ → ℕ → ℕ → ℕ}
    (h : ∀ l t, Carries (v l t) (fun i => f i l t)) :
    Carries (weigh c w cap v) (fun i => Clip.clipped c w cap (f i)) := by
  unfold weigh Clip.clipped Clip.short
  apply summed
  intro l _
  apply times
  apply summed
  intro a _
  apply summed
  intro b _
  exact times _ (h _ _)

#print axioms weighed
end Uniform2754.Small.Panel
