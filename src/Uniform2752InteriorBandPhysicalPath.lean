import Uniform2752InteriorBandFanoutSum
import Uniform2752InteriorBandJointPath
import Uniform2752InteriorBandStart

/-! Compare actual columns with a bound on the 16 suffix codes.
An ordinary destination before the first marker transport window
can use any path because the marker weights vanish there. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns.Fanout
open BandSites Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

def initial (g : Bool) (z : ℤ) : Prop :=
  if g then 512 ≤ z ∧ z ≤ 2048 else 1024 ≤ z ∧ z ≤ 1536

def path (z : ℤ) (code : Fin 16) (pair : Bool) (n : ℕ) :=
  if n = 9 then (if pair then (z-384)%2049 else z)
  else Target.pathAt z code (n-10)

structure Bounds (A : ℕ → Prices) (g : Bool) (J : ℚ) (F : ℕ → ℚ) : Prop where
  short : ∀ z, initial g z → ∀ code pair, joint A g (path z code pair) ≤ J
  long : ∀ n ∈ Ico 14 20, ∀ z : ℤ, 0 ≤ z → z ≤ 2048 → linear (A n) n z ≤ F n

theorem vanishes {A : Prices} (zero : ∀ i : Fin 8, A ⟨2+i.val,by omega⟩ = 0)
    (n : ℕ) (z : ℤ) : linear A n z = 0 := by
  exact sum_eq_zero fun i _ => by rw [zero i,zero_mul]

def relative (w : Target) (b : Site) := w.relative b.role.date b.point.val

def Ready (w : Target) (j : Slot) (b : Site) (A : ℕ → Prices) : Prop :=
  w.Realizes j b ∧
  (b.role = .guard → ∃ z : ℤ, 512 ≤ z ∧ z ≤ 1537 ∧
    Geometry.same b.point.val ((w.pos b.role.date).val + z)) ∧
  ∀ n ∈ Ico 10 14, b.role.date < n ∨ b.role.date < j.val+10 →
    ∀ i : Fin 8, A n ⟨2+i.val,by omega⟩ = 0

variable {w : Target} {j : Slot} {b : Site} {A : ℕ → Prices}

theorem choose_path (h : Ready w j b A) :
    ∃ z code pair, initial (decide (b.role = .guard)) z ∧
      joint A (decide (b.role = .guard)) (relative w b) =
        joint A (decide (b.role = .guard)) (path z code pair) := by
  let g := decide (b.role = .guard)
  let s := b.role.date
  let start := w.start s b.point.val
  let z := if s < j.val+10 ∧ ¬g then (1024:ℤ) else start
  have init : initial g z := by
    by_cases guard : b.role = .guard
    · have hs : 9 ≤ s := by unfold s; rw [guard,Role.date]; decide
      simpa [initial,z,g,guard,start] using w.guard_start s b.point.val hs (h.2.1 guard)
    by_cases lt : s < j.val+10
    · norm_num [initial,z,g,guard,lt]
    simpa [initial,z,g,guard,lt,start,s] using w.normal h.1 (not_lt.mp lt) guard
  obtain ⟨code,guardPair,steps⟩ := w.joint s b.point.val
  obtain ⟨pair,eq⟩ : ∃ pair, relative w b 9 = path start code pair 9 := by
    rcases guardPair with left|right
    · exact ⟨false,left⟩
    exact ⟨true,right⟩
  refine ⟨z,code,pair,init,?_⟩
  unfold joint
  apply congrArg₂ (· + ·)
  · split
    · rename_i hg
      have e : z = start := if_neg (fun bad => bad.2 hg)
      rw [e,eq]
    rfl
  refine sum_congr rfl fun n hn => ?_
  by_cases skip : s < n ∨ s < j.val+10
  · rw [vanishes (h.2.2 n hn skip),vanishes (h.2.2 n hn skip)]
  obtain ⟨lo,hi⟩ := mem_Ico.mp hn
  have e : z = start := if_neg (fun bad => skip (Or.inr bad.1))
  have atN := steps (n-10) (by omega) (by omega)
  rw [show 10+(n-10) = n by omega] at atN
  rw [e,path,if_neg (by omega : n ≠ 9)]
  exact congrArg (linear (A n) n) atN

#print axioms choose_path
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Columns.Fanout
