import Uniform2754ChainThreeNamedPoly
import Alias29Geometry
import Mathlib.Tactic.IntervalCases

/-!
Statement and proofs; built by the lead before landing.

New module (no old counterpart). Three-grid brief **NamedPrice**, geometry layer
(`docs/reduction/ThreeGridLeanPlan.md`, NamedPrice row; `docs/reduction/Uniform2754WorkerThreeFirstUse.md`
§3 "Named roles"; script `Uniform2754WorkerThreeFirstUse.py`, `overlaps`, `destinations`, `hits`,
`profile`, `check_sites`). The arithmetic layer is `Uniform2754ChainThreeNamedPoly`.

* The site test, transcribed from the script. `overlaps` is circular interval overlap modulo
  2049. `dest y h date` is the sibling-frame interval of one marker date, with `−1024` written
  as `+1025` so that everything stays in ℕ. `destinations` adds `y+1024` of length 2. `roleHit`
  is `2048/2^(h−lag)` if the role's interval `[ξ 2^(h−lag), (ξ+1) 2^(h−lag))` meets a
  destination, else 0. `laneCap Y f r` is the maximum of 1 and `roleHit (Y >> (12−h)) h f r`
  over `h = f+4, …, 12`, the script's `profile` lane `f = 0, 4, 8`.
* `capsEq`: for every 12-bit target `Y` and role `r`, the three lane caps are
  `capB`/`capC`/`capD` of `NamedPoly` at `classOf Y`, the class of its top eight bits. It is
  checked by the kernel (`decide`) in 16 chunks of 256 targets. So the caps that `NamedPoly`
  averages are exactly the script's site test.
* Meaning of a miss (`missSound`): when `roleHit = 0` and the width is at most 2048, no point
  of any destination is reached from the role site `ξ` in `h − lag` steps (`Geometry.reaches`).
  `overlapsSound` is the circular-interval fact behind it.
* Meaning of a destination (`destOrient`): a site lies in the interval of marker date `date`
  exactly when its orientation (`Geometry.orient`) in the frame of the sibling `(y >> a) xor 1`,
  `a = h − 1 − date`, is the alternate `1024 + x` with `0 ≤ x ≤ 2^a / 2`. This is the script's
  `check_sites` enumeration.
* `capGe`: `laneCap` bounds every `roleHit` it maximises, and is at least 1.

Not in this module: that every helper and marker of the physical record lies at these sites.
That is the orientation and sibling-frame argument of FirstUse §3, and NamedPrice uses it.
No hypotheses.
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
namespace NamedSites
open Short2755.Primary.RootGame.Alias29.Geometry
set_option Elab.async false

/-- Circular overlap of `[x, x+size)` and `[y, y+width)` modulo 2049 (script `overlaps`). -/
def overlaps (x size y width : ℕ) : Bool :=
  decide ((y % 2049 + 2049 - x % 2049) % 2049 < size) ||
    decide ((x % 2049 + 2049 - y % 2049) % 2049 < width)

/-- One marker date: the sibling-frame interval `(start, length)`; `−1024` written as `+1025`. -/
def dest (y h date : ℕ) : ℕ × ℕ :=
  let n := 2 ^ (h - date - 1)
  let top := y - y % (2 * n)
  if y / n % 2 = 1 then (top + 1024, n / 2 + 1) else (top + 2 * n - 1 + 1025 - n / 2, n / 2 + 1)

/-- Script `destinations`. -/
def destinations (y h first : ℕ) : List (ℕ × ℕ) :=
  (y + 1024, 2) :: ((List.range h).filter fun date => decide (max first (h - 9) ≤ date)).map (dest y h)

/-- Script `ROLES`: far 0, far 1, middle, near 0, near 1. -/
def rolePos : Fin 5 → ℕ := ![1026, 1028, 1027, 2, 4]
def roleLag : Fin 5 → ℕ := ![0, 1, 1, 1, 2]

/-- Script `hits`, one role. -/
def roleHit (y h first : ℕ) (r : Fin 5) : ℕ :=
  let width := 2 ^ (h - roleLag r)
  if (destinations y h first).any (fun s => overlaps (rolePos r * width) width s.1 s.2) then
    2048 / width else 0

/-- Script `profile`, one lane (`first = 0, 4, 8` for B, C, D), one role. -/
def laneCap (Y first : ℕ) (r : Fin 5) : ℕ :=
  (List.range' (first + 4) (9 - first)).foldl (fun m h => max m (roleHit (Y / 2 ^ (12 - h)) h first r)) 1

/-- The class of a 12-bit target by its top eight bits. -/
def classOf (Y : ℕ) : Fin 9 := NamedPoly.classIdx ⟨Y / 16 % 256, Nat.mod_lt _ (by decide)⟩

def capsAt (Y : ℕ) (r : Fin 5) : Prop :=
  laneCap Y 0 r = NamedPoly.capB (classOf Y) r ∧
    laneCap Y 4 r = NamedPoly.capC (classOf Y) r ∧
    laneCap Y 8 r = NamedPoly.capD (classOf Y) r

theorem chunk0 : ∀ Y < 256, ∀ r : Fin 5, capsAt (256*0+Y) r := by
  unfold capsAt; decide +kernel

theorem chunk1 : ∀ Y < 256, ∀ r : Fin 5, capsAt (256*1+Y) r := by
  unfold capsAt; decide +kernel

theorem chunk2 : ∀ Y < 256, ∀ r : Fin 5, capsAt (256*2+Y) r := by
  unfold capsAt; decide +kernel

theorem chunk3 : ∀ Y < 256, ∀ r : Fin 5, capsAt (256*3+Y) r := by
  unfold capsAt; decide +kernel

theorem chunk4 : ∀ Y < 256, ∀ r : Fin 5, capsAt (256*4+Y) r := by
  unfold capsAt; decide +kernel

theorem chunk5 : ∀ Y < 256, ∀ r : Fin 5, capsAt (256*5+Y) r := by
  unfold capsAt; decide +kernel

theorem chunk6 : ∀ Y < 256, ∀ r : Fin 5, capsAt (256*6+Y) r := by
  unfold capsAt; decide +kernel

theorem chunk7 : ∀ Y < 256, ∀ r : Fin 5, capsAt (256*7+Y) r := by
  unfold capsAt; decide +kernel

theorem chunk8 : ∀ Y < 256, ∀ r : Fin 5, capsAt (256*8+Y) r := by
  unfold capsAt; decide +kernel

theorem chunk9 : ∀ Y < 256, ∀ r : Fin 5, capsAt (256*9+Y) r := by
  unfold capsAt; decide +kernel

theorem chunk10 : ∀ Y < 256, ∀ r : Fin 5, capsAt (256*10+Y) r := by
  unfold capsAt; decide +kernel

theorem chunk11 : ∀ Y < 256, ∀ r : Fin 5, capsAt (256*11+Y) r := by
  unfold capsAt; decide +kernel

theorem chunk12 : ∀ Y < 256, ∀ r : Fin 5, capsAt (256*12+Y) r := by
  unfold capsAt; decide +kernel

theorem chunk13 : ∀ Y < 256, ∀ r : Fin 5, capsAt (256*13+Y) r := by
  unfold capsAt; decide +kernel

theorem chunk14 : ∀ Y < 256, ∀ r : Fin 5, capsAt (256*14+Y) r := by
  unfold capsAt; decide +kernel

theorem chunk15 : ∀ Y < 256, ∀ r : Fin 5, capsAt (256*15+Y) r := by
  unfold capsAt; decide +kernel

/-- The script's site test gives exactly the `NamedPoly` caps. -/
theorem capsEq : ∀ Y < 4096, ∀ r : Fin 5, capsAt Y r := by
  intro Y hY r
  have e : Y = 256 * (Y / 256) + Y % 256 := (Nat.div_add_mod Y 256).symm
  have m : Y % 256 < 256 := Nat.mod_lt _ (by decide)
  have q : Y / 256 < 16 := by omega
  rw [e]
  generalize Y / 256 = k at q
  generalize Y % 256 = j at m
  interval_cases k
  · exact chunk0 j m r
  · exact chunk1 j m r
  · exact chunk2 j m r
  · exact chunk3 j m r
  · exact chunk4 j m r
  · exact chunk5 j m r
  · exact chunk6 j m r
  · exact chunk7 j m r
  · exact chunk8 j m r
  · exact chunk9 j m r
  · exact chunk10 j m r
  · exact chunk11 j m r
  · exact chunk12 j m r
  · exact chunk13 j m r
  · exact chunk14 j m r
  · exact chunk15 j m r

/-! ### Meaning of the test -/

/-- A circular miss: no shift of one interval meets the other. -/
theorem overlapsSound {x size y width : ℕ} (h : overlaps x size y width = false) :
    ∀ w < size, ∀ v < width, ¬ same ((x + w : ℕ) : ℤ) ((y + v : ℕ) : ℤ) := by
  intro w hw v hv e
  simp only [overlaps,Bool.or_eq_false_iff,decide_eq_false_iff_not,not_lt] at h
  obtain ⟨a,b⟩ := h
  unfold same at e
  omega

/-- A miss of a role: no destination point is reached from its site in `h − lag` steps. -/
theorem missSound {y h first : ℕ} {r : Fin 5} (zero : roleHit y h first r = 0)
    (small : 2 ^ (h - roleLag r) ≤ 2048) :
    ∀ s ∈ destinations y h first, ∀ v < s.2,
      ¬ reaches (rolePos r : ℤ) (h - roleLag r) ((s.1 + v : ℕ) : ℤ) := by
  intro s hs v hv ⟨w,w0,wl,e⟩
  have pos : 0 < 2048 / 2 ^ (h - roleLag r) :=
    Nat.div_pos small (Nat.two_pow_pos _)
  have miss : (destinations y h first).any
      (fun s => overlaps (rolePos r * 2 ^ (h - roleLag r)) (2 ^ (h - roleLag r)) s.1 s.2) = false := by
    unfold roleHit at zero
    by_contra c
    rw [Bool.not_eq_false] at c
    simp only [c,if_true] at zero
    omega
  have o := List.any_eq_false.mp miss s hs
  simp only [Bool.not_eq_true] at o
  have sz : size (h - roleLag r) = ((2 ^ (h - roleLag r) : ℕ) : ℤ) := by
    simp [size]
  rw [sz] at wl e
  apply overlapsSound o w.toNat (by omega) v hv
  have : (((rolePos r * 2 ^ (h - roleLag r) + w.toNat : ℕ)) : ℤ) =
      ((2 ^ (h - roleLag r) : ℕ) : ℤ) * (rolePos r : ℤ) + w := by
    push_cast; rw [Int.toNat_of_nonneg w0]; ring
  rw [this]
  exact e

/-- A destination of marker date `date` is the alternate `1024 + x` in its sibling frame. -/
theorem destOrient (y h date : ℕ) (s : ℤ) :
    (∃ v < (dest y h date).2, same (((dest y h date).1 + v : ℕ) : ℤ) s) ↔
      ∃ x : ℤ, 0 ≤ x ∧ x ≤ (2 ^ (h - date - 1) / 2 : ℕ) ∧
        same (orient (decide (y / 2 ^ (h - date - 1) % 2 = 0))
          (if y / 2 ^ (h - date - 1) % 2 = 1 then (y / 2 ^ (h - date - 1) - 1 : ℕ)
            else (y / 2 ^ (h - date - 1) + 1 : ℕ)) s (h - date - 1)) (1024 + x) := by
  generalize ha : h - date - 1 = a
  have npos : 0 < 2 ^ a := Nat.two_pow_pos _
  have sz : size a = ((2 ^ a : ℕ) : ℤ) := by simp [size]
  generalize hn : 2 ^ a = n at npos sz
  have dm := Nat.div_add_mod y n
  have dm2 := Nat.div_add_mod y (2 * n)
  have qq : y / (2 * n) = y / n / 2 := by rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
  have dm3 := Nat.div_add_mod (y / n) 2
  have top : y - y % (2 * n) = 2 * n * (y / n / 2) := by rw [← qq]; omega
  unfold dest
  simp only [ha,hn,top]
  by_cases b : y / n % 2 = 1
  · simp only [b,if_true,show ¬ (1 = 0) from by decide,decide_false,
      orient,Bool.false_eq_true,if_false,sz]
    have yn : y / n - 1 = 2 * (y / n / 2) := by omega
    rw [yn]
    generalize y / n / 2 = t
    rw [show (n:ℤ) * ((2 * t : ℕ) : ℤ) = ((2 * n * t : ℕ) : ℤ) by push_cast; ring]
    generalize 2 * n * t = T
    unfold same
    constructor
    · rintro ⟨v,hv,e⟩
      exact ⟨v,by omega,by omega,by omega⟩
    · rintro ⟨x,x0,xl,e⟩
      exact ⟨x.toNat,by omega,by omega⟩
  · have b0 : y / n % 2 = 0 := by omega
    simp only [b0,show ((0:ℕ) = 1) = False from by decide,if_false,decide_true,orient,if_true,sz]
    have yn : y / n + 1 = 2 * (y / n / 2) + 1 := by omega
    rw [yn]
    generalize y / n / 2 = t
    rw [show (n:ℤ) * ((2 * t + 1 : ℕ) : ℤ) = ((2 * n * t : ℕ) : ℤ) + n by push_cast; ring]
    generalize 2 * n * t = T
    unfold same
    constructor
    · rintro ⟨v,hv,e⟩
      exact ⟨(n / 2 - v : ℕ),by omega,by omega,by omega⟩
    · rintro ⟨x,x0,xl,e⟩
      exact ⟨n / 2 - x.toNat,by omega,by omega⟩

theorem foldGe (l : List ℕ) (F : ℕ → ℕ) (m : ℕ) :
    m ≤ l.foldl (fun m h => max m (F h)) m ∧ ∀ h ∈ l, F h ≤ l.foldl (fun m h => max m (F h)) m := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih =>
    obtain ⟨i1,i2⟩ := ih (max m (F a))
    refine ⟨le_trans (le_max_left _ _) i1,fun h hh => ?_⟩
    rcases List.mem_cons.mp hh with rfl | hl
    · exact le_trans (le_max_right _ _) i1
    · exact i2 h hl

/-- `laneCap` is at least 1 and bounds every test it maximises. -/
theorem capGe (Y first : ℕ) (r : Fin 5) :
    1 ≤ laneCap Y first r ∧ ∀ h, first + 4 ≤ h → h ≤ 12 → first ≤ 8 →
      roleHit (Y / 2 ^ (12 - h)) h first r ≤ laneCap Y first r := by
  obtain ⟨a,b⟩ := foldGe (List.range' (first + 4) (9 - first)) (fun h => roleHit (Y / 2 ^ (12 - h)) h first r) 1
  refine ⟨a,fun h l u f => b h ?_⟩
  rw [List.mem_range']
  exact ⟨h - (first + 4),by omega,by omega⟩

end NamedSites
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three

open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
#print axioms NamedSites.capsEq
#print axioms NamedSites.overlapsSound
#print axioms NamedSites.missSound
#print axioms NamedSites.destOrient
#print axioms NamedSites.capGe
