import Uniform2754HighSourceOrderedEventOrdChainCoord
import Uniform2754HighSourceOrderedEventSetRec
/-!
The ordinary-side branching forest as Lean definitions (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Statement-only: DEFINITIONS plus three sanity lemmas, no bounds.
Transcribes my replay `Uniform2754OrderedForestMoments.py` (commit 10a6a044b) and the depth recursion of my script `orph1.py` exactly (same recursion, dates `0 .. 46`, offsets `ZMod 2049`).
* `wrow`, `Fk`/`F`, `pp`, `aa`, `bb` : `row_rates u q z` (`w_t`, `F_t = (w_t + F_(t+1))^2`, `pp_t`, `a_t`, `b_t`).
* `SSk`/`SS`, `Kf`/`KK` : the tables `S_t(d)`, `K_t(d)` (descending in `t`, `S_46 = 0`).
* `eF` : `e_t(d) = pp_(t-1) beta K_t(d) / (1 + pp_(t-1) S_t(d))`, `0` at the root `d = eps_t`, `beta = 1 + b_t` at `d = eps_t + 1024, +1025`.  (The root-partner premium sits INSIDE `e_t`.)
* `depth`, `dep1`, `orph` : the forest masses: depth one `e_t * (indicator of the two kids of the root eps_(t-1))`, depth `k + 2` by `e_t * (previous at the two parents)`, `orph_t = sum over depth >= 2`.
The path is `bit : N -> Bool` (hill / worst are given as functions; dates are `t`, offsets from the path).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
namespace Forest
open Finset
open scoped Classical
noncomputable section

/-- parameters of `row_rates` (`u = 16`, `q = 29`, `z = true` in the main use). -/
structure FPar where
  u : ℕ
  q : ℕ
  z : Bool

abbrev Off := ZMod 2049

def cnt (u t : ℕ) : ℕ := (u * 2 ^ t + 2048) / 2049

def wrow (P : FPar) (t : ℕ) : ℝ :=
  if P.z = true ∧ P.u * 2 ^ t ≤ 1024 then 0 else ((P.q * cnt P.u t : ℕ) : ℝ) / ((P.u * 2 ^ t : ℕ) : ℝ)

/-- `Fk P k = F_(46 - k)`. -/
def Fk (P : FPar) : ℕ → ℝ
  | 0 => wrow P 46
  | k + 1 => (wrow P (45 - k) + Fk P k) ^ 2

def F (P : FPar) (t : ℕ) : ℝ := Fk P (46 - t)

def pp (P : FPar) (t : ℕ) : ℝ := F P (t + 1) / (wrow P t + F P (t + 1))

def aa (P : FPar) (t : ℕ) : ℝ := if 0 < F P t then max (1 / F P t - 1) 0 else 0

def bb (P : FPar) (t : ℕ) : ℝ :=
  if t ≤ 45 then (if 0 < wrow P t + F P (t + 1) then max (1 / (wrow P t + F P (t + 1)) - 1) 0 else 0) else 0

/-- `eps_t = 1` if `bit (t - 1) = false` else `2048`. -/
def eps (bit : ℕ → Bool) (t : ℕ) : Off := if bit (t - 1) = false then 1 else 2048

/-- the two kids `2 d + c - bit t` of the offset `d` at date `t`. -/
def kidsd (bit : ℕ → Bool) (d : Off) (t c : ℕ) : Off := 2 * d + (c : Off) - ((bit t).toNat : Off)

def Kf (P : FPar) (bit : ℕ → Bool) (nx : Off → ℝ) (t : ℕ) (d : Off) : ℝ :=
  (1 + pp P t * nx (kidsd bit d t 0)) * (1 + pp P t * nx (kidsd bit d t 1))

/-- `SSk k = S_(46 - k)`, `SSk 0 = 0`. -/
def SSk (P : FPar) (bit : ℕ → Bool) : ℕ → Off → ℝ
  | 0, _ => 0
  | k + 1, d =>
    if 1 ≤ 45 - k then
      (if d = eps bit (45 - k) then (1 + aa P (45 - k)) * Kf P bit (SSk P bit k) (45 - k) d
       else if d = eps bit (45 - k) + 1025 ∨ d = eps bit (45 - k) + 1024 then
         (1 + bb P (45 - k)) * Kf P bit (SSk P bit k) (45 - k) d
       else Kf P bit (SSk P bit k) (45 - k) d - 1)
    else Kf P bit (SSk P bit k) (45 - k) d - 1

def SS (P : FPar) (bit : ℕ → Bool) (t : ℕ) : Off → ℝ := SSk P bit (46 - t)

def KK (P : FPar) (bit : ℕ → Bool) (t : ℕ) (d : Off) : ℝ := Kf P bit (SS P bit (t + 1)) t d

/-- the bearing probability `e_t(d)` (root partner premium `1 + b_t` inside). -/
def eF (P : FPar) (bit : ℕ → Bool) (t : ℕ) (d : Off) : ℝ :=
  if d = eps bit t then 0
  else pp P (t - 1) * (if d = eps bit t + 1025 ∨ d = eps bit t + 1024 then 1 + bb P t else 1) * KK P bit t d
      / (1 + pp P (t - 1) * SS P bit t d)

def par0 (bit : ℕ → Bool) (t : ℕ) (c : Off) : Off := (c + ((bit (t - 1)).toNat : Off)) * 1025
def par1 (bit : ℕ → Bool) (t : ℕ) (c : Off) : Off := (c + ((bit (t - 1)).toNat : Off) - 1) * 1025

/-- indicator count of the two kids of the root `eps_(t-1)` at date `t`. -/
def d1 (bit : ℕ → Bool) (t : ℕ) (c : Off) : ℝ :=
  (if par0 bit t c = eps bit (t - 1) then 1 else 0) + (if par1 bit t c = eps bit (t - 1) then 1 else 0)

/-- `depth P bit t k c` = `mk[t][k](c)`: expected number of individuals of depth `k` at date `t`, site `c`. -/
def depth (P : FPar) (bit : ℕ → Bool) : ℕ → ℕ → Off → ℝ
  | 0, _, _ => 0
  | 1, _, _ => 0
  | _ + 2, 0, _ => 0
  | t + 2, 1, c => eF P bit (t + 2) c * d1 bit (t + 2) c
  | t + 2, k + 2, c =>
    eF P bit (t + 2) c * (depth P bit (t + 1) (k + 1) (par0 bit (t + 2) c) + depth P bit (t + 1) (k + 1) (par1 bit (t + 2) c))

/-- the root kids (depth one) at date `t`. -/
def dep1 (P : FPar) (bit : ℕ → Bool) (t : ℕ) (c : Off) : ℝ := depth P bit t 1 c

/-- `orph_t(c)`: the depth `>= 2` forest density (after the root partner bump at date `t`). -/
def orph (P : FPar) (bit : ℕ → Bool) (t : ℕ) (c : Off) : ℝ := ∑ k ∈ Finset.Icc 2 t, depth P bit t k c

theorem eF_root (P : FPar) (bit : ℕ → Bool) (t : ℕ) : eF P bit t (eps bit t) = 0 := by
  simp [eF]

theorem depth_date_one (P : FPar) (bit : ℕ → Bool) (k : ℕ) (c : Off) : depth P bit 1 k c = 0 := by
  simp [depth]

theorem orph_date_zero (P : FPar) (bit : ℕ → Bool) (c : Off) : orph P bit 0 c = 0 := by
  simp [orph]

#print axioms eF_root
#print axioms depth_date_one
#print axioms orph_date_zero

end
end Forest
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
