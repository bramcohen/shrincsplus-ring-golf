import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat

/-!
Statement and proofs; built by the lead before landing.

New module (no old counterpart). Three-grid brief **NamedPrice**, arithmetic layer
(`docs/reduction/ThreeGridLeanPlan.md`, NamedPrice row; `docs/reduction/Uniform2754WorkerThreeFirstUse.md`
§3 "Named roles"; scripts `Uniform2754WorkerThreeFirstUse.py` `named`,
`three_grid_rebooking.py` `names`, `three_grid_aligned.py` `fourth`, `three_grid_pairs.py` `roles`).

The five roles are, in order, far generation zero, far generation one, middle, near generation
zero and near generation one (`ROLES`). The three shapes use roles `(0,2,4)`, `(1,2,3)` and
`(1,2,4)` with near generation `g = 1, 0, 1`, and the shape factor is `2^g`.

* `capB c r`, `capC c r`, `capD c r`: the caps `q(L)·2048` of FirstUse §3 for lanes B, C, D, role
  `r`, in each of the nine classes `c` of 12-bit targets `Y`. The class depends only on the top
  eight bits (`classIdx` on `y = ⌊Y/16⌋`). With top bits `11`, `10`, `1011`, `10111111`, `01`,
  `0111`, `00`, `0011` and `00111111` (each class excludes the later, longer patterns) the counts
  among the 256 prefixes are `64, 48, 15, 1, 48, 16, 48, 15, 1` (`classCount`). Times 16 these
  are the script's histogram `1024, 768, 240, 16, 768, 256, 768, 240, 16`. That the site test of
  §3 produces exactly these caps is the geometry layer (NamedSites), not this module.
* `named B C D`: the target average of `∑ shapes 2^g ∏ roles (1 + q(B)B + q(C)C + q(D)D)`.
  `namedAvg` is the average over the 256 prefixes, and `namedEq` gives the closed form, the
  script's 20 coefficients (constant 5; `B`, `C`, `D`: 77/2048, 107/4096, 545/65536).
* Cut variants. `term` (cut 24): every cap floored at `1/2048`, near generation one at `2/2048`,
  because lag two at 36 needs 2/2048 (`termEq`). `fourth` (cut 4): shape 2 only with factor 2
  (`fourthEq`). `named28` (cut 28): the single-site and near accounts of Outer, a polynomial in
  `B + C` alone (`named28Eq`; no D term, the zero D support test).

No hypotheses.
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
namespace NamedPoly
open Finset

/-- Lane B caps (units of 1/2048) by class and role. -/
def capB : Fin 9 → Fin 5 → ℕ := ![![4,8,4,2,2], ![4,8,4,2,4], ![4,8,4,2,4], ![4,8,4,2,4],
  ![4,8,4,4,8], ![4,8,4,4,8], ![4,8,4,4,8], ![4,8,4,4,8], ![4,8,4,4,8]]

/-- Lane C caps (units of 1/2048) by class and role. -/
def capC : Fin 9 → Fin 5 → ℕ := ![![2,4,2,2,2], ![2,2,4,2,4], ![2,4,4,2,4], ![2,4,4,2,4],
  ![4,2,4,4,2], ![4,2,4,4,4], ![4,8,2,4,8], ![4,8,4,4,8], ![4,8,4,4,8]]

/-- Lane D caps (units of 1/2048) by class and role. -/
def capD : Fin 9 → Fin 5 → ℕ := ![![1,1,1,1,2], ![1,1,1,1,1], ![1,1,1,1,1], ![1,1,1,1,2],
  ![1,1,1,1,2], ![1,1,1,1,2], ![1,1,1,1,1], ![1,1,1,1,1], ![1,1,1,1,2]]

/-- Number of eight-bit prefixes in each class. -/
def classCnt : Fin 9 → ℕ := ![64, 48, 15, 1, 48, 16, 48, 15, 1]

/-- The class of a target by its top eight bits `y` (most significant first). -/
def classIdx (y : Fin 256) : Fin 9 :=
  if y.val / 64 = 3 then 0
  else if y.val / 64 = 2 then (if y.val / 16 = 11 then (if y.val = 191 then 3 else 2) else 1)
  else if y.val / 64 = 1 then (if y.val / 16 = 7 then 5 else 4)
  else (if y.val / 16 = 3 then (if y.val = 63 then 8 else 7) else 6)

theorem classCount : ∀ c : Fin 9, (univ.filter fun y : Fin 256 => classIdx y = c).card = classCnt c := by
  decide

/-- One role's factor `1 + q(B)B + q(C)C + q(D)D`. -/
def role (c : Fin 9) (r : Fin 5) (B C D : ℚ) : ℚ :=
  1 + (capB c r : ℚ) * B / 2048 + (capC c r : ℚ) * C / 2048 + (capD c r : ℚ) * D / 2048

/-- The three shapes: `2^g ∏` over their roles. -/
def shapes (c : Fin 9) (B C D : ℚ) : ℚ :=
  2 * role c 0 B C D * role c 2 B C D * role c 4 B C D +
    role c 1 B C D * role c 2 B C D * role c 3 B C D +
    2 * role c 1 B C D * role c 2 B C D * role c 4 B C D

def named (B C D : ℚ) : ℚ := ∑ c : Fin 9, (classCnt c : ℚ) / 256 * shapes c B C D

/-- A function of the class averages to the class-weighted sum. -/
theorem classAvg (G : Fin 9 → ℚ) :
    (∑ y : Fin 256, G (classIdx y)) / 256 = ∑ c : Fin 9, (classCnt c : ℚ) / 256 * G c := by
  rw [div_eq_mul_inv, ←sum_fiberwise univ classIdx (fun y => G (classIdx y)), Finset.sum_mul]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_congr rfl (fun y hy => by rw [(mem_filter.mp hy).2]), sum_const, classCount,
    nsmul_eq_mul]
  ring

/-- The target average of the shapes over the 256 prefixes is `named`. -/
theorem namedAvg (B C D : ℚ) :
    (∑ y : Fin 256, shapes (classIdx y) B C D) / 256 = named B C D :=
  classAvg fun c => shapes c B C D

/-- The closed form: the twenty coefficients of `F.named`. -/
theorem namedEq (B C D : ℚ) : named B C D =
      5 +
      (545/32)*D/2048 +
      (305/16)*D^2/4194304 +
      (225/32)*D^3/8589934592 +
      (107/2)*C/2048 +
      (7633/64)*C*D/4194304 +
      (4209/64)*C*D^2/8589934592 +
      (787/4)*C^2/4194304 +
      (3445/16)*C^2*D/8589934592 +
      235*C^3/8589934592 +
      77*B/2048 +
      (2789/16)*B*D/4194304 +
      (1557/16)*B*D^2/8589934592 +
      (2225/4)*B*C/4194304 +
      (9881/16)*B*C*D/8589934592 +
      1012*B*C^2/8589934592 +
      384*B^2/4194304 +
      (1731/4)*B^2*D/8589934592 +
      1401*B^2*C/8589934592 +
      624*B^3/8589934592 := by
  simp [named, shapes, role, capB, capC, capD, classCnt, Fin.sum_univ_succ]
  ring

/-- The terminal floor at 36: `1/2048` on every role, `2/2048` on near generation one. -/
def floorCap : Fin 5 → ℕ := ![1,1,1,1,2]

def roleT (c : Fin 9) (r : Fin 5) (B C D : ℚ) : ℚ :=
  1 + ((max (capB c r) (floorCap r) : ℕ) : ℚ) * B / 2048 + ((max (capC c r) (floorCap r) : ℕ) : ℚ) * C / 2048 +
    ((max (capD c r) (floorCap r) : ℕ) : ℚ) * D / 2048

def shapesT (c : Fin 9) (B C D : ℚ) : ℚ :=
  2 * roleT c 0 B C D * roleT c 2 B C D * roleT c 4 B C D +
    roleT c 1 B C D * roleT c 2 B C D * roleT c 3 B C D +
    2 * roleT c 1 B C D * roleT c 2 B C D * roleT c 4 B C D

/-- Cut 24. -/
def term (B C D : ℚ) : ℚ := ∑ c : Fin 9, (classCnt c : ℚ) / 256 * shapesT c B C D

theorem termAvg (B C D : ℚ) :
    (∑ y : Fin 256, shapesT (classIdx y) B C D) / 256 = term B C D :=
  classAvg fun c => shapesT c B C D

theorem termEq (B C D : ℚ) : term B C D =
      5 +
      19*D/2048 +
      23*D^2/4194304 +
      9*D^3/8589934592 +
      (107/2)*C/2048 +
      (535/4)*C*D/4194304 +
      (321/4)*C*D^2/8589934592 +
      (787/4)*C^2/4194304 +
      (955/4)*C^2*D/8589934592 +
      235*C^3/8589934592 +
      77*B/2048 +
      194*B*D/4194304 +
      117*B*D^2/8589934592 +
      (2225/4)*B*C/4194304 +
      (2753/4)*B*C*D/8589934592 +
      1012*B*C^2/8589934592 +
      384*B^2/4194304 +
      480*B^2*D/8589934592 +
      1401*B^2*C/8589934592 +
      624*B^3/8589934592 := by
  simp [term, shapesT, roleT, capB, capC, capD, floorCap, classCnt, Fin.sum_univ_succ, Nat.max_def]
  ring

/-- Cut 4: shape 2 only, factor 2. -/
def fourth (B C D : ℚ) : ℚ :=
  ∑ c : Fin 9, (classCnt c : ℚ) / 256 * (2 * role c 1 B C D * role c 2 B C D * role c 4 B C D)

theorem fourthAvg (B C D : ℚ) :
    (∑ y : Fin 256, 2 * role (classIdx y) 1 B C D * role (classIdx y) 2 B C D *
      role (classIdx y) 4 B C D) / 256 = fourth B C D :=
  classAvg fun c => 2 * role c 1 B C D * role c 2 B C D * role c 4 B C D

theorem fourthEq (B C D : ℚ) : fourth B C D =
      2 +
      (449/64)*D/2048 +
      (257/32)*D^2/4194304 +
      (193/64)*D^3/8589934592 +
      (91/4)*C/2048 +
      (1653/32)*C*D/4194304 +
      (925/32)*C*D^2/8589934592 +
      (183/2)*C^2/4194304 +
      (799/8)*C^2*D/8589934592 +
      118*C^3/8589934592 +
      35*B/2048 +
      (1315/16)*B*D/4194304 +
      (755/16)*B*D^2/8589934592 +
      267*B*C/4194304 +
      (2431/8)*B*C*D/8589934592 +
      514*B*C^2/8589934592 +
      196*B^2/4194304 +
      (457/2)*B^2*D/8589934592 +
      748*B^2*C/8589934592 +
      352*B^3/8589934592 := by
  simp [fourth, role, capB, capC, capD, classCnt, Fin.sum_univ_succ]
  ring

/-- Cut 28 (`pairs.roles s True True`): far `2/1024` on shape 0 and `4/1024` otherwise, middle
`2/1024`, near `2^g/512`, each on the merged lanes `B + C`; no D term. -/
def named28 (B C : ℚ) : ℚ :=
  2 * (1 + 2 * (B + C) / 1024) * (1 + 2 * (B + C) / 1024) * (1 + 2 * (B + C) / 512) +
    (1 + 4 * (B + C) / 1024) * (1 + 2 * (B + C) / 1024) * (1 + (B + C) / 512) +
    2 * (1 + 4 * (B + C) / 1024) * (1 + 2 * (B + C) / 1024) * (1 + 2 * (B + C) / 512)

theorem named28Eq (B C : ℚ) : named28 B C =
    5 + 11 / 256 * (B + C) + 31 / 262144 * (B + C) ^ 2 + 7 / 67108864 * (B + C) ^ 3 := by
  unfold named28
  ring

#print axioms classCount
#print axioms classAvg
#print axioms namedAvg
#print axioms namedEq
#print axioms termAvg
#print axioms termEq
#print axioms fourthAvg
#print axioms fourthEq
#print axioms named28Eq
end NamedPoly
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
