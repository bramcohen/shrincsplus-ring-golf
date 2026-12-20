import Uniform2754HighSourceRates
import Uniform2754HighSourceFees

/-!
After a nonzero departure, the earliest return depends on the absolute offset
and the desired parent. The fee already paid for the old offset absorbs this
dependence in the released-point bound.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

def shifted (x y : Site) (d : ℤ) := Geometry.same (x.val + d) y.val

/-- Lower bound on the magnitude of every nonzero lift, including a full wrap. -/
def distanceAtLeast (x y : Site) (D : ℕ) :=
  ∀ d : ℤ, shifted x y d → d ≠ 0 → D ≤ d.natAbs

theorem fullWrap (x : Site) : distanceAtLeast x x 2049 := by
  intro d eq ne
  unfold shifted Geometry.same at eq
  omega

theorem propagate {x y : Path} {r : ℕ} {d : ℤ} (nz : d ≠ 0)
    (start : shifted (x.site r) (y.site r) d) (a : ℕ) :
    ∃ e : ℤ, shifted (x.site (r+a)) (y.site (r+a)) e ∧ e ≠ 0 ∧
      e.natAbs + 1 ≤ (d.natAbs + 1) * 2^a := by
  induction a with
  | zero => exact ⟨d,start,nz,by simp⟩
  | succ a ih =>
    obtain ⟨e,rel,ne,le⟩ := ih
    have bit (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
    have l := bit (x.dir (r+a))
    have u := bit (y.dir (r+a))
    refine ⟨2*e + (y.dir (r+a)).toNat - (x.dir (r+a)).toNat,?_,by omega,?_⟩
    · rw [←Nat.add_assoc, x.follows, y.follows]
      unfold shifted Geometry.same at rel ⊢
      simp only [Alias29.step]
      omega
    · rw [pow_succ, ←Nat.mul_assoc]
      omega

theorem reaches {x y : Path} {r t D : ℕ} {d : ℤ} (time : r ≤ t) (nz : d ≠ 0)
    (start : shifted (x.site r) (y.site r) d)
    (finish : distanceAtLeast (x.site t) (y.site t) D) :
    D < (d.natAbs+1)*2^(t-r) := by
  obtain ⟨e,rel,ne,le⟩ := propagate nz start (t-r)
  rw [Nat.add_sub_of_le time] at rel
  exact lt_of_lt_of_le (Nat.lt_succ_of_le (finish e rel ne)) le

inductive GoalSite where
  | center
  | alternate
  | outer
deriving DecidableEq

def GoalSite.distance : GoalSite → ℕ
  | .center => 2049
  | .alternate => 1024
  | .outer => 1023

def GoalSite.mult : GoalSite → ℕ
  | .center => 1
  | .alternate => 2
  | .outer => 4

private theorem smallTable : ∀ n : Fin 5, ∀ a : Fin 11,
    1 ≤ n.val → ∀ g ∈ [GoalSite.center,.alternate,.outer],
      g.distance < (n.val+1)*2^a.val →
      (8 ≤ a.val ∧ (g = .center → 9 ≤ a.val) ∧
       2^(11-a.val) ≤ (if n.val=1 then 1 else if n.val=2 then 2 else 4)*g.mult) := by
  decide +kernel

theorem returnFee {d : ℤ} (nz : d ≠ 0) (small : d.natAbs ≤ 4) (g : GoalSite)
    {a : ℕ} (reach : g.distance < (d.natAbs+1)*2^a) :
    8 ≤ a ∧ (g = .center → 9 ≤ a) ∧ 2^(11-a) ≤ priorFee d * g.mult := by
  by_cases h : a < 11
  · exact smallTable ⟨d.natAbs,by omega⟩ ⟨a,h⟩ (by simp; omega) g
      (by cases g <;> simp) reach
  rw [Nat.sub_eq_zero_of_le (by omega : 11 ≤ a), pow_zero]
  refine ⟨by omega,fun _ => by omega,?_⟩
  cases g <;> unfold priorFee GoalSite.mult <;> split_ifs <;> decide

theorem returnPoint (k : Fin 3) {r t : ℕ} (time : r ≤ t) (hi : t ≤ 44)
    (x : Path) {d : ℤ} (nz : d ≠ 0) (small : d.natAbs ≤ 4) (g : GoalSite)
    (s : Site) (far : distanceAtLeast (x.site t) s g.distance)
    (H : Ticket → Prop) (stable : stableUntil k r t H)
    (start : ∀ y, H y → shifted (x.site r) ((Event.path k y).site r) d) :
    probability (fun y => H y ∧ (Event.path k y).site t = s) ≤
      probability H * (priorFee d * (g.mult : ℚ) / 2048) := by
  by_cases ex : ∃ y, H y ∧ (Event.path k y).site t = s
  · obtain ⟨y, hy, rfl⟩ := ex
    have bound := (returnFee nz small g (reaches time nz (start y hy) far)).2.2
    refine (releasedPoint k hi _ H stable).trans ?_
    apply mul_le_mul_of_nonneg_left _ (probNN H)
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast bound
  · have zero : probability (fun y => H y ∧ (Event.path k y).site t = s) = 0 := by
      unfold probability avg
      rw [sum_eq_zero, zero_div]
      intro y _
      exact if_neg (fun e => ex ⟨y,e⟩)
    rw [zero]
    exact mul_nonneg (probNN H) (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num))

#print axioms returnPoint
#print axioms returnFee
#print axioms reaches
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
