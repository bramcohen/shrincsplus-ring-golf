import Uniform2754ChainRepairPhysicalReduction
import Uniform2754HighSourceJointFuture
import Uniform2754HighSourceRoot
import Alias29PinSite
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch PhysicalRanks
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option Elab.async false

namespace Forest.Physical
variable {n j : ℕ} {g : List Tile} {k : Fin 3} {y : Ticket}

def siteRate (k : Fin 3) (t : ℕ) : ℚ :=
  (((Event.width k * 2^t + 2048)/2049 : ℕ) : ℚ) / (Event.width k * 2^t : ℕ)

theorem rootRate (k : Fin 3) {t : ℕ} (ht : t ≤ 44) (s : Site) :
    probability (fun x => (Event.path k x).site t = s) ≤ siteRate k t := by
  have d (x : Ticket) : (Event.path k x).site t = (routeOf k (draw k x).1).site t :=
    (drawSite k x t ht).symm
  have : Nonempty (Paths.Vector11 × Column × Event.Other k) :=
    Nonempty.map (fun z => (draw k z).2) (inferInstance : Nonempty Ticket)
  unfold probability
  rw [avgCongr (draw k),avgProd]
  simp only [d,Equiv.apply_symm_apply,avgConst]
  have hp := (Event.limits k).1
  have hpos : 0 < (Fintype.card (Core k) : ℚ) := by rw [coreSize]; positivity
  rw [avg]
  have iEq (x : Core k) : Masks.ind ((routeOf k x).site t = s) =
      if (routeOf k x).site t = s then (1:ℚ) else 0 := by unfold Masks.ind; split_ifs <;> rfl
  simp only [iEq]
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,siteRate,
    div_le_div_iff₀ hpos (by positivity),mul_comm _ (Fintype.card (Core k) : ℚ)]
  exact_mod_cast rootCount k ht s

def arrival (j : ℕ) (z : Tile) := j+1+z.1
def landing (k : Fin 3) (y : Ticket) (j : ℕ) (z : Tile) :=
  Reentry.Partial.target (firstFrame k y j) z.1 z.2

def window (j : ℕ) (g : List Tile) := ∀ i : Fin g.length,arrival j (g.get i) ≤ 44
theorem shortWindow (hi : j ≤ 27) (hg : fits g) (small : g.length ≤ 10) : window j g := by
  intro i
  have a := (hg _ (List.get_mem g i)).1
  unfold arrival
  omega

def releases (a : window j g) (i : Fin g.length) : Return.Release :=
  ⟨⟨arrival j (g.get i),lt_of_le_of_lt (a i) (by decide)⟩,by change 0 < j+1+(g.get i).1; omega⟩

def pastRate (k : Fin 3) (j : ℕ) (g : List Tile) :=
  ∏ i : Fin g.length, siteRate k (arrival j (g.get i))

theorem pinned (a : window j g) (T : (Fin g.length → Return.Trace) → Prop) :
    probability (fun X => markers k y j g X ∧
      T (fun i => Return.observe (releases a i) k (X i))) ≤
    pastRate k j g * probability (fun X : Bucket g.length =>
      T (fun i => Return.readFrom (releases a i) (landing k y j (g.get i)) (X i))) := by
  let z := fun i : Fin g.length => landing k y j (g.get i)
  have c := Return.continuation (releases a) k z (fun _ _ => True)
    (by intro i x b _;rfl) T
  refine le_trans ?_ (c.le.trans ?_)
  · apply probMono
    intro X h
    exact ⟨fun i => ⟨trivial,Reentry.Partial.locate (h.1 i)⟩,h.2⟩
  refine mul_le_mul_of_nonneg_right ?_ (probNN _)
  unfold pastRate
  refine prod_le_prod (fun i _ => probNN _) (fun i _ => ?_)
  simp only [true_and]
  exact rootRate k (a i) (z i)

private theorem swapAvg {A B : Type} [Fintype A] [Fintype B] (f : A → B → Prop) :
    avg (fun a => probability (f a)) = avg (fun b => probability (fun a => f a b)) := by
  unfold probability avg
  rw [←sum_div,←sum_div,sum_comm]
  ring

/-- Keep the untouched prefix and charge each pinned path at its own arrival
date. Future tests can inspect the complete rank word from the release on. -/
theorem drawBound (h : g.length ≤ n) (a : window j g)
    (T : Bucket (n-g.length) → (Fin g.length → Return.Trace) → Prop)
    (next : ∀ X Y, continueCost k y j g h X Y →
      T Y (fun i => Return.observe (releases a i) k (X i))) :
    drawPrice k n j g y ≤ (n.descFactorial g.length : ℚ) *
      (pastRate k j g * avg (fun Y => if restPrefix k y n j g.length Y then
        probability (fun X : Bucket g.length => T Y (fun i =>
          Return.readFrom (releases a i) (landing k y j (g.get i)) (X i))) else 0)) := by
  rw [drawPrice,dif_pos h,swapAvg,←avgTimes (pastRate k j g)]
  refine mul_le_mul_of_nonneg_left (avgMono fun Y : Bucket (n-g.length) => ?_) (Nat.cast_nonneg _)
  by_cases p : restPrefix k y n j g.length Y
  · rw [if_pos p]
    refine le_trans ?_ (pinned (k:=k) (y:=y) a (T Y))
    exact probMono (fun X e => ⟨e.2.1,next X Y e⟩)
  rw [if_neg p,mul_zero]
  have no (X : Bucket g.length) : ¬ continueCost k y j g h X Y := fun e => p e.1
  simp [probability,Masks.ind,no,avgConst]

#print axioms rootRate
#print axioms drawBound
end Forest.Physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
