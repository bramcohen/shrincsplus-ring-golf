import Alias29Local
import Alias29Lanes
import Alias29Digits
import Alias29Alphabet
namespace Short2755.Primary.RootGame.Alias29.Paths
open Contacts Finset _root_.Alias29.Alphabet Lanes
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000

def radix (b : ℕ) := if b < 2 then 255 else if b < 8 then 1445 else 2025
def lookup (b : ℕ) := if b = 0 then top else if b = 1 then second else if b < 8 then middle else last
def digitAt (b : ℕ) (r : Fin (radix b)) (t : ℕ) := digit (word (lookup b) r.val) (t%4)
theorem limits (b : ℕ) : 0 < radix b ∧ radix b ≤ 2048 := by
  unfold radix; split_ifs <;> decide
variable {H I : Type} [Fintype H] [Fintype I]
variable (p : Tapes H) (u : H → ℕ → ℕ) (fallback : Word44 → ℕ → Bool)
def targets (r : Word44) (b : ℕ) :=
  univ.filter (fun z : Fin (radix b) => ∀ i : Fin 4,
    Direct p (fromRoute r) u (digitAt b z) (4*b+i.val))
def frame (r : Word44) (b : ℕ) : Frame where
  r := radix b
  f := (targets p u r b).card
  added := Contacts.charge p (fromRoute r) (4*b)
  fallback := fallback r b
  positive := (limits b).1
  cap := (limits b).2
  count := by simpa only [Fintype.card_fin] using card_le_univ (targets p u r b)
def frames (r : Word44) := (List.range 11).map (frame p u fallback r)
theorem expense (r : Word44) : Lanes.cost (frames p u fallback r) = Contacts.bill p r := by
  rw [Lanes.cost,frames,List.map_map,Contacts.bill,← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  rfl
theorem fraction (r : Word44) :
    mass (frames p u fallback r) =
      ∏ b ∈ range 11, ((targets p u r b).card:ℚ) / radix b := by
  rw [mass,frames,List.map_map,← List.toFinset_range,List.prod_toFinset _ List.nodup_range]
  rfl

structure GuardData (μ : RateAudit.Law I) (p : Tapes H) where
  g : Word44 → I → ℚ
  m : Word44 → ℚ
  second : Word44 → ℚ
  obs : ∀ r i, 0 ≤ g r i
  firstBound : ∀ r, μ.ev (g r) ≤ m r
  secondBound : ∀ r, μ.ev (fun i => (g r i)^2) ≤ second r

variable {μ : RateAudit.Law I} (a : GuardData μ p) (x : Word44 → ℚ) (hx : ∀ r, 0 ≤ x r)
def coeff (r : Word44) := a.second r * (Fintype.card H:ℚ) / finalCount p r / (4*Moment.width)
def localPrefix (hx : ∀ r, 0 ≤ x r) : Prefix μ p where
  x r := x r * mass (frames p u fallback r)
  g := a.g
  m := a.m
  d r := coeff p a r * 2^Lanes.cost (frames p u fallback r)
  e := Contacts.bill p
  pos r := mul_nonneg (hx r) (massPos _)
  obs := a.obs
  first := a.firstBound
  power r _ := actualBound p r
  second r _ := by
    rw [expense]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (a.secondBound r)
      (by positivity)) (by decide +kernel : (0:ℚ) ≤ 4*Moment.width)).trans_eq ?_
    unfold coeff
    ring

def replay (r : Word44) :=
  if full p r then Lanes.replay (a.m r) (coeff p a r) (x r) (frames p u fallback r) 16
  else x r * mass (frames p u fallback r) * a.m r

theorem bound (hx : ∀ r, 0 ≤ x r) (r : Word44) :
    (localPrefix p u fallback a x hx).bound r ≤ replay p u fallback a x r := by
  simp only [Prefix.bound,localPrefix,replay]
  split
  · refine Lanes.start _ _ _ (le_trans ?_ (a.firstBound r)) ?_ (hx r) _
    · exact sum_nonneg fun i _ => mul_nonneg (μ.pos i) (a.obs r i)
    · have s : 0 ≤ a.second r := le_trans (sum_nonneg (fun i _ => mul_nonneg (μ.pos i) (sq_nonneg _)))
        (a.secondBound r)
      have hh : 0 < Moment.width := by decide +kernel
      unfold coeff
      positivity
  · exact le_rfl
#print axioms bound
end
end Short2755.Primary.RootGame.Alias29.Paths
