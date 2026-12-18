import Uniform2754ChainRepairPhysicalRankMean
import Uniform2754ChainRepairPhysicalAnchor
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies} {u : Archive n}
    {x : Fin n → Seed} {b : Bonus n}

structure Leg (n : ℕ) where
  run : Fin n → Run
  mask : List (Fin 4)
  row : List (Record (Fin n))
  next : Lanes n

instance : DecidableEq (Leg n) := Classical.typeDecidableEq _

namespace Leg
def visits (g d : ℕ) (u : Leg n) (i : Fin n) := readRow g d i u.mask u.row
def kinds (g d : ℕ) (u : Leg n) (i : Fin n) := view (u.run i) (u.visits g d i)
def source (g d : ℕ) (u : Leg n) := earlier (u.kinds g d) u.next d

def valid (g q f d : ℕ) (M : Policies) (u : Leg n) :=
  let A := participants u.run
  let m := M d (demand u.next)
  u.run ∈ traces A ∧ strict m g q f d u.mask A u.row ∧ schema m g q f d u.mask A u.row ∧
    (∀ i,(u.kinds g d i).agrees (u.next i)) ∧
    ∃ j : Fin 11, 4*j.val=d ∧ ∃ y : Paired.Row (Fin n) j,u.mask=holesRow j u.run y

def rankMass (d : ℕ) (u : Leg n) :=
  if h : d/4 < 11 then
    avg (fun y => Contacts.Masks.ind (u.mask=holesRow ⟨d/4,h⟩ u.run y)) else 0

def cost (g d : ℕ) (u : Leg n) :=
  chargeList d u.mask u.row * (∏ i,oneRate d (u.run i) (u.visits g d i) (u.next i)) *
    u.rankMass d

theorem ticketNN (d : ℕ) (i : Fin 4) (l : Wide.Repair.Hybrid.Packet (Fin n)) (k : ℕ) :
    0 ≤ ticketCost d i k l := by
  induction l generalizing k with
  | nil => exact zero_le_one
  | cons y ys ih =>
    obtain ⟨a,b⟩ := y
    rw [ticketCost]
    exact mul_nonneg (le_min zero_le_one (by positivity)) (ih _)

theorem chargeNN (d : ℕ) (D : List (Fin 4)) (l : List (Record (Fin n))) :
    0 ≤ chargeList d D l := by
  induction D generalizing l with
  | nil => cases l <;> simp [chargeList]
  | cons i ds ih =>
    cases l with
    | nil => exact le_rfl
    | cons y ys =>
      rw [chargeList]
      refine mul_nonneg ?_ (ih _)
      cases y
      · exact zero_le_one
      exact ticketNN ..

theorem costNN (g d : ℕ) (u : Leg n) : 0 ≤ u.cost g d := by
  refine mul_nonneg (mul_nonneg (chargeNN ..) (prod_nonneg (fun _ _ => oneNN ..))) ?_
  unfold rankMass
  split
  · unfold avg
    exact div_nonneg (sum_nonneg fun _ _ => by unfold Contacts.Masks.ind;split <;> norm_num)
      (Nat.cast_nonneg _)
  exact le_rfl

end Leg

def chainOK (g q f : ℕ) (M : Policies) (z : Lanes n) :
    List ℕ → List (Leg n) → Lanes n → Prop
  | [],[],a => a=z
  | d::ds,u::us,a => u.source g d=a ∧ u.valid g q f d M ∧ chainOK g q f M z ds us u.next
  | _,_,_ => False

def chainCost (g : ℕ) : List ℕ → List (Leg n) → ℚ
  | [],[] => 1
  | d::ds,u::us => u.cost g d * chainCost g ds us
  | _,_ => 0

def blocksOf (g : ℕ) (m : Masks) (X : Tracks n) (z : Lanes n) :
    List ℕ → Atlas (Fin n) → List (Leg n)
  | d::ds,u::us => ⟨fun i => X i d,m d,u,backward g m X z ds us⟩ :: blocksOf g m X z ds us
  | _,_ => []

def Archive.route (g : ℕ) (bs : List ℕ) (T K : Finset (Fin n)) (u : Archive n) :=
  blocksOf g u.masks u.tracks (terminalLane T K) bs u.rows

#print axioms Leg.costNN
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

