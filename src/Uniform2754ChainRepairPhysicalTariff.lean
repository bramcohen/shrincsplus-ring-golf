import Uniform2754ChainRepairPhysicalFold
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

def rankPortion (X : Tracks n) (m : Masks) (bs : List ℕ) :=
  ∏ j∈columns bs,avg (fun y : Paired.Row (Fin n) j => Contacts.Masks.ind
    (m (4*j.val)=holesRow j (fun i => X i (4*j.val)) y))

theorem rankShift {d : ℕ} (h : calendar s (d::bs)) (Y : List (Record (Fin n))) :
    rankPortion X m (d::bs) =
      Leg.rankMass d ⟨fun i => X i d,m d,Y,z⟩ * rankPortion X m bs := by
  obtain ⟨j,rfl⟩ := aligned h d List.mem_cons_self
  have e : columns (4*j.val::bs) = insert j (columns bs) := by
    ext i
    simp only [columns,mem_filter,mem_univ,true_and,List.mem_cons,mem_insert]
    have k : 4*i.val=4*j.val ↔ i=j := by omega
    rw [k]
  have l : j∉columns bs := by
    intro q
    have before := (List.pairwise_cons.mp (ascending h).1).1
    exact lt_irrefl _ (before _ (mem_filter.mp q).2)
  unfold rankPortion
  rw [e,prod_insert l]
  apply congrArg (· * _)
  have eq : (4*j.val)/4 = j.val := by omega
  have small : (4*j.val)/4 < 11 := by omega
  rw [Leg.rankMass,dif_pos small]
  exact congrArg (fun i : Fin 11 => avg (fun y : Paired.Row (Fin n) i =>
    Contacts.Masks.ind (m (4*j.val)=holesRow i (fun t => X t (4*j.val)) y)))
      (show j=⟨(4*j.val)/4,small⟩ from Fin.ext eq.symm)

theorem routeCost (ok : compatible g m X z bs us) (dates : calendar s bs) :
    chainCost g bs (blocksOf g m X z bs us) =
      rateAt m bs us * (∏ i,traceRate g m X z i bs us) * rankPortion X m bs := by
  induction bs generalizing s us with
  | nil =>
    cases us with
    | nil => simp [chainCost,blocksOf,rateAt,traceRate,rankPortion,columns]
    | cons => simp [compatible] at ok
  | cons d ds ih =>
    cases us with
    | nil => simp [compatible] at ok
    | cons y ys =>
      rw [blocksOf,chainCost,ih ok.2 dates.2.2,rateAt,
        rankShift (z:=backward g m X z ds ys) dates y]
      simp only [traceRate,prod_mul_distrib,Leg.cost,Leg.visits]
      ring

#print axioms routeCost
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

