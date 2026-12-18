import Uniform2754ChainOrderedProofCensus
import Uniform2754ChainOrderedProofNativeRebid
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
namespace Census
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


open Reentry.Uniform2754.HighSource
open Reentry.Paired Reentry.Paired.Forest

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest (LivePacket atTime free live)
variable {A : Fin n → Finset (Core k)} {w : Path} {M : Fin n → ℚ}
   {g : Fin n → Paired.Status} {d : Fin n → ℤ} {inner : Fin n}
   (packet : LivePacket k A w j M g d inner) (hj : j<44)
   (pre : Paired.Forest.Prefix (j+1) w (Event.path k x))

def distance (s : Paired.Status) (d : ℤ) : ℕ :=
  match s with
  | .released .. => d.natAbs
  | _ => 0

set_option linter.unusedSimpArgs false
theorem actualPhysical (i : Fin n) (s m : ℕ)
    (range : s=36 ∨ s=40 ∨ s=44) :
    actualEntry s m (packet.population hj pre) i =
    form k j (atTime (j+1) (g i)) (distance (g i) (d i)) s m := by
  let v := packet.population hj pre
  have U : i ∈ v.U ↔ g i=.pending := by change i ∈ free g ↔ _; simp [free]
  have C : i ∈ v.C ↔ g i=.centered := by change i ∈ live g ↔ _; simp [live]
  have R : i ∈ v.R ↔ ¬(g i=.pending ∨ g i=.centered) := by
    change i ∈ (v.U ∪ v.C)ᶜ ↔ _
    simp only [mem_compl,mem_union,U,C]
  have D : v.d i=d i := rfl
  have T : v.r i=atTime (j+1) (g i) := rfl
  change actualEntry s m v i=_
  cases e : g i with
  | pending =>
    rcases range with rfl|rfl|rfl <;>
      simp [actualEntry,active,rates,spareRate,ratePer,ready,begins,Population.unit,
        Population.base,datedRate,dated,priorFee,cutoff,premium,form,
        Fourth.Batch40.fourRates,Fourth.Batch40.plainRate,Fourth.Batch40.premium,
        Fourth.Batch40.canJoin,Close.rates44,Close.liftRate,Close.lateReady,U,C,R,T,e,atTime,distance]
  | centered =>
    rcases range with rfl|rfl|rfl <;>
      simp [actualEntry,active,rates,spareRate,ratePer,ready,begins,Population.unit,
        Population.base,datedRate,dated,priorFee,cutoff,premium,form,
        Fourth.Batch40.fourRates,Fourth.Batch40.plainRate,Fourth.Batch40.premium,
        Fourth.Batch40.canJoin,Close.rates44,Close.liftRate,Close.lateReady,U,C,R,T,e,atTime,distance]
  | released a t r f =>
    have nd : d i ≠ 0 := (packet.priced i _ _ _ _ e).1
    have absEq : |d i|.natAbs=(d i).natAbs := by rw [←Int.natCast_natAbs,Int.natAbs_natCast]
    have ne : (d i).natAbs ≠ 0 := by omega
    rcases range with rfl|rfl|rfl <;>
      simp [actualEntry,active,rates,spareRate,ratePer,ready,begins,Population.unit,
        Population.base,datedRate,dated,priorFee,cutoff,premium,form,
        Fourth.Batch40.fourRates,Fourth.Batch40.plainRate,Fourth.Batch40.premium,
        Fourth.Batch40.canJoin,Close.rates44,Close.liftRate,Close.lateReady,U,C,R,T,D,e,atTime,distance,nd,ne,absEq]
#print axioms actualPhysical

def nativeEntries (k : Fin 3) (j s m : ℕ) (g : Fin n → Paired.Status) (d : Fin n → ℤ) :=
  univ.val.map fun i => form k j (atTime (j+1) (g i)) (distance (g i) (d i)) s m

theorem nativeEq (s m : ℕ) (h : s=36 ∨ s=40 ∨ s=44) :
    picked s m (packet.population hj pre) = nativeEntries k j s m g d := by
  unfold picked nativeEntries
  rw [show actualEntry s m (packet.population hj pre) =
     fun i => form k j (atTime (j+1) (g i)) (distance (g i) (d i)) s m
     from funext (fun i => actualPhysical packet hj pre i s m h)]
#print axioms nativeEq

variable (p : Fin 44)
theorem at36Eq (m : Fin 9) (v : Population k n p.val x) :
    cohort p m v = picked 36 (m.val+3) v := by rfl

theorem at40Eq (m : Fin 9) (v : Population k n p.val x) :
    Fourth.cohort40 p m v = picked 40 (m.val+3) v := by rfl

theorem at44Eq (m : ℕ) (v : Population k n p.val x) :
    Close.cohort44 p m v = picked 44 m v := by rfl
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
