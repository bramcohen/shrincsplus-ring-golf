import Uniform2754ChainWarmProofTraceAge
import Uniform2754ChainWarmProofTraceGroups
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward
open _root_.Uniform2754.Small.Packed (limb)

abbrev Flight := Σ _s : Marked, ℕ × ℕ × ℕ

def decodeFlight (x : Flight) : Arrival :=
  ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩

def flights (q : ℕ) (Y : Finset Marked) : Finset Arrival :=
  (Y.sigma fun y => range (y.two+1) ×ˢ range (y.base.two-y.two+1) ×ˢ
    range (q-y.base.size+1)).image decodeFlight

theorem flightLegal {q : ℕ} {Y : Finset Marked} (e : ∀ y ∈ Y,young y=y ∧ Sound y q)
    (a : Arrival) (ha : a ∈ flights q Y) : a.legal q := by
  obtain ⟨⟨y,h,o,m⟩,hp,rfl⟩ := mem_image.mp ha
  simp only [mem_sigma,mem_product,mem_range,Nat.lt_succ_iff] at hp
  exact ⟨(e y hp.1).1,(e y hp.1).2,hp.2.1,hp.2.2.1⟩

def flightMass (u q k p d scale : ℕ) (I : Finset Marked) (w R : Marked → ℕ)
    (x : Arrival) :=
  let y := x.y
  let r := q-y.base.size
  let a := denom u (index p)
  let hits := I.filter (fun v => young v = y)
  let data := ageTotal (R y) a (numer u (index p)) q hits w
  if x.tagged+x.ordinary+x.extra < k then
    y.two.choose x.tagged * 4^x.tagged *
      ((y.base.two-y.two).choose x.ordinary * 2^x.ordinary) *
      up (limb (R y) data x.extra) (d*a^r) scale
  else 0

theorem flightSum (u q k p d scale : ℕ) (I Y : Finset Marked) (w R : Marked → ℕ) :
    fromYoung u q k p d scale I Y w R =
      (fun f : Slot → ℚ => ∑ a ∈ flights q Y,
       (flightMass u q k p d scale I w R a:ℚ)/scale * f (.inl a.key)) := by
  have inj : Function.Injective decodeFlight := by
    let rev : Arrival → Flight := fun a => ⟨a.y,a.tagged,a.ordinary,a.extra⟩
    exact (show Function.LeftInverse rev decodeFlight from fun x => by rcases x with ⟨y,h,o,m⟩;rfl).injective
  funext f
  unfold fromYoung flights
  rw [sum_image inj.injOn,sum_sigma]
  apply sum_congr rfl
  intro y hy
  simp only [sum_product,dualScan,scan,rounded,mul_sum,Cohorts.unit]
  iterate 3
    apply sum_congr rfl
    intro i _
  simp only [decodeFlight]
  simp only [Arrival.key,flightMass]
  split
  · rename_i hk
    try erw [if_pos hk]
    push_cast
    ring
  rename_i hk
  try erw [if_neg hk]
  simp

#print axioms flightSum
