import TrioLongRate
import TrioUniform
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
open Cert (exactMean)
open Shared RootIndividual
open Trio.Joint (encode)
variable (i : Fin 31) (B : Helpers i) (R : Matrix (load i))
def liveRoutes := (supported i B R).filter fun p => occupancy i B (dest i p) ≠ 0
def earlyKeys := (liveRoutes i B R).image fun p => (encode p).val / 2^26
def middleKeys := (liveRoutes i B R).image fun p => (encode p).val / 2^15
def middleWidth := (earlyKeys i B R).sup fun k =>
  ((middleKeys i B R).filter fun v => v/2048 = k).card
def lateKey (p : Phys) := ((encode p).val/16%2049,(encode p).val%16)
def lateKeys := (liveRoutes i B R).image lateKey

theorem routeProduct : (liveRoutes i B R).card ≤
    (earlyKeys i B R).card * middleWidth i B R * (lateKeys i B R).card := by
  let key (p : Phys) := ((encode p).val/2^15,lateKey p)
  have inj : Set.InjOn key ↑(liveRoutes i B R) := by
    intro p _ q _ he
    simp only [key,lateKey,Prod.mk.injEq] at he
    apply Trio.Joint.encodeInj
    apply Fin.ext
    omega
  have h : Set.MapsTo key ↑(liveRoutes i B R) ↑(middleKeys i B R ×ˢ lateKeys i B R) := by
    intro p hp
    exact mem_product.mpr ⟨mem_image_of_mem _ hp,mem_image_of_mem _ hp⟩
  apply (card_le_card_of_injOn key h inj).trans
  rw [card_product]
  apply Nat.mul_le_mul_right
  have int : Set.MapsTo (fun v : ℕ => v/2048) ↑(middleKeys i B R) ↑(earlyKeys i B R) := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    change (encode p).val/2^15/2048 ∈ earlyKeys i B R
    rw [Nat.div_div_eq_div_mul]
    exact mem_image.mpr ⟨p,hp,rfl⟩
  rw [card_eq_sum_card_fiberwise int]
  apply (sum_le_sum fun k hk => show ((middleKeys i B R).filter fun v => v/2048=k).card ≤
    middleWidth i B R from le_sup (f:=fun k => ((middleKeys i B R).filter fun v => v/2048=k).card) hk).trans
  simp

theorem ownerZero (j k : Fin 512) (h : occupancy i B j = 0 ∨ occupancy i B k = 0) : GG i B j k = 0 := by
  have z : exactMean 0 = 0 := by decide +kernel
  unfold GG
  split
  · rename_i e
    rw [←e] at h
    rw [or_self] at h
    rw [h]
    simp only [←pow_two]
    exact le_antisymm ((Cert.second 0 (by decide)).trans z.le) (lawNN 0)
  rw [mom,mom,m,m]
  rcases h with e|e <;> simp [e,z]

theorem jointCap : fullEarlier lawTrim i B R ≤
    (((earlyKeys i B R).card * middleWidth i B R * (lateKeys i B R).card : ℕ):ℚ)^2 * d .equal := by
  have hd := (repricing .equal).1
  let c (x : Phys) : ℚ := if x ∈ liveRoutes i B R then 1 else 0
  have z (x : Phys) (hx : x ∉ liveRoutes i B R) :
      retained lawTrim i B R x = 0 ∨ occupancy i B (dest i x) = 0 := by
    by_cases n : occupancy i B (dest i x) = 0
    · exact Or.inr n
    left
    have h : Trio.direct i B R x = 0 := by
      by_contra no
      exact hx (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,no⟩,n⟩)
    rw [retained,h,lawTrim,Trio.chosen,mul_zero]
  have upper (x y : Phys) :
      (if frontKey 2 x = frontKey 2 y then 0 else exactTerm lawTrim i B R x y) ≤ c x*c y*d .equal := by
    by_cases a : x ∈ liveRoutes i B R
    · by_cases b : y ∈ liveRoutes i B R
      · simp only [c,if_pos a,if_pos b,one_mul]
        split
        · exact hd.le
        · exact exactTermCap i B R x y
      rcases z y b with e|e
      · simp [c,b,exactTerm,e]
      simp [c,b,exactTerm,ownerZero i B (dest i x) (dest i y) (Or.inr e)]
    rcases z x a with e|e
    · simp [c,a,exactTerm,e]
    simp [c,a,exactTerm,ownerZero i B (dest i x) (dest i y) (Or.inl e)]
  apply (sum_le_sum (s:=univ) (fun x _ => sum_le_sum (s:=univ) (fun y _ => upper x y))).trans
  simp only [←sum_mul,←mul_sum,c,sum_boole,filter_mem_eq_inter,univ_inter,←pow_two]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (routeProduct i B R)) 2) hd.le
theorem jointWeights :
    Cells.weight Windows.G 6 ≤ 1435507050 ∧
    Cells.weight Windows.G 7 ≤ 821176169 ∧
    Cells.weight Windows.G 8 ≤ 443653346 ∧ d .equal ≤ 692734/10^6 := by decide +kernel
#print axioms jointWeights
#print axioms jointCap
end
end Short2755.Primary.TrioCross
