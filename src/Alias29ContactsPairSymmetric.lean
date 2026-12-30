import Alias29ContactsPairDegrees
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000

def allBand (n : ℕ) := List.replicate (n-min 4 n) 1 ++
    List.replicate (min 4 n-min 2 n) 2 ++ List.replicate (min 2 n) (4:ℕ)
theorem allLength (n : ℕ) : (allBand n).length=n := by
  simp only [allBand,List.length_append,List.length_replicate];omega
def wideCount (n d : ℕ) :=
  ∑ s ∈ (univ : Finset (Fin (allBand n).length)).powerset with s.card=d, ∏ j ∈ s,(allBand n).get j

theorem widePolynomial (n x y : ℕ) :
    wideBlock n x y = ∑ d ∈ range (n+1), wideCount n d * (x+y)^d := by
  have t : wideBlock n x y =
      ∏ j, (1+(allBand n).get j * (x+y)) := by
    let f := fun z : ℕ => 1+z*(x+y)
    have e : ((allBand n).map f).prod = ∏ j, f ((allBand n).get j) := by
      have a : (List.ofFn (allBand n).get).map f = (allBand n).map f := by rw [List.ofFn_get]
      rw [←a,List.map_ofFn,List.prod_ofFn];rfl
    apply Eq.trans _ e
    simp only [allBand,List.map_append,List.map_replicate,List.prod_append,List.prod_replicate,
      wideBlock,f,mul_add,←add_assoc]
    ac_rfl
  let S := (univ : Finset (Fin (allBand n).length)).powerset
  have c : ∀ s∈S, s.card ∈ range (n+1) := by
    intro s _
    have e := card_le_univ s
    rw [Fintype.card_fin] at e;have y := allLength n
    exact mem_range.mpr (by omega)
  rw [t,prod_one_add,←sum_fiberwise_of_maps_to c]
  apply sum_congr rfl
  intro d _
  rw [wideCount,sum_mul]
  apply sum_congr rfl
  intro s h
  rw [prod_mul_distrib,prod_const,(mem_filter.mp h).2]

theorem wideExpanded (n x y : ℕ) :
    wideBlock n x y = ∑ d ∈ range (n+1), ∑ e ∈ range (d+1),
      (wideCount n d * d.choose e) * (x^e * y^(d-e)) := by
  rw [widePolynomial]
  apply sum_congr rfl
  intro d _
  rw [add_pow,mul_sum]
  apply sum_congr rfl
  intro e _
  simp only [Nat.cast_id];ring

theorem wideBound (n d e : ℕ) (l : d≤n) (h : e≤d) :
    wideCount n d * d.choose e < wideBase n := by
  rw [wideBase,wideExpanded]
  simp only [one_pow,mul_one]
  rw [add_comm]
  apply Nat.lt_succ_of_le
  exact (single_le_sum (f:=fun i => wideCount n d * d.choose i) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (Nat.lt_succ_of_le h))).trans
      (single_le_sum (f:=fun a => ∑ i∈range (a+1),wideCount n a * a.choose i)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le l)))
#print axioms wideBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
