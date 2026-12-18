import TrioBridgeSite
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

namespace Window
open Trio.Joint (wire Wire encode offset)
variable {I : Type} [Fintype I] [DecidableEq I]
def crowded (z : I → ℕ) (j : I) := ∃ k, k≠j ∧ nearby (z j) (z k)
def extraHits (z : I → ℕ) (D : Finset I) := Dᶜ.filter (crowded z)
def bridgeCount (z : I → ℕ) (D : Finset I) := 2*D.card+Dᶜ.card+(extraHits z D).card

private theorem flipInj (x y : ℕ) (a : x/2048 = y/2048)
    (b : flippedEnd x = flippedEnd y) : x=y := by
  unfold flippedEnd at b
  have e (z : ℕ) : (2*(z/2)+(1-z%2))/2048=z/2048 := by
    rw [show 2048=2*1024 by decide,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul]
    rw [show (2*(z/2)+(1-z%2))/2=z/2 by omega]
  have q := (e x).trans (a.trans (e y).symm)
  have l : 2*(x/2)+(1-x%2)=2*(y/2)+(1-y%2) := by omega
  have m : x/2=y/2 := by omega
  omega

theorem supportBridge (T : Finset ℕ) (z : I → ℕ) (D : Finset I) (n : ℕ)
    (h : ∀ x ∈ T, (∃ j, supplies x (z j)) ∧ (∃ j, close x (z j))) :
    (T.filter fun x => x/2048=n).card ≤ bridgeCount z D := by
  let S := T.filter fun x => x/2048=n
  let A (j : I) := S.filter fun x => supplies x (z j)
  have sub : S ⊆ univ.biUnion A := by
    intro x hx
    obtain ⟨j,hj⟩ := (h x (mem_filter.mp hx).1).1
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hx,hj⟩⟩
  have sameBase (j) (x) (hx : x ∈ A j) : x/2048=n := (mem_filter.mp (mem_filter.mp hx).1).2
  have two (j) : (A j).card ≤ 2 := by
    let W := ({z j%2049,flippedEnd (z j)} : Finset ℕ)
    have maps : Set.MapsTo flippedEnd ↑(A j) ↑W := by
      intro x hx
      simpa only [W,mem_coe,mem_insert,mem_singleton] using
        (show flippedEnd x = z j%2049 ∨ flippedEnd x = flippedEnd (z j) from (mem_filter.mp hx).2)
    have inj : Set.InjOn flippedEnd ↑(A j) := by
      intro x hx y hy
      exact flipInj _ _ ((sameBase j x hx).trans (sameBase j y hy).symm)
    apply (card_le_card_of_injOn _ maps inj).trans
    exact (card_insert_le _ _).trans (by simp)
  have one (j) (hj : ¬crowded z j) : (A j).card ≤ 1 := by
    have unique (x) (hx : x ∈ A j) : x%2049 = z j%2049 := by
      by_contra ne
      obtain ⟨k,hk⟩ := (h x (mem_filter.mp (mem_filter.mp hx).1).1).2
      have e := witnessNear _ _ _ (mem_filter.mp hx).2 ne hk
      exact hj ⟨k,fun h' => e.1 (by rw [h']),e.2⟩
    apply card_le_one.mpr
    intro x hx y hy
    have px := sameBase j x hx
    have py := sameBase j y hy
    have eq := (unique x hx).trans (unique y hy).symm
    omega
  apply ((card_le_card sub).trans card_biUnion_le).trans
  rw [←sum_add_sum_compl D]
  have left := sum_le_sum (s:=D) fun j _ => two j
  have right := sum_le_sum (s:=Dᶜ) fun j _ => show (A j).card ≤ 1+(if crowded z j then 1 else 0) from by
    split
    · exact two j
    · exact one j (by assumption)
  apply (add_le_add left right).trans
  rw [sum_add_distrib,sum_boole]
  simp [extraHits,bridgeCount,Nat.mul_comm,Nat.add_assoc]
variable (i : Fin 31) (D : Finset (Fin (load i))) (B : Helpers i) (R : Matrix (load i))
theorem widthCap (hi : layer i=0) :
    middleWidth i B R ≤ bridgeCount (fun j => (wire (B j)).val/32768) D :=
  Finset.sup_le fun k _ => supportBridge _ _ D k (middleSites i B R hi)
#print axioms widthCap
end Window
end
end Short2755.Primary.TrioCross
