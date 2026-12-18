import TrioEarlyBill
import TrioEarlyNums
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 200000
set_option maxRecDepth 14000
open Cert (exactMean)

namespace Window
open Trio.Joint (wire Wire encode offset)
namespace Early
attribute [local irreducible] shadows band endSet
abbrev Pair := Draw × Draw
theorem digitSmall (a : Pair) : fromDigits a < 4194304 := by
  have := a.1.isLt
  have := a.2.isLt
  unfold fromDigits
  omega
-- Constructor-name lint unfolds the full product enumeration for this proof.
set_option linter.constructorNameAsVariable false in
theorem siteMean (b : Bool) (S : Finset ℕ) : umean Pair
    (fun a => if site b (fromDigits a) ∈ S then 1 else 0) ≤ S.card/2048 := by
  let T := univ.filter fun a : Pair => site b (fromDigits a) ∈ S
  let key (a : Pair) := (site b (fromDigits a),fromDigits a/64/2048,fromDigits a%64)
  have maps : Set.MapsTo key ↑T ↑(S ×ˢ range 32 ×ˢ range 64) := by
    intro a ha
    have := digitSmall a
    change a ∈ T at ha
    unfold T at ha
    rw [mem_filter] at ha
    simp only [mem_coe,mem_product,mem_range,key]
    exact ⟨ha.2,by omega,by omega⟩
  have inj : Set.InjOn key ↑T := by
    intro a _ d _ eq
    simp only [key,site,Prod.mk.injEq] at eq
    have h : fromDigits a/64=fromDigits d/64 := by
      by_cases hb : b=true
      · rw [if_pos hb,if_pos hb] at eq
        exact flipUnique _ _ eq.2.1 eq.1
      rw [if_neg hb,if_neg hb] at eq
      omega
    have he : fromDigits a=fromDigits d := by omega
    have := a.2.isLt
    have := d.2.isLt
    unfold fromDigits at he
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have card := card_le_card_of_injOn _ maps inj
  rw [card_product,card_product,card_range,card_range] at card
  unfold umean
  simp only [sum_boole,Pair,Draw,Fintype.card_prod,Fintype.card_fin]
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr card) (by positivity)).trans
  push_cast
  exact le_of_eq (by ring)

variable {q : ℕ} (D : Finset (Fin q)) (p : Fin q → ℕ) (c : Fin q) (b : Bool)
def replaced (a : Pair) (j : Fin q) := if j=c ∧ c∉D then fromDigits a else p j
theorem replacedSmall (a : Pair) (hp : ∀ j, p j<4194304) (j : Fin q) :
    replaced D p c a j<4194304 := by
  unfold replaced
  split
  · exact digitSmall _
  exact hp _
theorem fixedWord (a : Pair) (j) (hj : j∈D) : replaced D p c a j=p j := by
  rw [replaced,if_neg]
  exact fun h => h.2 (h.1 ▸ hj)
theorem centerMean (hD : D.card=4) (A : ℕ → Finset ℕ) (k : ℕ) (ha : ∀ n, (A n).card ≤ k) :
    umean Pair (fun a => ((D.filter (fun j =>
      z (replaced D p c a) c b ∈ A (replaced D p c a j))).card:ℚ)) ≤
    if rand D c then (4:ℚ)*k/2048 else 4 := by
  by_cases hc : c∈D
  · rw [if_neg (by simp [rand,hc])]
    apply le_trans _ (umean_const Pair _).le
    apply umean_mono
    intro a
    exact_mod_cast (card_le_card (filter_subset _ _)).trans hD.le
  rw [if_pos (by simp [rand,hc])]
  simp only [←sum_boole,umean_sum]
  have one (j) (hj : j∈D) :
      umean Pair (fun a => if z (replaced D p c a) c b ∈ A (replaced D p c a j) then 1 else 0) ≤ k/2048 := by
    have eq (a) : z (replaced D p c a) c b=site b (fromDigits a) := by simp [z,replaced,hc]
    simp_rw [fixedWord D p c _ _ hj,eq]
    exact (siteMean _ _).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (ha _)) (by norm_num))
  apply (sum_le_sum one).trans
  rw [sum_const,nsmul_eq_mul,hD]
  push_cast
  exact le_of_eq (by ring)
theorem meanL (hD : D.card=4) :
    umean Pair (fun a => L D (replaced D p c a) (z (replaced D p c a) c b)) ≤ ls (rand D c) := by
  have t := centerMean D p c b hD (fun u => band (64*(u/2048/2)) 64) 64 (fun _ => bandSize _ _)
  have e (a : Pair) :
      fixedStarts D (replaced D p c a) (z (replaced D p c a) c b) =
      D.filter (fun j => z (replaced D p c a) c b ∈ band (64*(replaced D p c a j/2048/2)) 64) := by
    unfold fixedStarts
    apply filter_congr
    intro j _
    exact Iff.rfl
  simp only [L,e,ls]
  simpa only [Nat.cast_ofNat] using t
theorem meanY (hD : D.card=4) :
    umean Pair (fun a => Y D (replaced D p c a) (z (replaced D p c a) c b)) ≤ ys (rand D c) := by
  have t := centerMean D p c b hD endSet 130 endSize
  simp only [Y,fixedEnds,umean_mul_left]
  apply (mul_le_mul_of_nonneg_left t (by norm_num : (0:ℚ)≤2)).trans
  unfold ys
  split <;> norm_num
#print axioms meanL
#print axioms meanY
end Early
end Window
end
end Short2755.Primary.TrioCross
