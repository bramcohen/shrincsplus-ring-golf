import Alias29SyntheticPack
namespace Short2755.Primary.RootGame.Alias29.Paths
open Finset _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000
set_option exponentiation.threshold 3000

def proper (l : List Atom) := ∀ e ∈ l, e.stay ≤ 1
theorem stayLim : (∀ e ∈ aligned 0, e.stay ≤ 1) ∧
    ∀ start < 5, ∀ m < 3, ∀ late : Bool, ∀ e ∈ cohort start m late, e.stay ≤ 1 := by
  decide +kernel
theorem properProfiles (start m k a c : ℕ) (hs : start ≤ 4) (hm : m ≤ 2)
    (x : Groups k a c) : proper (profiles start m k a c x) := by
  rcases x with j|j|j
  · exact stayLim.1
  · exact stayLim.2 start (by omega) m (by omega) false
  · exact stayLim.2 start (by omega) m (by omega) true

variable {H : Type} [Fintype H] [DecidableEq H]
variable (b start m k a c : ℕ) (e : H ≃ Groups k a c)
local notation "L" => (fun j => profiles start m k a c (e j))

theorem productMatch (v : ℕ) (t : _root_.Alias29.CDF.Quad) :
    (∏ j, evalList b v t (L j)) = productAt b v start m k a c t := by
  refine Eq.trans (Fintype.prod_equiv e _ (fun i => evalList b v t (profiles start m k a c i))
    (fun _ => rfl)) ?_
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
  simp only [profiles,Sum.elim_inl,Sum.elim_inr,prod_const,card_univ,Fintype.card_fin,
    productAt,mul_assoc]
theorem weighted :
    billAt b L 1 id =
    (gridValue b id (productAt b 1 start m k a c):ℚ) := by
  rw [synthetic,funext (productMatch b start m k a c e 1)]
theorem decoded (hs : start ≤ 4) (hm : m=0 ∨ m=2) (ht : k+a+c ≤ 6)
    (u : ℕ) (hu : u ≤ 6) (i : Fin 12) :
    unpack base (code b start m k a c).toNat (i.val+12*u) =
      atDegree (fun s => units b L s i) (continuing b L) u := by
  have hsize : Fintype.card H ≤ 6 := by
    rw [Fintype.card_congr e]
    simp only [Groups,Fintype.card_sum,Fintype.card_fin]
    omega
  rw [code,← funext (productMatch b start m k a c e (base^12)),packedSynthetic,Int.toNat_natCast]
  refine recoverTwo base _ _ ?_ (spaceSynthetic b L hsize
    (fun j => safe k a c start m hs hm (e j))) u hu i
  intro s
  refine le_trans (b:=∑ _ : H, 1) ?_ (by simpa using hsize)
  exact sum_le_sum fun j _ => properProfiles start m k a c hs (by omega) (e j) _ (List.get_mem _ _)
#print axioms weighted
#print axioms decoded
end
end Short2755.Primary.RootGame.Alias29.Paths
