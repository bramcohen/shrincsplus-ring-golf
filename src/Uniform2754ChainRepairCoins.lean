import Uniform2754ChainRepairDecode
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

namespace Coins
theorem independent {I X : Type} [DecidableEq I] [Fintype I] [Fintype X] (f : I → X → ℚ) :
    avg (fun a : I → X => ∏ i,f i (a i)) = ∏ i,avg (f i) := by
  classical
  unfold avg
  rw [←Fintype.prod_sum f,Finset.prod_div_distrib,Fintype.card_fun,Nat.cast_pow,
    prod_const,card_univ]

abbrev Tape := Fin 46 → Bool

def exposes (ys : List Bool) (a : Tape) : ℚ :=
  ∏ i : Fin 46, if i.val < ys.length then Masks.ind (a i=ys.reverse[i.val]?.getD false) else 1

theorem count (ys : List Bool) (h : ys.length ≤ 46) :
    (univ.filter fun i : Fin 46 => i.val < ys.length).card = ys.length := by
  let f : Fin ys.length → Fin 46 := fun i => ⟨i.val,lt_of_lt_of_le i.isLt h⟩
  have e : (univ.filter fun i : Fin 46 => i.val < ys.length) = univ.image f := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_image]
    exact ⟨fun m => ⟨⟨i.val,m⟩,rfl⟩,by rintro ⟨j,rfl⟩;exact j.isLt⟩
  have inj : Function.Injective f := fun _ _ eq => Fin.ext (congrArg (@Fin.val 46) eq)
  rw [e,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

theorem fee (ys : List Bool) (h : ys.length ≤ 46) : avg (exposes ys) = 1/2^ys.length := by
  let g : Fin 46 → Bool → ℚ := fun i b =>
    if i.val<ys.length then Masks.ind (b=ys.reverse[i.val]?.getD false) else 1
  have one (i : Fin 46) : avg (g i) = if i.val<ys.length then (1:ℚ)/2 else 1 := by
    unfold avg
    by_cases t : i.val<ys.length <;> cases a : ys.reverse[i.val]?.getD false <;>
      norm_num [Fintype.sum_bool,g,t,a,Masks.ind]
  change avg (fun a : Fin 46 → Bool => ∏ i,g i (a i)) = _
  rw [independent g]
  simp_rw [one]
  rw [←prod_filter,prod_const,count ys h,div_pow,one_pow]

abbrev Draw (n : ℕ) := Tape × (Fin n → Tape)
def score (U : Finset (Fin n)) (s : Shape n) (r : Draw n) : ℚ :=
  exposes s.1 r.1 * ∏ i : Fin n, if i∈U then exposes (s.2 i).bits (r.2 i) else 1

theorem split {I J : Type} [Fintype I] [Fintype J] (f : I → ℚ) (g : J → ℚ) :
    avg (fun a : I × J => f a.1 * g a.2) = avg f * avg g := by
  unfold avg
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,div_mul_div_comm,sum_mul]
  simp_rw [mul_sum]

theorem exactCost (U : Finset (Fin n)) (s : Shape n)
    (t : s.1.length ≤ 46) (j : ∀ i∈U,(s.2 i).bits.length ≤ 46) :
    avg (score U s) = Plan.cost U s := by
  let g : Fin n → Tape → ℚ := fun i a => if i∈U then exposes (s.2 i).bits a else 1
  have one (i) : avg (g i) = if i∈U then (1:ℚ)/2^(s.2 i).bits.length else 1 := by
    by_cases t : i∈U
    · simpa only [g,t,if_true] using fee _ (j i t)
    simp [avg,g,t,Tape]
  change avg (fun a : Tape × (Fin n → Tape) => exposes s.1 a.1 * ∏ i,g i (a.2 i)) = _
  rw [split (exposes s.1) (fun a : Fin n → Tape => ∏ i,g i (a i)),independent g,fee _ t]
  simp_rw [one]
  rw [←prod_filter,show univ.filter (fun i => i ∈ U)=U from by ext;simp,
      prod_div_distrib,prod_const_one,Plan.cost,mul_one_div]
#print axioms exactCost
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

