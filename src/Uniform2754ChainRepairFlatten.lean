import Uniform2754ChainRepairSource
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
theorem drawSum {P Q : Type} (W : Draw n → Finset P)
    (f : (Fin n → Tape) → P → Q) (fee : P → ℚ) (cost : Q → ℚ)
    (inj : ∀ x y a b,f x a=f y b → x=y ∧ a=b)
    (eq : ∀ x a,cost (f x a)=fee a) :
    ∃ D : Tape → Finset Q,(∀ t,∀ d ∈ D t,∃ x a,a∈W (t,x) ∧ d=f x a) ∧
    avg (fun r => ∑ p∈W r,fee p)=avg (fun t => (∑ d∈D t,cost d)/(2^46:ℚ)^n) := by
  let _ : DecidableEq Q := Classical.typeDecidableEq _
  let pack := fun e : Σ _ : Fin n → Tape, P => f e.1 e.2
  have h : Function.Injective pack := by
    rintro ⟨x,a⟩ ⟨y,b⟩ p
    obtain ⟨rfl,rfl⟩ := inj x y a b p
    rfl
  refine ⟨fun t => (univ.sigma (fun x => W (t,x))).image pack,?_,?_⟩
  · intro t d m
    obtain ⟨⟨x,a⟩,p,rfl⟩ := mem_image.mp m
    exact ⟨x,a,(mem_sigma.mp p).2,rfl⟩
  unfold avg Draw
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,mul_comm (Fintype.card Tape:ℚ),
    ←div_div,←Finset.sum_div]
  simp only [sum_image h.injOn, sum_sigma, pack, eq,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
#print axioms drawSum
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

