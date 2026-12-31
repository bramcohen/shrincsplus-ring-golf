import Alias29ExternalBits
namespace Short2755.Primary.RootGame.Alias29.Event
open Contacts PhysicalRanks
open _root_.Alias29.Digest (Ticket)
open _root_.Alias29.Header.Price (endpoint volume reads)
noncomputable section
set_option maxHeartbeats 210000
set_option maxRecDepth 8000
open Finset ShrincsGolfCandidate.CodeW
open _root_.Alias29.Header.Price (suffix chargeSuffix)
open scoped Classical

theorem product_law {A B I : Type} [Fintype A] [Fintype B] [Fintype I] [DecidableEq I] [DecidableEq B]
    (g : I → A → B) (p : I → B → ℚ)
    (h : ∀ i b, p i b = ∑ a, if g i a = b then (1:ℚ)/Fintype.card A else 0)
    (f : (I → B) → ℚ) :
    umean (I → A) (fun v => f (fun i => g i (v i))) =
      ∑ w, (∏ i, p i (w i))*f w := by
  simp only [h,Fintype.prod_sum (κ:=fun _ : I => A),sum_mul]
  rw [sum_comm,umean,Fintype.card_fun,sum_div]
  apply sum_congr rfl
  intro v _
  rw [sum_eq_single (fun i => g i (v i))]
  · simp only [if_true,prod_const,card_univ,Nat.cast_pow,div_pow,one_pow]
    ring
  · intro w _ ne
    obtain ⟨i,e⟩ := Function.ne_iff.mp ne
    rw [prod_eq_zero (mem_univ i) (if_neg (Ne.symm e)),zero_mul]
  · simp

abbrev Pairing := Fresh × Column
def arrive (x : ℕ) (u : Pairing) := (endpoint x u.1,u.2)
theorem site_law (x : ℕ) (b : Site × Column) :
    Masks.perColumn (suffix x) b =
      ∑ a : Pairing, if arrive x a = b then (1:ℚ)/Fintype.card Pairing else 0 := by
  rcases b with ⟨y,z⟩
  rw [Fintype.sum_prod_type];simp only [arrive,Prod.mk.injEq,ite_and]
  simp only [sum_ite_irrel,sum_ite_eq',mem_univ,if_true,sum_const_zero]
  rw [←sum_filter,sum_const,nsmul_eq_mul,Masks.perColumn,suffix]
  simp only [Fintype.card_prod,Fresh,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

def out (x : ℕ) (b : Pairing) := realize (endpoint x b.1) b.2
def final {q : ℕ} (xs : Fin q → End) (z : Site) :=
  umean Column (fun c => Masks.ind (Guard xs (realize z c)))

theorem final_eq {q : ℕ} (xs : Fin q → End) (z : Site) :
    final xs z = Masks.pass PhysicalRanks.uniform (realize z) xs := by
  rw [final,umean,Masks.pass,cardColumn,sum_div]
  exact sum_congr rfl fun i _ => by unfold PhysicalRanks.uniform;push_cast;ring

theorem guard_law {q : ℕ} (z : Site) (x : Fin q → ℕ) :
    umean (Fin q → Pairing) (fun v => final (fun i => out (x i) (v i)) z) =
      chargeSuffix z x := by
  have h := product_law (I:=Fin q) (A:=Pairing) (B:=Site × Column) (fun i => arrive (x i)) (draws (fun i => suffix (x i)))
    (fun i => site_law (x i)) (fun w => Masks.pass PhysicalRanks.uniform (realize z)
      (fun i => PhysicalRanks.decode i (w i)))
  simp only [final_eq,chargeSuffix,PhysicalRanks.moment,Masks.average,pow_one]
  exact h
#print axioms guard_law
end
end Short2755.Primary.RootGame.Alias29.Event

-- rss41004
