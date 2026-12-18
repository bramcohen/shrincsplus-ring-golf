import Alias29ContactsPhysical
namespace Short2755.Primary.RootGame.Alias29.PhysicalRanks
open Finset Contacts Contacts.Masks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

def uniform (_ : Column) : ℚ := 1/1020

theorem normalized (x : Site) (d : ℕ) :
    Masks.average (fun _ : Unit => uniform) (fun _ => realize x)
      (fun a => (pass uniform (realize x) a)^d) =
      (∑ a, (tally x a)^d : ℕ) / (1020:ℚ)^(d+1) := by
  have t (y : Unit → Column) :
      pass uniform (realize x) (fun h => realize x (y h)) = tally x (y ()) / (1020:ℚ) := by
    have e : (fun h => realize x (y h)) = (fun _ : Unit => realize x (y ())) := by
      funext h; cases h; rfl
    rw [e]
    unfold Masks.pass uniform tally
    push_cast
    rw [sum_div]
    refine sum_congr rfl (fun i _ => ?_)
    unfold ind
    split <;> ring
  unfold Masks.average
  simp_rw [t]
  let e : (Unit → Column) ≃ Column := ⟨fun f => f (),fun a _ => a,by intro f;funext i;cases i;rfl,by intro a;rfl⟩
  push_cast
  rw [sum_div]
  apply Fintype.sum_equiv e
  intro f
  change (∏ _ : Unit, (1:ℚ)/1020) * (↑(tally x (f ()))/1020)^d = (↑(tally x (f ())) : ℚ)^d / (1020:ℚ)^(d+1)
  rw [prod_const,card_univ,Fintype.card_unit,pow_one,pow_succ,div_pow]
  ring

theorem firstSingle (x : Site) :
    Masks.average (fun _ : Unit => uniform) (fun _ => realize x) (pass uniform (realize x)) =
      2320/(1020:ℚ)^2 := by
  have h := normalized x 1
  simp only [pow_one,firstCharge] at h
  exact h

theorem secondSingle (x : Site) :
    Masks.average (fun _ : Unit => uniform) (fun _ => realize x)
      (fun a => (pass uniform (realize x) a)^2) = 5640/(1020:ℚ)^3 := by
  rw [normalized,secondCharge]
  norm_num

variable {H : Type} [Fintype H] [DecidableEq H]
def draws (w : H → Site → ℚ) (h : H) : Site × Column → ℚ := perColumn (w h)
def decode (_ : H) (i : Site × Column) : End := realize i.1 i.2

def moment (x : Site) (w : H → Site → ℚ) (d : ℕ) :=
  Masks.average (draws w) decode (fun a => (pass uniform (realize x) a)^d)

def singlePrice (x : Site) (α p : H → ℚ) :=
  ∑ i : Column, uniform i * ∑ m : Mask, sign m *
    ∏ h, Masks.cost realize x (fun a => avoids a (realize x i) m) (α h) (p h)
def pairPrice (x : Site) (α p : H → ℚ) :=
  ∑ i : Column, ∑ j : Column, uniform i * uniform j * ∑ m : Mask, ∑ n : Mask, sign m * sign n *
    ∏ h, Masks.cost realize x (fun a => avoids a (realize x i) m ∧ avoids a (realize x j) n) (α h) (p h)

theorem firstFlat (x : Site) (w : H → Site → ℚ) (p : H → ℚ)
    (flat : ∀ h, Flat (w h) x (p h)) :
    moment x w 1 = singlePrice x (fun h => w h x) p := by
  unfold moment
  simp only [pow_one]
  rw [Masks.firstMoment]
  unfold singlePrice
  refine sum_congr rfl fun i _ => congrArg _ ?_
  refine sum_congr rfl fun m _ => congrArg _ ?_
  apply prod_congr rfl
  intro h _
  exact Masks.one realize (fun _ _ => rfl) (realize x i) m (w h) (p h) (flat h)

theorem secondFlat (x : Site) (w : H → Site → ℚ) (p : H → ℚ)
    (flat : ∀ h, Flat (w h) x (p h)) :
    moment x w 2 = pairPrice x (fun h => w h x) p := by
  rw [moment,Masks.secondMoment]
  unfold pairPrice
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg _ ?_
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => congrArg _ ?_
  apply prod_congr rfl
  intro h _
  exact Masks.two realize (fun _ _ => rfl) (realize x i) (realize x j) rfl m n (w h) (p h) (flat h)

#print axioms firstSingle
#print axioms secondSingle
#print axioms firstFlat
#print axioms secondFlat
end
end Short2755.Primary.RootGame.Alias29.PhysicalRanks
