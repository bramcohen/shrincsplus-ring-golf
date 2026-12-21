import Uniform2754OrderedPinPairing
import Uniform2754OrderedPinCap
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews.Pins
open Contacts Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000

open Partial Batch PhysicalRanks
open _root_.Alias29.Digest (Ticket)
variable {n : ℕ}

open _root_.Uniform2754.OrderedAssign

def test (r : Raw n) :=
  suffix36 0 r.1 (traces r.2.1 r.2.2.1)

def check (s : Drawn n) :=
  finalEight (routeOf 0 s.1) (path s.1.1 ∘ s.2.1) s.2.2.1 s.2.2.2.2.1 s.2.2.2.1

theorem transfer (n : ℕ) : probability (test (n:=n)) ≤ probability (check (n:=n)) := by
  rw [probability,avgCongr (pairing n),probability]
  apply avgMono
  intro s
  have e : test ((pairing n).symm s) → check s := by
    generalize h : (pairing n).symm s = r
    have t : s = pairing n r := ((pairing n).symm_apply_eq.mp h)
    rw [t]
    exact final r.1 r.2.1 r.2.2.1 r.2.2.2.1
  unfold Masks.ind
  split_ifs <;> norm_num
  exact False.elim (by tauto)

private theorem product_avg {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Nonempty D] (f : A → B → C → ℚ) :
    avg (fun x : A × B × C × D => f x.1 x.2.1 x.2.2.1) =
      avg (fun a => avg fun b => avg fun c => f a b c) := by
  simp_rw [avgProd,avgConst]

theorem times {A : Type} [Fintype A] (r : ℚ) (f : A → ℚ) :
    r * avg f = avg (fun x => r * f x) := by
  rw [avg,avg,←mul_div_assoc,mul_sum]

theorem raw_avg (n : ℕ) :
    avg (terminalRate (suffix36 (n:=n) 0)) = (2049/2048:ℚ)^n * probability (test (n:=n)) := by
  let f := fun (y : Ticket) (z : Fin n → Site) (b : Bucket n) =>
    Masks.ind (suffix36 0 y (traces z b))
  have h : probability (test (n:=n)) =
      avg (fun y => avg (fun z => avg (f y z))) :=
    product_avg (D:=Extras n) f
  rw [h,times]
  congr 1
  funext y
  change (∑ z, (1/2048:ℚ)^n * avg (f y z)) = _
  rw [←mul_sum]
  conv_rhs => rw [avg]
  rw [Fintype.card_fun,Fintype.card_fin,
    Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,div_pow,div_pow,one_pow]
  field_simp

#print axioms transfer
#print axioms raw_avg
