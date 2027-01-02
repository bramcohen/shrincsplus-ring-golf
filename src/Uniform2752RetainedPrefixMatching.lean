import Uniform2752RetainedPrefixTape
import Uniform2752LargeSweepReachable
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
noncomputable section
open Finset Contacts Donor
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000
variable {q u : ℕ} (hw : u ≤ 2049) (o : Fin u) (B : Finset (Fin q))

def share (u q m : ℕ) : ℚ := (((u-1)^(q-m) : ℕ) : ℚ) / ((u^q : ℕ) : ℚ)

theorem unit_prod (u : ℕ) :
    (∏ l, unitMass (u := u) B l) = (1 / ((u-1 : ℕ) : ℚ))^(q-B.card) := by
  rw [← prod_mul_prod_compl B]
  have h : (∏ l ∈ B, unitMass (u := u) B l) = 1 :=
    prod_eq_one fun l hl => if_pos hl
  rw [h,one_mul]
  have size : Bᶜ.card = q-B.card := by rw [card_compl,Fintype.card_fin]
  rw [← size,← prod_const]
  exact prod_congr rfl fun l hl => if_neg (mem_compl.mp hl)

theorem owner_mass (width : 2 ≤ u) (v : Fin q → Tape45 u) :
    (1 : ℚ) / Fintype.card (Fin q → Tape45 u) =
      share u q B.card * ∏ l, (tapeLaw hw o B).μ l (v l) := by
  have hu : (0:ℚ) < ((u-1 : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt width
  have pos : (0:ℚ) < u := by exact_mod_cast (show 0 < u by omega)
  change _ = share u q B.card * ∏ l, unitMass (u := u) B l / 2^45
  rw [prod_div_distrib,unit_prod,prod_const,card_univ,Fintype.card_fin]
  unfold share Tape45
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,bitCount,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_pow,
    mul_pow,div_pow,one_pow]
  field_simp

variable {I S : Type} {ok : S → Prop} (tape : I → Fin q → Tape45 u)

theorem records (width : 2 ≤ u) (xs : List (Layer S (Fin q) ok)) (s : S) (hs : ok s)
    (D : Finset I) (same : ∀ i ∈ D, ∀ l, (tape i l).1 = o ↔ l ∈ B)
    (trace : follows (tapeLaw hw o B) tape xs s (initial o B) D) :
    (D.card : ℚ) / Fintype.card (Fin q → Tape45 u) ≤ share u q B.card * suffix xs s := by
  have caps (l : Fin q) : (tapeLaw hw o B).cap l (initial o B l) (projection tape D l) 1 := by
    apply start
    intro y hy
    simp only [projection,mem_image] at hy
    obtain ⟨i,hi,rfl⟩ := hy
    exact same i hi l
  have le := adaptive (tapeLaw hw o B) tape xs s hs _ D (fun _ => 1) caps trace
  rw [prod_const_one,one_mul] at le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left le (show 0 ≤ share u q B.card by
    unfold share; positivity))
  rw [mul_sum]
  have eq (i : I) := owner_mass hw o B width (tape i)
  simp_rw [← eq]
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
end
noncomputable section
open Finset Contacts Donor
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

variable {X S L : Type} [Fintype S] [Fintype L]

/-- A finite envelope to expose the raw transition sum. The actual
estimate uses the basic and excess charges of the matching. -/
def raw (v : Contact S L X) : Layer S L (fun _ => True) where
  next := v.next
  weight := v.cost
  nn s _ := v.hc s
  advance _ _ _ _ := trivial
  price := ∑ s, ∑ l, v.cost s l
  nonneg := sum_nonneg fun s _ => sum_nonneg fun l _ => v.hc s l
  localSum s _ := single_le_sum
    (f := fun u => ∑ l, v.cost u l) (fun u _ => sum_nonneg fun l _ => v.hc u l) (mem_univ s)

theorem raw_sum (vs : List (Contact S L X)) (s : S) :
    suffix (vs.map raw) s = assignments vs s := by
  induction vs generalizing s with
  | nil => rfl
  | cons v vs ih =>
    rw [List.map_cons,suffix,assignments]
    simp only [raw,ih]

variable {I : Type} {q u n : ℕ} [Fintype X] [DecidableEq X]

theorem record_matching (hw : u ≤ 2049) (width : 2 ≤ u) (o : Fin u) (B : Finset (Fin q))
    (tape : I → Fin q → Tape45 u) (v : Fin n → Records S (Fin q) X)
    (s : S) (A : Finset X) (D : Finset I)
    (same : ∀ i ∈ D, ∀ l, (tape i l).1 = o ↔ l ∈ B)
    (trace : follows (tapeLaw hw o B) tape (((List.ofFn v).map Records.contact).map raw)
      s (initial o B) D)
    (ok : Donor.reachable (List.ofFn v) s A) :
    (D.card : ℚ) / Fintype.card (Fin q → Tape45 u) ≤
      share u q B.card * matchTotal (fun i => (v i).contact) A := by
  have h := records hw o B tape width _ s trivial D same trace
  rw [raw_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left (records_matching v s A ok)
    (by unfold share; positivity))
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
