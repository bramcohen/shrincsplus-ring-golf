import Alias29ContactsPairHomogeneous
import Alias29ContactsPairIdle
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10800
section
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Status}
  {u b : ℕ} {p : Pick H} {m : Mask} {w : Window} (f : Fin 4 → Bool) (v : Bool) (t : Quad) (X : ℚ)

theorem factoryProduct (u b : ℕ) (h : ∀ j, (g j).live=true → p j=none) (r : Fits 0 g w) (e : Labeling m H)
    (c : colored hue p e) : (∏ j, single u b f (role e j) (g j) (p j) v t X) =
      stripeProduct u b (Fintype.card H) w.k (load p) m f v t X := by
  let S := atAge 0 g 0
  have eq (j : H) : j∈S ↔ (g j).live=true := by simp [S,atAge,(legalAge (r.reach.1 j)).1]
  have dis : ∀ j∈S, p j=none := fun j hj => h j ((eq j).mp hj)
  rw [←prod_sdiff (subset_univ (univ.image e)),prod_image e.injective.injOn,stripeProduct,
    ←r.k,←absentSize]
  congr 1
  · apply freeRoom c S dis
    intro j hj
    have ne : ¬∃ y, e y=j := by simpa using (mem_sdiff.mp hj).2
    rw [role,dif_neg ne]
    split
    · rename_i hj
      rw [dis j hj]
      have l := (eq j).mp hj
      cases a : g j <;> simp [a,Status.live] at l ⊢
    rename_i hj
    rw [singleOff f v t X (mt (eq j).mpr hj)]
    cases p j <;> rfl
  apply prod_congr rfl
  intro y _
  have h0 : (g (e y)).live ≠ true := by
    intro z
    have t := h _ z
    rw [c y] at t
    contradiction
  rw [roleAt,c y,singleOff f v t X h0]

theorem factorySum (u b : ℕ) (h : ∀ j, (g j).live=true → p j=none) (r : Fits 0 g w) (m : Mask) :
    (∑ e : Labeling m H, ∏ j, single u b f (role e j) (g j) (p j) v t X) =
      tallyProduct u b (Fintype.card H) w.k (load p) m f v t X := by
  rw [tallyProduct,←stripeCount,←nsmul_eq_mul,←sum_const, sum_filter]
  apply sum_congr rfl
  intro e _
  split
  · exact factoryProduct f v t X u b h r e ‹_›
  exact uncolored f v t X e ‹_›
abbrev Factory (k : ℕ) (n : Bool → ℕ) := Fin k ⊕ Fin (n false) ⊕ Fin (n true)
def factoryPick (k : ℕ) (n : Bool → ℕ) : Pick (Factory k n)
  | .inl _ => none
  | .inr (.inl _) => some false
  | .inr (.inr _) => some true
def factorySet (k : ℕ) (n : Bool → ℕ) := univ.filter (fun j => factoryPick k n j=none)
def factoryGroup (k : ℕ) (n : Bool → ℕ) := rootGroup (factorySet k n)
variable (k : ℕ) (n : Bool → ℕ)

theorem counts : Fintype.card (Factory k n) = populationSize k n ∧
    (factorySet k n).card=k ∧ load (factoryPick k n)=n := by
  refine ⟨by simp [Factory,populationSize,add_assoc],?_,?_⟩
  · rw [factorySet,card_eq_sum_ones,sum_filter]
    simp [Factory,Fintype.sum_sum_type,factoryPick]
  funext a
  rw [load,card_eq_sum_ones,sum_filter]
  cases a <;> simp [Factory,Fintype.sum_sum_type,factoryPick]

theorem factoryMatrix (u b : ℕ) (m d : Mask) (X : ℕ) :
    atPower (factoryGroup k n) u b f m (factoryPick k n) v d X =
      matrixPower u b (populationSize k n) k n m f v d X := by
  have h : ∀ j, (factoryGroup k n j).live=true → factoryPick k n j=none := by
    intro j
    simp [factoryGroup,rootGroup,factorySet]
    split <;> simp_all [Status.live]
  rw [atPower,matrixPower,(counts k n).1]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [←mul_sum,factorySum f v _ _ u b h (rootFits _)]
  simp only [origin,(counts k n).1,(counts k n).2.1,(counts k n).2.2]
#print axioms factoryMatrix
end

open Contacts Paths Finset _root_.Alias29.Radix
open scoped Classical
section
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Status}
  {u b : ℕ} {p : Pick H} {w : Window} (m : Mask) (f : Fin 4 → Bool) (v : Bool)
  (d : Mask) (F : ℕ → ℚ)
def normalizedPrice (g : H → Status) (u b : ℕ) (p : Pick H) :=
  sumRaw g u b f m p v (fun r z => avg (fun a => Masks.ind (matchesMask b d r z a)) * F (stays r)) /
    (radix b:ℚ)^Fintype.card H

theorem shortPrice (h : weight g u b p ≠ 0) (r : Fits b g w)
    (l : populationSize w.k (load p) ≤ Fintype.card H) :
    normalizedPrice m f v d F g u b p = normalizedPrice m f v d F
      (factoryGroup w.k (load p)) u b (factoryPick w.k (load p)) := by
  let T := factoryGroup w.k (load p)
  let L := factoryPick w.k (load p)
  let A := populationSize w.k (load p)
  let q := Fintype.card H
  let N := (16*radix b)^(q-A)
  have eq (X : ℕ) :
      (pack X (units g u b f m p v d) (degreeOf g u b f m):ℚ) =
      N * (pack X (units T u b f m L v d) (degreeOf T u b f m):ℚ) := by
    rw [←powerEq,←powerEq,matrixEq h r,factoryMatrix,matrixDrop _ _ _ _ _ _ _ _ _ X l]
    simp [N,q,A]
  have bnd (i : Evidence T u b f m) : degreeOf T u b f m i < q+1 := by
    have t := shortDegree T u b f m i
    rw [(counts w.k (load p)).1] at t
    exact lt_of_lt_of_le t (Nat.succ_le_succ l)
  have t := packHomogeneous (q+1) _ _ _ _ N (shortDegree g u b f m) bnd eq F
  rw [normalizedPrice,normalizedPrice,integral,integral,t,(counts w.k (load p)).1]
  have hd : (radix b:ℚ) ≠ 0 := by exact_mod_cast (limits b).1.ne'
  have y : (16:ℚ)^q = 16^(q-A)*16^A := by rw [←pow_add,Nat.sub_add_cancel l]
  have z : (radix b:ℚ)^q = (radix b)^(q-A)*(radix b:ℚ)^A := by rw [←pow_add,Nat.sub_add_cancel l]
  rw [y,z]
  simp only [N,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,mul_pow]
  field_simp
  rw [mul_assoc,mul_comm]
#print axioms shortPrice
end

variable (u b k : ℕ) (n : Bool → ℕ) (m : Mask) (v : Bool) (d : Mask)

abbrev FullEvidence := Σ x : Bits 4,
  Evidence (factoryGroup k n) u b (stencil b x) m

def whole (s : FullEvidence u b k n m) :=
  units (factoryGroup k n) u b (stencil b s.1) m (factoryPick k n) v d s.2
def indexOf (s : FullEvidence u b k n m) :=
  degreeOf (factoryGroup k n) u b (stencil b s.1) m s.2

def panelPower (X : ℕ) :=
  ∑ x : Bits 4, matrixPower u b (populationSize k n) k n m (stencil b x) v d X

theorem powerPanel (X : ℕ) :
    panelPower u b k n m v d X =
      (pack X (whole u b k n m v d) (indexOf u b k n m):ℚ) := by
  rw [pack,Fintype.sum_sigma,Nat.cast_sum,panelPower]
  apply sum_congr rfl
  intro x _
  rw [←factoryMatrix,powerEq];rfl

def ticketPrice (F : ℕ → ℚ) :=
  readPrice (populationSize k n) b (panelPower u b k n m v d) F /
    (radix b:ℚ)^populationSize k n / Fintype.card (Bits 4)

theorem ticketEq (F : ℕ → ℚ) :
    avg (fun x => normalizedPrice m (stencil b x) v d F (factoryGroup k n) u b (factoryPick k n)) =
      ticketPrice u b k n m v d F := by
  let W := whole u b k n m v d
  let D := indexOf u b k n m
  let R := pack 1 W D +1
  have bound (s : FullEvidence u b k n m) : D s < populationSize k n+1 := by
    have y := shortDegree (factoryGroup k n) u b (stencil b s.1) m s.2
    rw [(counts k n).1] at y;exact y
  have t := unpackWeighted R _ W D bound (Nat.lt_succ_self _) F
  rw [avg]
  simp only [normalizedPrice,integral,ticketPrice,readPrice,extractSum,powerPanel,
    Nat.floor_natCast,(counts k n).1]
  rw [←t,Fintype.sum_sigma]
  simp only [sum_div,W,D,whole,indexOf]
#print axioms ticketEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
