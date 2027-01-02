import Alias29ContactsPairWeight
import Alias29ContactsPairSupply
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1450000
set_option maxRecDepth 11800
section
section
def allBand (n : ℕ) := List.replicate (n-min 4 n) 1 ++
    List.replicate (min 4 n-min 2 n) 2 ++ List.replicate (min 2 n) (4:ℕ)
theorem allLength (n : ℕ) : (allBand n).length=n := by
  simp only [allBand,List.length_append,List.length_replicate];omega
def wideCount (n d : ℕ) :=
  ∑ s ∈ (univ : Finset (Fin (allBand n).length)).powerset with s.card=d, ∏ j ∈ s,(allBand n).get j

theorem widePolynomial (n x y : ℕ) :
    wideBlock n x y = ∑ d ∈ range (n+1), wideCount n d * (x+y)^d := by
  have t : wideBlock n x y =
      ∏ j, (1+(allBand n).get j * (x+y)) := by
    let f := fun z : ℕ => 1+z*(x+y)
    have e : ((allBand n).map f).prod = ∏ j, f ((allBand n).get j) := by
      have a : (List.ofFn (allBand n).get).map f = (allBand n).map f := by rw [List.ofFn_get]
      rw [←a,List.map_ofFn,List.prod_ofFn];rfl
    apply Eq.trans _ e
    simp only [allBand,List.map_append,List.map_replicate,List.prod_append,List.prod_replicate,
      wideBlock,f,mul_add,←add_assoc]
    ac_rfl
  let S := (univ : Finset (Fin (allBand n).length)).powerset
  have c : ∀ s∈S, s.card ∈ range (n+1) := by
    intro s _
    have e := card_le_univ s
    rw [Fintype.card_fin] at e;have y := allLength n
    exact mem_range.mpr (by omega)
  rw [t,prod_one_add,←sum_fiberwise_of_maps_to c]
  apply sum_congr rfl
  intro d _
  rw [wideCount,sum_mul]
  apply sum_congr rfl
  intro s h
  rw [prod_mul_distrib,prod_const,(mem_filter.mp h).2]

theorem wideExpanded (n x y : ℕ) :
    wideBlock n x y = ∑ d ∈ range (n+1), ∑ e ∈ range (d+1),
      (wideCount n d * d.choose e) * (x^e * y^(d-e)) := by
  rw [widePolynomial]
  apply sum_congr rfl
  intro d _
  rw [add_pow,mul_sum]
  apply sum_congr rfl
  intro e _
  simp only [Nat.cast_id];ring

theorem wideBound (n d e : ℕ) (l : d≤n) (h : e≤d) :
    wideCount n d * d.choose e < wideBase n := by
  rw [wideBase,wideExpanded]
  simp only [one_pow,mul_one]
  rw [add_comm]
  apply Nat.lt_succ_of_le
  exact (single_le_sum (f:=fun i => wideCount n d * d.choose i) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (Nat.lt_succ_of_le h))).trans
      (single_le_sum (f:=fun a => ∑ i∈range (a+1),wideCount n a * a.choose i)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le l)))
#print axioms wideBound
end

def wideTerm (n e l : ℕ) :=
  if e+l≤n then wideCount n (e+l)*(e+l).choose e else 0

theorem wideUnpack (q n : ℕ) (h : n≤q) (d e : ℕ) (v : d≤n) (r : e≤d) :
    unpack (wideBase n) (wideCode q n) (slotIndex q d e) = wideCount n d * d.choose e := by
  let f := fun a : ℕ => wideTerm n (a%(q+1)) (a/(q+1))
  let R := wideBase n
  have z : wideCode q n = _root_.Alias29.Radix.encode R ((q+1)^2) f := by
    let t := fun j l => wideTerm n j l * R^(j+(q+1)*l)
    have y : _root_.Alias29.Radix.encode R ((q+1)^2) f =
        ∑ a ∈ range ((q+1)^2), t (a%(q+1)) (a/(q+1)) := by
      simp only [_root_.Alias29.Radix.encode,f,t,Nat.mod_add_div]
    rw [wideCode,wideExpanded,y,collectSlots q n h t]
    · apply sum_congr rfl
      intro k a
      apply sum_congr rfl
      intro j b
      have w : j+(k-j)=k := by simp only [mem_range] at b;omega
      simp only [t,wideTerm,w,if_pos (Nat.le_of_lt_succ (mem_range.mp a)),pow_add,pow_mul,R]
    intro j l p
    simp [t,wideTerm,if_neg (not_le.mpr p)]
  have m (a : ℕ) (_ : a<(q+1)^2) : f a<R := by
    unfold f wideTerm
    split
    · exact wideBound _ _ _ (by assumption) (Nat.le_add_right _ _)
    exact Nat.lt_of_lt_of_le (by decide : 0<1) (Nat.le_add_right _ _)
  obtain ⟨a,b,c⟩ := slotBounds q d e r (v.trans h)
  rw [z,extract _ (show 0<R by unfold R wideBase;omega) _ _ m _ a]
  simp only [f,wideTerm,b,c,show e+(d-e)=d by omega,if_pos v]

theorem wideSimple (n d : ℕ) (h : d≤n) :
    unpack (wideBase n) (wideBlock n (wideBase n) 0) d = wideCount n d := by
  have t : wideBlock n (wideBase n) 0 = _root_.Alias29.Radix.encode (wideBase n) (n+1) (wideCount n) := by
    rw [widePolynomial,_root_.Alias29.Radix.encode,add_zero]
  have a (j : ℕ) (l : j<n+1) : wideCount n j < wideBase n := by
    simpa using wideBound n j 0 (Nat.le_of_lt_succ l) (Nat.zero_le _)
  rw [t,extract _ (by unfold wideBase;omega) _ _ a _ (Nat.lt_succ_of_le h)]
#print axioms wideUnpack
#print axioms wideSimple
end

variable (u b q k : ℕ) (i j : Bool) (B : ℕ → Bill) (cut : ℕ)
def mixedHead (d : ℕ) :=
  ∑ e ∈ range (d+1), d.choose e *
    rowsOf u b q (origin k) i j (lanes e (d-e)) (B d) (decide (cut≤k+d))
def mixedSum (n : ℕ) (P : ℕ → ℕ) (d : ℕ) :=
  unpack (wideBase n) (wideBlock n (wideBase n) 0) d * P d

theorem mixedBound (d : ℕ) (v : d≤q-k) (h : orderedBill (B d)) :
    rowHead u b q (wideBase (q-k)) (wideCode q (q-k)) (origin k) i j B cut d ≤
      wideCount (q-k) d * mixedHead u b q k i j B cut d := by
  rw [rowHead,mixedHead,mul_sum]
  apply sum_le_sum
  intro e he
  rw [wideUnpack q (q-k) (by omega) d e v (Nat.le_of_lt_succ (mem_range.mp he)),mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (channelUpper _ _ _ _ _ _ _ _ _ h))

theorem mixedRow (h : k≤q) (o : ∀ d, orderedBill (B d)) (P : ℕ → ℕ)
    (y : ∀ d, d≤q-k → mixedHead u b q k i j B cut d ≤ P d * costUnit b (k+d))
    (C : ℕ)
    (p : paySum (q-k) 2048 (mixedSum (q-k) P) ≤ C * 2048^(q-k)) :
    fusedRow u b q 2048 (wideBase (q-k)) (wideCode q (q-k)) (origin k) i j B cut ≤
      C * fusedDen b q 2048 := by
  refine aggregateRow _ _ _ _ _ _ _ _ _ _ _ (by simpa [origin] using h) _ _ ?_ p
  intro d hd
  apply (mixedBound u b q k i j B cut d hd (o d)).trans
  rw [mixedSum,wideSimple (q-k) _ hd,mul_assoc]
  exact Nat.mul_le_mul_left _ (y d hd)
#print axioms mixedRow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
