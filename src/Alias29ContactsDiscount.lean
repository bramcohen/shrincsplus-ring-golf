import Alias29ContactsOrient
import Alias29ContactsKeys
namespace Short2755.Primary.RootGame.Alias29.FastPairs
open PhysicalRanks Contacts Finset
set_option maxRecDepth 6000
set_option maxHeartbeats 300000

def scoreF (d : Site) (i j : Key) := directional d (word i) (word j)
def groupedPrice (f : Site → Key → Key → Nat) (d : Site) : Nat :=
  ∑ i : Rank, ∑ j : Rank, f d i.1 j.1
abbrev groupPrice := groupedPrice scoreF

theorem readRow (i n : Nat) : row i n = ∑ j ∈ range n, term i j := by
  induction n with
  | zero => simp [row]
  | succ n ih => rw [row,sum_range_succ,ih,add_comm]
theorem readBlock (n : Nat) : block 0 n = ∑ i ∈ range n, row i 165 := by
  induction n with
  | zero => simp [block]
  | succ n ih => rw [block,sum_range_succ,ih,add_comm,Nat.zero_add]

theorem unpackShape (a b : GuardWord) :
    combine a.a a.b a.c b.a b.b b.c = directional 0 a b +
    18446744073709551616 * ∑ d ∈ shifts,directional d a b := by
  have e (f : Site → Nat) : ∑ d ∈ shifts,f d =
      f 512 + (f 1537 + (f 513 + (f 1536 + (f 1024 + f 1025)))) := by
    unfold shifts
    rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
        sum_insert (by decide),sum_insert (by decide),sum_singleton]
  rw [e (fun d => directional d a b),subtotal0,subtotal1,subtotal2,subtotal3,subtotal4,
    subtotal5,subtotal6,combine]
  ring

theorem unpackTerm (i j : Key) :
    term i j = weight i * (weight j * (directional 0 (word i) (word j) +
      18446744073709551616 * ∑ d ∈ shifts,directional d (word i) (word j))) := by
  rw [←unpackShape,←multiplicityEq,←multiplicityEq,←mul_assoc]
  change term i j = (multiplicity i * multiplicity j) *
    combine (aa i) (bb i) (cc i) (aa j) (bb j) (cc j)
  unfold term
  dsimp only
  split
  · rename_i e;rw [e,zero_mul]
  · rfl

theorem fromWeights (f : Key → Nat) :
    (∑ i : Key, weight i * f i) = ∑ i : Rank, f i.1 := by
  rw [Fintype.sum_sigma]
  simp

theorem weightsTwo (f : Key → Key → Nat) :
    (∑ i : Rank, ∑ j : Rank, f i.1 j.1) =
      ∑ i : Key, ∑ j : Key, weight i * (weight j * f i j) := by
  rw [←fromWeights (fun i => ∑ j : Rank, f i j.1)]
  refine sum_congr rfl fun i _ => ?_
  rw [←fromWeights (f i),mul_sum]

theorem rearrange {I : Type} [Fintype I] (f : Site → I → I → Nat) (v : Nat) :
    (∑ i, ∑ j, f 0 i j) + v*(∑ d ∈ shifts, ∑ i, ∑ j,f d i j) =
      ∑ i, ∑ j, (f 0 i j + v*(∑ d ∈ shifts, f d i j)) := by
  rw [sum_comm (s:=shifts),mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s:=shifts),mul_sum,←sum_add_distrib]


theorem readNatural (n : Nat) (f : Nat → Nat) :
    (∑ i : Fin n,f i.val) = ∑ i ∈ range n,f i := Fin.sum_univ_eq_sum_range _ _

theorem table (f : Key → Key → Nat) (h : ∀ i j, f i j = term i.val j.val) :
    (∑ i,∑ j,f i j) = block 0 165 := by
  refine Eq.trans ?_ (readBlock _).symm
  refine Eq.trans ?_ (readNatural 165 (fun i => row i 165))
  refine sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (readRow i.val 165).symm
  refine Eq.trans ?_ (readNatural 165 (term i.val))
  exact sum_congr rfl fun j _ => h i j

theorem oriented (f : Site → Key → Key → Nat) (v : Nat)
    (h : ∀ i j : Key, term i.val j.val = weight i * (weight j *
      (f 0 i j + v*∑ d ∈ shifts,f d i j))) :
    groupedPrice f 0 + v * ∑ d ∈ shifts, groupedPrice f d =
    71034368512 + 18446744073709551616 * 129751688324 := by
  let g := fun i j => f 0 i j + v*∑ d ∈ shifts,f d i j
  have r := rearrange (fun d (i j : Rank) => f d i.1 j.1) v
  have t := table (fun i j => weight i * (weight j * g i j)) (fun i j => (h i j).symm)
  exact r.trans ((weightsTwo g).trans (t.trans pairCounts))

theorem packedDiscount : groupedPrice scoreF 0 +
    18446744073709551616 * ∑ d ∈ shifts, groupedPrice scoreF d =
    71034368512 + 18446744073709551616 * 129751688324 := by
  exact oriented scoreF 18446744073709551616 unpackTerm
#print axioms packedDiscount
theorem lowBound (f : Site → Key → Key → Nat) (h : ∀ i j, f 0 i j ≤ 2*(2*(2*(2*(1020*1020))))) : groupedPrice f 0 < 18446744073709551616 := by
  have cap {I : Type} [Fintype I] (n z : Nat) (sz : Fintype.card I=n) (f : I → Nat)
      (h : ∀ i, f i ≤ z) : (∑ i,f i) ≤ n*z := by
    apply le_trans (sum_le_sum (fun i _ => h i))
    rw [sum_const,card_univ,sz,smul_eq_mul]
  unfold groupedPrice
  exact lt_of_le_of_lt (cap 255 (255*(2*(2*(2*(2*(1020*1020)))))) cardRank _
    (fun _ => cap 255 _ cardRank _ (fun _ => h _ _))) (by decide)

theorem lowerComponent : groupedPrice scoreF 0 < 18446744073709551616 := by
  refine lowBound scoreF ?_
  intro i j
  unfold scoreF directional
  have upper (a b : End) : rebate (countBoth a b) ≤ 1020*1020 := by
    unfold rebate
    by_cases e : countBoth a b ≤ 1020
    · exact Nat.mul_le_mul e (Nat.sub_le ..)
    · rw [Nat.sub_eq_zero_of_le (by omega),mul_zero];omega
  have cap {I : Type} [Fintype I] (n z : Nat) (sz : Fintype.card I=n) (f : I → Nat)
      (h : ∀ i, f i ≤ z) : (∑ i,f i) ≤ n*z := by
    apply le_trans (sum_le_sum (fun i _ => h i))
    rw [sum_const,card_univ,sz,smul_eq_mul]
  have bt : Fintype.card Bool = 2 := Fintype.card_bool
  refine cap _ _ bt _ (fun _ => cap _ _ bt _ (fun _ =>
    cap _ _ bt _ (fun _ => cap _ _ bt _ (fun _ => upper _ _))))

theorem discounts : groupedPrice scoreF 0 = 71034368512 ∧
    (∑ d ∈ shifts, groupedPrice scoreF d) = 129751688324 := by
  have aux (a b : Nat) (e : a < 18446744073709551616)
      (h : a + 18446744073709551616 * b = 71034368512 + 18446744073709551616*129751688324) :
      a = 71034368512 ∧ b = 129751688324 := by omega
  exact aux (groupedPrice scoreF 0) (∑ d ∈ shifts, groupedPrice scoreF d) lowerComponent packedDiscount

#print axioms discounts
end Short2755.Primary.RootGame.Alias29.FastPairs
-- probe orig032 1231
