import Uniform2752ReusePrefixFee
import Uniform2752ReuseStopped
import Uniform2752ChainServiceNewTiers
import Uniform2752SaltReach
set_option autoImplicit false
/-! 2,752 port of `Uniform2754ChainServiceNewPrice` (`chargeBound`, `blank`, `sparse`). Statement-identical
(generic in `z`, `zn`, tables, lines); the only literals are the label modulus `56` of the 6-bit label, its bias
`1`, the label-width cap `120`, the pool `C+C <= 1024` and the scale `2^96` of `Uniform2752.Salt.stop56`. These come from
the label layout and `Couple`, not from the signature, so they are kept; they must agree with the other agent's
`Uniform2752SaltReach` (`Uniform2752.Salt.stop56`, `stopBits`) (risk R2). Uses the API of the other agent's ports with `S` explicit (`fits S m C k d`, `Charge S ls ...`, `rowsOK S ls ...`; risk R4).  NOT compiled. -/
section
-- NewPrice
namespace Uniform2752.Service.Fee
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp Finset BigOperators
open Alias29.SearchCost
open Alias29.Shortage (Ans merkleNodeOf)
open Uniform2753.Top (label)
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 6000

def approved (q : Pl) (ls : List Line) : Bool :=
  ls.all fun l => decide (0 < l.scale) && l.check q

theorem chargeBound {z : ℝ} {zn C T m d k y extra : ℕ} {ls : List Line}
    {A B : List ℕ} (hz : 1 ≤ z) (hn : z*S ≤ zn) (hc : 0 < C)
    (ha : C < A.length) (hb : C < B.length)
    (hm : 0 < m) (ht : 0 < T) (fit : fits S m C k d = true)
    (app : approved (grid Nat.mul zn C A B) ls = true)
    (pay : Charge S ls m d extra T y) :
    letI : NeZero m := ⟨hm.ne'⟩
    (𝔼 u : Tape C (Fin m), cost z A B (reach u T)) ≤ ((y-extra:ℕ):ℝ)/S := by
  letI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨_,_,i,hi,h⟩ := pay
  have mem : pick ls i ∈ ls := by
    unfold pick
    rw [←List.getElem_eq_getD (h:=hi)]
    exact List.getElem_mem _
  have ok := List.all_eq_true.mp app _ mem
  rw [Bool.and_eq_true,decide_eq_true_eq] at ok
  exact (envelope (b:=k) hc ht _ ok.1 (zero_le_one.trans hz) hn ha hb ok.2).trans
    (Line.paid ok.1 (overhead_ok hm fit ht) h)

theorem blank {z : ℝ} {A B : List ℕ} (a : Tb A) (b : Tb B) (bits C : ℕ) :
    (𝔼 u : Tape C Ans, cost z A B (stop merkleNodeOf label bits C 0 u)) ≤ (S:ℝ)/S := by
  have e (u : Tape C Ans) : stop merkleNodeOf label bits C 0 u = 0 := by
    apply Nat.eq_zero_of_not_pos
    unfold stop
    rw [lt_tauH]
    simp
  simp [e,cost,a.2,b.2,S_pos.ne']

def modulus (b : ℕ) := if b = 6 then 56 else 2^b
def bias (b : ℕ) := if b = 6 then 1 else 0

theorem sparse {z : ℝ} {zn : ℕ} (hz : 1 ≤ z) (hn : z*S ≤ zn)
    {l r : Shp} {A B : List ℕ} {bits n C d k : ℕ} {ls : List Line} {rs : List Row}
    (x : PaidTable z l A) (y : PaidTable z r B)
    (hl : l.cap = C) (hr : r.cap = C)
    (hc : 0 < C) (ha : C < A.length) (hb : C < B.length)
    (low : bits ≤ 120) (small : bits = 6 → C+C ≤ 1024)
    (fit : fits (modulus bits) C k d = true)
    (app : approved (grid Nat.mul zn C A B) ls = true)
    (rows : rowsOK S ls (modulus bits) d (bias bits) n 0 S rs = true) :
    PaidTable z (.join bits n l r) (S :: expand 0 rs) := by
  obtain ⟨mon,h⟩ := sheet rows
  refine ⟨⟨mon,rfl⟩,?_⟩
  intro j hj
  change j ≤ n at hj
  have eq := hl.trans hr.symm
  have f := stopped merkleNodeOf label z hz bits n j l r eq
    (fun i => (A.getD i 0:ℝ)/S) (fun i => (B.getD i 0:ℝ)/S) x.2
    (fun i hi => y.2 i (hi.trans eq.le))
  refine f.trans ?_
  change (𝔼 u : Tape l.cap Ans, cost z A B (stop merkleNodeOf label bits l.cap j u)) ≤ _
  rw [hl]
  rcases Nat.eq_zero_or_pos j with e|ht
  · subst j; exact blank x.1 y.1 bits C
  have pay := h j ht hj
  by_cases ne : bits = 6
  · subst bits
    let v := (S :: expand 0 rs).getD j 0
    have bound : 1 ≤ v ∧ v ≤ 2^96 := ⟨pay.1,pay.2.1⟩
    have fee := chargeBound (m:=56) (extra:=1) hz hn hc ha hb (by decide) ht fit app pay
    have hz' := zero_le_one.trans hz
    have sp := S_pos
    refine (Uniform2752.Salt.stop56 C j (small rfl) (cost z A B)
      (by intro i; unfold cost; positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_left fee (by positivity)).trans ?_
    change (1+1/(2:ℝ)^96)*(((v-1:ℕ):ℝ)/S) ≤ (v:ℝ)/S
    rw [←mul_div_assoc,div_le_div_iff_of_pos_right sp,Nat.cast_sub bound.1,Nat.cast_one]
    have high : (v:ℝ) ≤ 2^96 := by exact_mod_cast bound.2
    linarith
  · rw [Uniform2752.Salt.stopBits bits C j low ne]
    simp only [modulus,bias,if_neg ne] at fit pay
    simpa only [Nat.sub_zero] using chargeBound hz hn hc ha hb (by positivity) ht fit app pay

#print axioms sparse
end
end Uniform2752.Service.Fee
end
