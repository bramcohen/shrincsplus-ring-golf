import TrioBranches
import TrioAliasRate
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 250000
set_option maxRecDepth 9000
variable (i : Fin 31) (x y : Phys)
private theorem bitCase (o a b : ℕ) (ha : a<8) (hb : b<8)
    (h : (o+a/2=2048 ∧ o+b/2=2049 ∨ o+a/2=2049 ∧ o+b/2=2048)) :
    (a/4=b/4 → o+2*(a/4)=2048) ∧ (a/4 ≠ b/4 → o=2047) := by omega
theorem seamCases (h : frontKey 8 x = frontKey 8 y) (ne : frontKey 2 x ≠ frontKey 2 y)
    (eq : dest i x = dest i y) :
    (frontKey 4 x = frontKey 4 y → start43 i x+2*(terminalCode x/4)=2048) ∧
    (frontKey 4 x ≠ frontKey 4 y → start43 i x=2047) := by
  have t := bitCase _ _ _ (x.2 (Fin.last 13)).isLt (y.2 (Fin.last 13)).isLt (onlySeam i x y h ne eq).2
  have ok : frontKey 4 x = frontKey 4 y ↔ terminalCode x/4 = terminalCode y/4 := by
    unfold frontKey at h ⊢
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨fun e => e.2.2,fun a => ⟨h.1,h.2.1,a⟩⟩
  exact ⟨fun e => t.1 (ok.mp e), fun e => t.2 (mt ok.mpr e)⟩
open Trio.Joint
theorem startEq (hi : layer i = 0) :
    start43 i x = (4 * ((encode x).val/8 % 2049)) % 2049 := by
  have e : underlying (liftPath x) = x := by
    refine Prod.ext ?_ rfl
    apply Fin.ext
    change (x.1.val + 16*0)%16=x.1.val
    omega
  have ui : U i = 16 := by simp [U,hi]
  have off : offset 13 = 41 := by
    have a := endOffset
    rw [show 14 = 13+1 from rfl,nextOffset] at a
    change offset 13 + 3 = 44 at a
    omega
  unfold start43 head41
  rw [ui,rootIn _ _ (by decide),off,Trio.Joint.read,wire,e]
  rfl
private theorem keyEq (n m : ℕ)
    (h : (4*(n/8%2049))%2049 = (4*(m/8%2049))%2049)
    (w : n/8/2049*8+n%8 = m/8/2049*8+m%8) : n=m := by
  have e : n/8%2049 = m/8%2049 := by
    let a := n/8%2049
    let b := m/8%2049
    have ha : a < 2049 := Nat.mod_lt _ (by decide)
    have hb : b < 2049 := Nat.mod_lt _ (by decide)
    have x : ((1537*(4*a%2049))%2049) = a := by
      rw [Nat.mul_mod_mod,←Nat.mul_assoc]
      omega
    have y : ((1537*(4*b%2049))%2049) = b := by
      rw [Nat.mul_mod_mod,←Nat.mul_assoc]
      omega
    exact x.symm.trans ((congrArg (fun t => (1537*t)%2049) h).trans y)
  omega
theorem startAtom (hi : layer i = 0) (j : ℕ) :
    umean Phys (fun p => if start43 i p=j then (1:ℚ) else 0) ≤ 1/2048 := by
  let code (p : Phys) : Fin (2^37) := ⟨(encode p).val/8/2049*8+(encode p).val%8, by
      have := (encode p).isLt
      omega⟩
  have card : (univ.filter (fun p => start43 i p=j)).card ≤ (2^37:ℕ) := by
    apply le_trans _ (Fintype.card_fin (2^37)).le
    apply card_le_card_of_injOn code (fun _ _ => mem_univ _)
    intro p hp q hq he
    have v := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    rw [startEq i p hi,startEq i q hi] at v
    have w := congrArg Fin.val he
    dsimp [code] at w
    apply encodeInj
    apply Fin.ext
    exact keyEq _ _ v w
  unfold umean
  rw [Trio.card]
  simp only [sum_boole,Nat.cast_pow,Nat.cast_ofNat]
  apply (div_le_div_of_nonneg_right (Nat.cast_le (α:=ℚ) |>.mpr card) (by positivity : (0:ℚ) ≤ 2^48)).trans
  norm_num

variable (T : ℕ → ℚ → ℚ) (B : Helpers i) (R : Matrix (load i))
def step43 := ∑ p, ∑ q, if frontKey 4 p = frontKey 4 q ∧ frontKey 2 p ≠ frontKey 2 q
    then exactTerm T i B R p q else 0
def step42 := ∑ p, ∑ q, if frontKey 8 p = frontKey 8 q ∧ frontKey 4 p ≠ frontKey 4 q
    then exactTerm T i B R p q else 0
def through41 := ∑ p, ∑ q, if frontKey 8 p = frontKey 8 q then 0 else exactTerm T i B R p q
theorem classify : fullEarlier T i B R = step43 i T B R + step42 i T B R + through41 i T B R := by
  unfold fullEarlier step43 step42 through41
  simp only [←sum_add_distrib]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  by_cases a : frontKey 2 p = frontKey 2 q
  · have b : frontKey 4 p = frontKey 4 q := grow p q a
    have c : frontKey 8 p = frontKey 8 q := grow p q b
    simp only [a,b,c,ne_eq,not_true_eq_false,and_false,if_true,if_false,add_zero]
  by_cases b : frontKey 4 p = frontKey 4 q
  · have c : frontKey 8 p = frontKey 8 q := grow p q b
    simp only [a,b,c,ne_eq,not_true_eq_false,not_false_eq_true,and_false,if_true,if_false,add_zero,and_self]
  by_cases c : frontKey 8 p = frontKey 8 q <;> simp only [a,b,c,ne_eq,not_false_eq_true,false_and,if_true,if_false,add_zero,zero_add,and_self]

theorem earlierAmount : amount i (fullEarlier T i) =
    amount i (step43 i T) + amount i (step42 i T) + amount i (through41 i T) := by
  unfold amount
  rw [←mul_add,←mul_add,←umean_add,←umean_add]
  congr 1
  apply umean_congr
  intro b
  rw [←umean_add,←umean_add]
  exact umean_congr fun r => classify i T b r
#print axioms earlierAmount
#print axioms seamCases
#print axioms startAtom
end
end Short2755.Primary.TrioCross
