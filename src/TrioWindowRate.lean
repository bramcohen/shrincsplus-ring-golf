import TrioWindow
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
open Cert (exactMean)
open Shared RootIndividual
namespace Window
open Trio.Joint (wire Wire encode offset)
abbrev Suf := Fin 32768
def at40 (o : ℕ) (x : Suf) := (2048*o+x.val/16)%2049
def atEnd (o : ℕ) (x : Suf) := (2*((16384*o+x.val/2)%2049)+x.val%2)%512
def mu : ℚ := 144/2048

private theorem atom {P : Suf → Prop} [DecidablePred P] (f : Suf → ℕ × ℕ) (a b : ℕ)
    (hs : ∀ x, P x → (f x).1 < a ∧ (f x).2 < b)
    (hi : ∀ x y, P x → P y → f x=f y → x=y) :
    umean Suf (fun x => if P x then 1 else 0) ≤ (a:ℚ)*b/32768 := by
  let A := univ.filter P
  have hc : A.card ≤ a*b := by
    have maps : Set.MapsTo f ↑A ↑(range a ×ˢ range b) := by
      intro x hx
      exact mem_product.mpr ⟨mem_range.mpr (hs x (mem_filter.mp hx).2).1,
        mem_range.mpr (hs x (mem_filter.mp hx).2).2⟩
    have hinj : Set.InjOn f ↑A :=
      fun x hx y hy => hi x y (mem_filter.mp hx).2 (mem_filter.mp hy).2
    simpa only [card_product,card_range] using card_le_card_of_injOn f maps hinj
  unfold umean
  simp only [Suf,Fintype.card_fin,sum_boole,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by norm_num)

private theorem invert (o : ℕ) (x y : Suf) (a : x.val%16=y.val%16)
    (h : start (at40 o x) = start (at40 o y)) : x=y := by
  have inv (u : ℕ) : ((1793 * start u+1025)%2049)=u%2049 := by
    unfold start
    rw [←Nat.mod_add_mod,Nat.mul_mod_mod,Nat.mod_add_mod]
    omega
  have eq := congrArg (fun n => (1793*n+1025)%2049) h
  rw [inv,inv,at40,at40,Nat.mod_mod,Nat.mod_mod] at eq
  apply Fin.ext
  have := x.isLt
  have := y.isLt
  omega

theorem seamRate (o : ℕ) :
    umean Suf (fun x => (seam (at40 o x):ℚ)) ≤ 15/2048 := by
  simp only [seam,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  apply le_trans (atom (fun x => (x.val%16,start (at40 o x)-2034)) 16 15 ?_ ?_) (by norm_num)
  · intro x h
    have ht : start (at40 o x)<2049 := Nat.mod_lt _ (by decide)
    simp only
    omega
  · intro x y hx hy e
    simp only [Prod.mk.injEq] at e
    exact invert o x y e.1 (by omega)

theorem dstRate (o a : ℕ) :
    umean Suf (fun x => if a = atEnd o x then 1 else 0) ≤ 9/4096 := by
  apply le_trans (atom (fun x => (x.val/4096,((16384*o+x.val/2)%2049)/256)) 8 9 ?_ ?_) (by norm_num)
  · intro x h
    have := x.isLt
    simp only
    omega
  · intro x y hx hy e
    simp only [Prod.mk.injEq] at e
    have eq := hx.symm.trans hy
    unfold atEnd at eq
    have aux (v k : ℕ) : (2*v+k%2)%512=2*(v%256)+k%2 := by omega
    rw [aux,aux] at eq
    have h1 : (16384*o+x.val/2)%2049=(16384*o+y.val/2)%2049 := by omega
    apply Fin.ext
    omega

theorem srcRate (o a k : ℕ) :
    umean Suf (fun x => if landing (at40 o x) k = a then 1 else 0) ≤
      if k%2=a%2 then 9/2048 else 0 := by
  have aux (v : ℕ) : (2*v+k%2)%512=2*(v%256)+k%2 := by omega
  split
  · apply le_trans (atom (fun x => (x.val%16,((start (at40 o x)+k/2)%2049)/256)) 16 9 ?_ ?_) (by norm_num)
    · intro x _
      simp only
      omega
    · intro x y hx hy e
      simp only [Prod.mk.injEq] at e
      have eq := hx.trans hy.symm
      unfold landing at eq
      rw [aux,aux] at eq
      have h1 : (start (at40 o x)+k/2)%2049=(start (at40 o y)+k/2)%2049 := by omega
      have lo : start (at40 o x)<2049 := Nat.mod_lt _ (by decide)
      have hi : start (at40 o y)<2049 := Nat.mod_lt _ (by decide)
      exact invert o x y e.1 (by omega)
  · rename_i h
    have ne (x : Suf) : landing (at40 o x) k ≠ a := by
      unfold landing
      rw [aux]
      omega
    simp [ne,umean_const]
#print axioms srcRate
#print axioms dstRate
#print axioms seamRate
end Window
end
end Short2755.Primary.TrioCross
