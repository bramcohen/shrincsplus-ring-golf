import TrioEnvelopePair
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
variable (i : Fin 31) (x y : Phys)

def terminalCode (p : Phys) := (p.2 (Fin.last 13)).val
def head41 (p : Phys) := ownerAt (U i) (tag (liftPath p) 0) 13
def start43 (p : Phys) := (4 * head41 i p) % 2049

theorem grow {n : ℕ} (h : frontKey n x = frontKey n y) : frontKey (n*2) x = frontKey (n*2) y := by
  unfold frontKey at *
  simp only [Prod.mk.injEq] at *
  exact ⟨h.1,h.2.1,by rw [←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,h.2.2]⟩
theorem prior13 {n : ℕ} (h : frontKey n x = frontKey n y) : head41 i x = head41 i y := by
  unfold frontKey at h
  simp only [Prod.mk.injEq] at h
  have a (r : ℕ) (hr : r < 13) :
      (tag (liftPath x) 0).leaf (code (U i) r) = (tag (liftPath y) 0).leaf (code (U i) r) := by
    have hs : code (U i) r < 13 := by
      unfold code; split <;> try split_ifs
      all_goals omega
    let s : Fin 13 := ⟨code (U i) r,hs⟩
    exact (pathLeaf (liftPath x) s.castSucc).trans ((congrArg Fin.val (congrFun h.2.1 s)).trans
      (pathLeaf (liftPath y) s.castSucc).symm)
  have b (r : ℕ) (hr : r < 13) (o d : ℕ) :
      through (U i) (tag (liftPath x) 0) r o d = through (U i) (tag (liftPath y) 0) r o d := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [through,through,ih]
      unfold Whole2049.bit
      rw [a r hr]
  have e (r : ℕ) (hr : r ≤ 13) :
      ownerAt (U i) (tag (liftPath x) 0) r = ownerAt (U i) (tag (liftPath y) 0) r := by
    induction r with
    | zero =>
      change (x.1.val+16*0)%U i = (y.1.val+16*0)%U i
      rw [h.1]
    | succ r ih =>
      rw [ownerAt,ownerAt,ih (by omega),b r hr]
  exact e 13 le_rfl

private theorem digits (o k : ℕ) (hk : k < 8) :
    (2*((2*o+k/4%2)%2049)+k/2%2)%2049=((4*o)%2049+k/2)%2049 := by
  rw [←Nat.mod_add_mod,Nat.mul_mod_mod,Nat.mod_add_mod,Nat.mod_add_mod]
  congr 1
  omega
theorem actualLast : (dest i x).val =
    (2*((start43 i x + terminalCode x/2)%2049) + terminalCode x%2)%512 := by
  change (addr i (liftPath x)).val = _
  rw [addrVal]
  have h := lastLeaf (liftPath x)
  change (tag (liftPath x) 0).leaf 13 = terminalCode x at h
  have b (n : ℕ) : Whole2049.bit (tag (liftPath x) 0) 13 n = terminalCode x / 2^(3-(n+1))%2 := by
    unfold Whole2049.bit; rw [h]; rfl
  have e : pos (U i) (tag (liftPath x) 0) 13 2 = (start43 i x + terminalCode x/2)%2049 := by
    change (2*((2*head41 i x + Whole2049.bit (tag (liftPath x) 0) 13 0)%2049)+
      Whole2049.bit (tag (liftPath x) 0) 13 1)%2049 = _
    rw [b,b]
    exact digits _ _ (x.2 (Fin.last 13)).isLt
  rw [e,b]
  simp

private theorem seamLemma (o k l : ℕ) (ho : o<2049) (hk : k<8) (hl : l<8) (ne : k/2 ≠ l/2)
    (eq : (2*((o+k/2)%2049)+k%2)%512 = (2*((o+l/2)%2049)+l%2)%512) :
    k%2=l%2 ∧ (o+k/2=2048 ∧ o+l/2=2049 ∨ o+k/2=2049 ∧ o+l/2=2048) := by
  have a (b : ℕ) (hb : b<8) : (o+b/2)%2049 = if o+b/2<2049 then o+b/2 else o+b/2-2049 := by
    split <;> omega
  rw [a k hk,a l hl] at eq
  split_ifs at eq <;> omega

theorem onlySeam (h : frontKey 8 x = frontKey 8 y) (ne : frontKey 2 x ≠ frontKey 2 y)
    (eq : dest i x = dest i y) :
    terminalCode x%2=terminalCode y%2 ∧
    (start43 i x + terminalCode x/2 = 2048 ∧ start43 i x + terminalCode y/2 = 2049 ∨
     start43 i x + terminalCode x/2 = 2049 ∧ start43 i x + terminalCode y/2 = 2048) := by
  have e := congrArg Fin.val eq
  have root : start43 i x = start43 i y := by unfold start43; rw [prior13 i x y h]
  rw [actualLast,actualLast,←root] at e
  apply seamLemma _ _ _ (Nat.mod_lt _ (by decide)) (x.2 (Fin.last 13)).isLt (y.2 (Fin.last 13)).isLt _ e
  intro v
  unfold frontKey at h ne
  simp only [Prod.mk.injEq] at h
  exact ne (Prod.ext h.1 (Prod.ext h.2.1 v))
#print axioms onlySeam
end
end Short2755.Primary.TrioCross
