import PairLeavesGuard
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
open ShrincsGolfCandidate.CodeW Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
structure Triple where
  a : ℕ
  b : ℕ
  c : ℕ

def testWord (f : Word → ℕ) := pack (fun h => decide (f h = 1)) (words 14)
def code (m : Mask) (t : Word) : Triple :=
  ⟨testWord (same m t),testWord (near m t),testWord (fun _ => choose3 m false true true)⟩
def dot (x y : ℕ) := (x &&& y) % 511

def fast (k : Fin 3) (x y : Triple) :=
  if k = 0 then dot x.a y.a + dot x.b y.b + dot x.c y.c + dot x.c y.c
  else if k = 1 then dot x.a y.b + dot x.b y.a + dot x.c y.c + dot x.c y.c
  else dot x.a y.c + dot x.b y.c + dot x.c y.a + dot x.c y.b

def Binary (f : Word → ℕ) := ∀ h, f h = 0 ∨ f h = 1

theorem dotEq (f g : Word → ℕ) (hf : Binary f) (hg : Binary g) :
    dot (testWord f) (testWord g) =
      ∑ v : Rank, f (digitsOf 14 v.val) * g (digitsOf 14 v.val) := by
  unfold dot testWord
  rw [pand,←countMask]
  apply sum_congr rfl
  intro v _
  rcases hf (digitsOf 14 v.val) with a|a <;> rcases hg (digitsOf 14 v.val) with b|b <;> simp [a,b]

theorem sameB (m : Mask) (t : Word) : Binary (same m t) := by
  intro h
  unfold same choose3
  split <;> simp

theorem nearB (m : Mask) (t : Word) : Binary (near m t) := by
  intro h
  unfold near choose3
  split <;> simp

theorem farB (m : Mask) : Binary (fun _ => choose3 m false true true) := by
  intro h
  unfold choose3
  split <;> simp

theorem fastEq (k : Fin 3) (m n : Mask) (t u : Word) :
    fast k (code m t) (code n u) = jointCount k m n t u := by
  apply Eq.trans _ (rankWeight (together k m n t u))
  unfold fast code
  simp only [dotEq _ _ (sameB _ _) (sameB _ _),dotEq _ _ (sameB _ _) (nearB _ _),
    dotEq _ _ (sameB _ _) (farB _),dotEq _ _ (nearB _ _) (sameB _ _),
    dotEq _ _ (nearB _ _) (nearB _ _),dotEq _ _ (nearB _ _) (farB _),
    dotEq _ _ (farB _) (sameB _ _),dotEq _ _ (farB _) (nearB _ _),
    dotEq _ _ (farB _) (farB _), together,joinCounts]
  split_ifs <;> simp only [sum_add_distrib]

#print axioms fastEq
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert.Pair
