import RootJoint
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal
open Shared ShrincsGolfCandidate.CodeW Windows Credit Coverage Measure Finset RootBudget RootPrice
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

variable (U : ℕ) {q : ℕ} (v : Fin q → Front) (x y : Fin q → Guard)
theorem lastLt (t : Choice) : ownerAt U t 14 < 512 := by
  change through U t 13 (ownerAt U t 13) (width U 13) < 512
  have w : width U 13 = 3 := rfl
  rw [w,through,step,if_pos (show 13=13 ∧ 2+1=width U 13 from ⟨rfl,rfl⟩)]
  exact Nat.mod_lt _ (by decide)

theorem lastVal (i : Fin 31) (p : Front) (g : Guard) :
    (home i p).val = ownerAt (16*2^layer i) (attach p g) 14 := by
  rw [homeEq i p g]
  exact Nat.mod_eq_of_lt (lastLt _ _)

def body (t : Choice) := ∀ r < 14, ∀ d < width U r,
  sent U (history v x) r d (RootPrice.sib U t r d) (t.digit (code U r) d) ∨
    Known U (history v x) r (d+1) (RootPrice.sib U t r d)

theorem before (p : Front) (g h : Guard) :
    body U v x (attach p g) → body U v y (attach p h) := by
  intro H r hr d hd
  have se : RootPrice.sib U (attach p h) r d = RootPrice.sib U (attach p g) r d := by
    unfold RootPrice.sib Whole2049.bit
    rw [loc U p h g (.inl hr),lf p h g (early U hr)]
  rw [se,dg p h g (early U hr)]
  exact (H r hr d hd).imp (send v x y _ hr _ _ _) (known v x y _ (.inl hr))

def blank : Front := (0,fun _ => 0,fun _ => 0)
def test (g h : Guard) (d : ℕ) :=
  meets 14 d (attach blank g) (attach blank h) ∨ d = 2 ∧ leafSent (attach blank g) (attach blank h)
theorem testEq (p r : Front) (g h : Guard) (d : ℕ) :
    (meets 14 d (attach p g) (attach r h) ∨ d = 2 ∧ leafSent (attach p g) (attach r h)) ↔
      test g h d := by
  have l (p : Front) (g : Guard) : (attach p g).leaf 14 = g.1.val := by
    change ((attach p g).lf (Fin.last 14)).val = _
    simp only [attach,Fin.snoc_last]
  have w (p : Front) (g : Guard) : (attach p g).digits 14 = digitsOf 14 g.2.val := by
    change digitsOf 14 ((attach p g).wd (Fin.last 14)).val = _
    simp only [attach,Fin.snoc_last]
  simp only [test,meets,leafSent,Choice.digit,l,w]

variable (i : Fin 31) (b : Fin (load i) → Front) (a : Fin (load i) → Guard) (j : Fin 512)
def gate (g : Guard) := ∀ d < 3, ∃ n, home i (b n) = j ∧ test g (a n) d
def pre (p : Front) := body (16*2^layer i) b (fun _ => (0,0)) (attach p (0,0))
theorem factorPass (p : Front) (g : Guard) (e : home i p = j) :
    RootPrice.passes (16*2^layer i) (history b a) (attach p g) ↔
      pre i b p ∧ gate i b a j g := by
  constructor
  · intro h
    refine ⟨before _ b a _ p g _ h.1,?_⟩
    intro d hd
    obtain ⟨_,⟨n,rfl⟩,w,t⟩ := h.2 d hd
    refine ⟨n,?_,(testEq p (b n) g (a n) d).mp t⟩
    rw [← e]
    exact Fin.ext ((lastVal i (b n) (a n)).trans (w.trans (lastVal i p g).symm))
  · rintro ⟨h,s⟩
    refine ⟨before _ b _ a p _ g h,?_⟩
    intro d hd
    obtain ⟨n,nj,t⟩ := s d hd
    refine ⟨_,⟨n,rfl⟩,?_,(testEq p (b n) g (a n) d).mpr t⟩
    exact (lastVal i (b n) (a n)).symm.trans
      ((congrArg Fin.val (nj.trans e.symm)).trans (lastVal i p g))

def preScore (p : Front) : ℚ :=
  if home i p = j ∧ pre i b p then scale * ((slot (layer i) : ℚ)/Zm) else 0
def gateScore (g : Guard) : ℚ := if gate i b a j g then 1 else 0

theorem factorScore (p : Front) (g : Guard) :
    (if lastOwner i (attach p g) = j then RootPrice.score (layer i)
      ((split i).unpack.symm (b,a)) (attach p g) else 0) =
       preScore i b j p * gateScore i b a j g := by
  rw [← homeEq i p g]
  unfold preScore gateScore
  by_cases e : home i p = j
  · rw [if_pos e]
    unfold RootPrice.score
    change (if RootPrice.passes (16*2^layer i) (history b a) (attach p g) then _ else _) = _
    by_cases q : pre i b p <;> by_cases r : gate i b a j g <;>
      simp only [factorPass i b a j p g e,e,q,r,and_self, and_false, false_and,
        if_true,if_false,mul_one,mul_zero]
  · simp [e]

def preMass := umean Front (preScore i b j)
def gateFraction := umean Guard (gateScore i b a j)
theorem factorFunds :
    fundsAt (split i) b j a = preMass i b j * gateFraction i b a j := by
  let F := fun t => if lastOwner i t = j then RootPrice.score (layer i)
    ((split i).unpack.symm (b,a)) t else 0
  have h : fundsAt (split i) b j a = umean (Front × Guard) (fun u => F (cut.symm u)) := by
    change umean Choice F = _
    unfold umean
    rw [cut.symm.sum_comp F,Fintype.card_congr cut.symm]
  rw [h,umean_prod]
  change (umean Front fun p => umean Guard fun g => F (attach p g)) = _
  simp only [F,factorScore]
  unfold preMass gateFraction umean
  simp only [← mul_sum,← div_mul_eq_mul_div,← sum_mul,← sum_div]
  ring

abbrev Active := {n // home i (b n) = j}
def count := Fintype.card (Active i b j)
def restrictGuard : (Fin (load i) → Guard) ≃
    (Active i b j → Guard) × ({n // ¬home i (b n) = j} → Guard) :=
  Equiv.piEquivPiSubtypeProd (fun n => home i (b n) = j) (fun _ => Guard)

def passesGuard {I : Type} (z : I → Guard) (g : Guard) := ∀ d < 3, ∃ n, test g (z n) d
def ratio {I : Type} (z : I → Guard) :=
  umean Guard (fun g => if passesGuard z g then (1 : ℚ) else 0)
theorem ratioEq : gateFraction i b a j = ratio (restrictGuard i b j a).1 := by
  unfold gateFraction ratio
  apply congrArg (umean Guard)
  funext g
  have e : gate i b a j g ↔ passesGuard (restrictGuard i b j a).1 g := by
    constructor
    · intro h d hd
      obtain ⟨n,hn,t⟩ := h d hd
      exact ⟨⟨n,hn⟩,t⟩
    · intro h d hd
      obtain ⟨n,t⟩ := h d hd
      exact ⟨n.val,n.property,t⟩
  simp only [gateScore,e]

theorem ratioEquiv {I K : Type} (e : I ≃ K) (z : I → Guard) :
    ratio z = ratio ((Equiv.arrowCongr e (Equiv.refl Guard)) z) := by
  unfold ratio
  apply congrArg (umean Guard)
  funext g
  have h : passesGuard z g ↔ passesGuard ((Equiv.arrowCongr e (Equiv.refl Guard)) z) g := by
    constructor
    · intro u d hd
      obtain ⟨n,h⟩ := u d hd
      refine ⟨e n,?_⟩
      change test g (z (e.symm (e n))) d
      rw [e.symm_apply_apply]
      exact h
    · intro u d hd
      obtain ⟨n,h⟩ := u d hd
      exact ⟨e.symm n,h⟩
  simp only [h]

theorem average {I K : Type} [Fintype I] [Fintype K] (e : I ≃ K) (f : K → ℚ) :
    umean I (fun n => f (e n)) = umean K f := by
  unfold umean
  rw [e.sum_comp f,Fintype.card_congr e]

def law (n : ℕ) (f : ℚ → ℚ) := umean (Fin n → Guard) (fun z => f (ratio z))
theorem singleOwner (f : ℚ → ℚ) :
    umean (split i).A (fun x => f (fundsAt (split i) b j x)) =
      law (count i b j) (fun r => f (preMass i b j * r)) := by
  let e : Active i b j ≃ Fin (count i b j) := Fintype.equivFin _
  let F := fun z : Active i b j → Guard => f (preMass i b j * ratio z)
  calc
    _ = umean (Fin (load i) → Guard) (fun x => F (restrictGuard i b j x).1) := by
      change umean (Fin (load i) → Guard) _ = _
      apply congrArg (umean (Fin (load i) → Guard))
      funext x
      rw [factorFunds i b x j]
      exact congrArg (fun r => f (preMass i b j * r)) (ratioEq i b x j)
    _ = umean (Active i b j → Guard) F := by
      rw [average (restrictGuard i b j) (fun p => F p.1),umean_prod]
      simp only [umean_const]
    _ = _ := by
      unfold law
      rw [← average (Equiv.arrowCongr e (Equiv.refl Guard))]
      apply congrArg (umean (Active i b j → Guard))
      funext z
      exact congrArg (fun r => f (preMass i b j * r)) (ratioEquiv e z)

theorem size : Fintype.card Guard = 1020 := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  decide +kernel

#print axioms singleOwner
#print axioms size
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal
