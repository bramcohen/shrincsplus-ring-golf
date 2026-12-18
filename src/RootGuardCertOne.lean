import RootGuardCertCount
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert
open ShrincsGolfCandidate.CodeW Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000
abbrev Leaf := L (Fin.last 14)
abbrev Rank := W (Fin.last 14)

theorem ranks (f : List ℕ → ℕ) :
    (∑ r : Rank, f (digitsOf 14 r.val)) = ((words 14).map f).sum := by
  change (∑ r : Fin 255, f (digitsOf 14 r.val)) = _
  rw [← List.sum_ofFn]
  have e : List.ofFn (fun r : Fin 255 => digitsOf 14 r.val) = words 14 := by
    apply List.ext_getElem
    · rw [List.length_ofFn]
      exact (words_length 14 (by decide)).symm
    intro n h1 h2
    rw [List.getElem_ofFn]
    exact List.getD_eq_getElem _ _ h2
  rw [←e,List.map_ofFn]
  rfl

def localTest (x y : List ℕ) (l r d : ℕ) : Prop :=
  agr 2 d l r ∧ (¬agr 2 (d+1) l r ∨ x.getD d 0 ≤ y.getD d 0) ∨
    d = 2 ∧ x.getD 2 0 = 0 ∧ agr 2 1 l r ∧ y.getD 1 0 = 12
theorem pass (g h : Guard) :
    passesGuard (fun _ : Fin 1 => h) g ↔
      ∀ d < 3, localTest (digitsOf 14 g.2.val) (digitsOf 14 h.2.val) g.1.val h.1.val d := by
  have l (g : Guard) : (attach blank g).leaf 14 = g.1.val := by
    change ((attach blank g).lf (Fin.last 14)).val = _
    simp only [attach,Fin.snoc_last]
  have w (g : Guard) : (attach blank g).digits 14 = digitsOf 14 g.2.val := by
    change digitsOf 14 ((attach blank g).wd (Fin.last 14)).val = _
    simp only [attach,Fin.snoc_last]
  simp only [passesGuard,test,meets,leafSent,Choice.digit,l,w,exists_const,localTest]
  rfl

theorem localSum (x y : List ℕ) (r : Fin 4) :
    (∑ l : Fin 4, if (∀ d < 3, localTest x y l.val r.val d) then (1:ℕ) else 0) = covers x y := by
  have e (l : Fin 4) : (∀ d < 3, localTest x y l.val r.val d) ↔
      localTest x y l.val r.val 0 ∧ localTest x y l.val r.val 1 ∧ localTest x y l.val r.val 2 := by
    constructor
    · intro h; exact ⟨h _ (by decide),h _ (by decide),h _ (by decide)⟩
    · rintro ⟨a,b,c⟩ d hd; interval_cases d <;> assumption
  rw [Fin.sum_univ_four]
  simp_rw [e]
  fin_cases r <;> norm_num [localTest,agr,covers,Fin.val_ofNat] <;> omega

#print axioms localSum
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Cert
