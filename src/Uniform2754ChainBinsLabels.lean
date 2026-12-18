import Uniform2754ChainActive
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Finset Contacts Paired.ChainHistory ChainBins.Group _root_.Alias29.Transform
open Uniform2754.ChainActive
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

abbrev Slot (L : List Paired.Choice) := {j : Fin L.length // (L.get j).shape ≠ .dark}
abbrev Labels (u b : ℕ) (s : I → Kind) := (j : I) → Slot (choices u b (s j))
def runs {u b : ℕ} {s : I → Kind} (x : Labels u b s) (j : I) :=
  (choices u b (s j)).get (x j).val

def histAt (u b : ℕ) (s : I → Kind) (i : ℕ) :=
  ∑ x : Labels u b s,
    if population (fun j => output (runs x j)) .center = i then
      (∏ j, unitCost false false 0 (s j) (runs x j)) *
      (∑ z, Frame.outcome b (fun j => (runs x j).run) z)
    else 0

def sortKind {k m : ℕ} : Fin k ⊕ Fin m → Kind
  | .inl _ => .center
  | .inr _ => .free

def hist (u b k m i : ℕ) := histAt u b (@sortKind k m) i

theorem slotEq {L M : List Paired.Choice} (e : L = M) (j : Slot L) :
    M.get ((Equiv.cast (congrArg Slot e)) j).val = L.get j.val := by
  subst M
  rfl

theorem rankReindex (e : I ≃ J) (b : ℕ) (r : J → Run) :
    (∑ z, Frame.outcome b (r ∘ e) z) = ∑ z, Frame.outcome b r z := by
  let E := Equiv.arrowCongr e.symm (Equiv.refl (Fin (Paths.radix b)))
  refine Eq.trans (E.sum_comp _).symm ?_
  apply sum_congr rfl
  intro z _
  unfold Frame.outcome
  apply congrArg
  ext j
  change Dep.maximum (fun l => Paths.offerAt b ((r (e l)).atom 2)) (fun l => z (e l)) j =
    Dep.maximum (fun l => Paths.offerAt b ((r l).atom 2)) z j
  unfold Dep.maximum
  refine le_antisymm (Finset.sup_le fun a _ => le_sup (f:=fun x =>
    Paths.offerAt b ((r x).atom 2) (z x) j) (mem_univ (e a))) ?_
  apply Finset.sup_le
  intro a _
  obtain ⟨x,rfl⟩ := e.surjective a
  exact le_sup (f:=fun y => Paths.offerAt b ((r (e y)).atom 2) (z (e y)) j) (mem_univ x)

theorem histReindex (u b : ℕ) (s : I → Kind) (t : J → Kind) (e : I ≃ J)
    (menus : ∀ j, choices u b (s j) = choices u b (t (e j)))
    (unit : ∀ j r, unitCost false false 0 (s j) r = unitCost false false 0 (t (e j)) r)
    (i : ℕ) : histAt u b s i = histAt u b t i := by
  let e' (j : I) : Slot (choices u b (s j)) ≃ Slot (choices u b (t (e j))) :=
    Equiv.cast (congrArg Slot (menus j))
  let E : Labels u b s ≃ Labels u b t := Equiv.piCongr e e'
  unfold histAt
  refine Eq.trans ?_ (E.sum_comp _)
  apply sum_congr rfl
  intro x _
  have r (j : I) : runs (E x) (e j) = runs x j := by
    rw [runs,show E x (e j) = e' j (x j) from Equiv.piCongr_apply_apply ..]
    exact slotEq (menus j) (x j)
  have p : population (fun j => output (runs x j)) .center =
      population (fun j => output (runs (E x) j)) .center := by
    simp only [population,card_filter]
    rw [←e.sum_comp (fun j => if output (runs (E x) j) = .center then 1 else (0:ℕ))]
    simp only [r]
  have q : (∏ j, unitCost false false 0 (s j) (runs x j)) =
      ∏ j, unitCost false false 0 (t j) (runs (E x) j) := by
    rw [←e.prod_comp (fun j => unitCost false false 0 (t j) (runs (E x) j))]
    simp only [r,unit]
  have m := rankReindex e b (fun j => (runs (E x) j).run)
  simp only [Function.comp_def,r] at m
  rw [p,q,m]

theorem canonicalHist (u b : ℕ) (s : I → Kind) {k m : ℕ}
    (c : (univ.filter fun j => s j = .center).card = k)
    (n : Fintype.card I = k+m)
    (active : ∀ j, s j ≠ .one ∧ s j ≠ .two) (i : ℕ) :
    histAt u b s i = hist u b k m i := by
  have hc : Fintype.card {j // s j = .center} = k := by rw [Fintype.card_subtype];exact c
  have hm : Fintype.card {j // ¬ s j = .center} = m := by rw [Fintype.card_subtype_compl,hc,n];omega
  let e := (Equiv.sumCompl (fun j => s j = .center)).symm.trans
    (Equiv.sumCongr (Fintype.equivFinOfCardEq hc) (Fintype.equivFinOfCardEq hm))
  have col (j : I) : sortKind (e j) = if s j = .center then .center else .free := by
    by_cases h : s j = .center <;> simp [e,Equiv.sumCompl,h,sortKind]
  apply histReindex u b s sortKind e
  · intro j
    rw [col]
    cases h : s j <;> simp [choices]
  intro j r
  have a := active j
  rw [col]
  cases h : s j <;> simp [unitCost,Uniform2754.ChainActive.extra,h] at a ⊢

#print axioms canonicalHist
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
