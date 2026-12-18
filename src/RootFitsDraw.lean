import RootFitsAlias
namespace Short2755.Primary.RootGame.FitsCert
open Windows RateAudit Finset Grid.Join.CoverageSplit.RootInput Placement.Decode
open ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 5000

def locate (l : Location) : P := (aliasEquiv.symm l).1
theorem observed (l : Location) : Offer.position l = pos (locate l) := by
  have h := read (aliasEquiv.symm l)
  change Offer.position (aliasEquiv (aliasEquiv.symm l)) = _ at h
  rw [Equiv.apply_symm_apply] at h
  exact h

theorem sumBy (f : P → ℚ) : (∑ l, f (locate l)) = ∑ p, copies (cls p)*f p := by
  rw [←aliasEquiv.sum_comp (fun l => f (locate l)),Fintype.sum_sigma]
  simp only [locate,Equiv.symm_apply_apply,sum_const,card_univ,multiplicity,nsmul_eq_mul]

attribute [local irreducible] live weight cls
theorem drawEq (a : Bad) (p : P) : (draw a).wt p =
    if p ∈ live a then (copies (cls p) : ℚ) / weight a else 0 := by
  unfold draw
  change (if p ∈ live a then Distinct.rate (weight a) (cls p) else 0) = _
  split
  · rfl
  · rfl

attribute [local irreducible] draw copies

theorem liveMean (a : Bad) (f : P → ℚ) :
    umean Location (fun l => if locate l ∈ live a then f (locate l) else 0) =
    (weight a : ℚ)/Z * (draw a).ev f := by
  have h : (weight a:ℚ) ≠ 0 := by
    have e := (show 0 < Zm by decide +kernel).trans_le (liveMass a).1
    positivity
  unfold umean
  rw [sumBy (fun p => if p ∈ live a then f p else 0),Fintype.card_fin,show Alt131.Z = Z by decide +kernel]
  rw [Law.ev,mul_sum,sum_div]
  refine sum_congr rfl fun p _ => ?_
  have scalar (u x b z : ℚ) (ub : b ≠ 0) (Q : Prop) [Decidable Q] :
      u*(if Q then x else 0)/z = b/z*((if Q then u/b else 0)*x) := by
    split
    · simp only [div_eq_mul_inv]
      calc
        _ = b*b⁻¹*(u*x*z⁻¹) := by rw [mul_inv_cancel₀ ub,one_mul]
        _ = _ := by ring
    · ring
  rw [drawEq]
  exact scalar (copies (cls p)) (f p) (weight a) Z h (p ∈ live a)

def received (f : P → Choice → ℚ) (l : Location) (x : Draw) :=
  f (locate l) (Grid.Join.CoverageSplit.RootInput.unpack (Offer.owners (Offer.position l)) x)

def acceptedVal (a : Bad) (f : P → Choice → ℚ) (u : Accepted) :=
  if locate (acceptSplit u).1 ∈ live a then received f (acceptSplit u).1 (acceptSplit u).2 else 0

def target (a : Bad) (f : P → Choice → ℚ) := (draw a).ev fun p => umean Choice (f p)
set_option linter.constructorNameAsVariable false in
theorem liveAccepted (a : Bad) (f : P → Choice → ℚ) :
    umean Accepted (acceptedVal a f) = (weight a : ℚ)/Z * target a f := by
  let _ : Nonempty Fiber := ⟨⟨⟨0,by decide⟩,⟨0,by decide⟩⟩⟩
  let v (p : Location × Draw) := if locate p.1 ∈ live a then received f p.1 p.2 else 0
  refine (Placement.Decode.average acceptSplit v).trans ?_
  unfold target
  rw [umean_prod,←liveMean a (fun p => umean Choice (f p))]
  apply umean_congr
  intro l
  by_cases h : locate l ∈ live a
  · simp only [v,h,if_true]
    exact sample _ (f (locate l))
  · simp only [v,h,if_false,umean_const]

theorem gated (c : Location → Residue) (a : Bad) (f : P → Choice → ℚ) :
    umean Digest (fun d => readAt (Scan.gate c) d (acceptedVal a f) 0) =
      Alt131.acc * ((weight a : ℚ)/Z * target a f) := by
  let _ : Nonempty Fiber := ⟨⟨⟨0,by decide⟩,⟨0,by decide⟩⟩⟩
  let _ : Nonempty Accepted := ⟨acceptSplit.symm (⟨0,by decide⟩,Classical.arbitrary Draw)⟩
  rw [single,Scan.fullRate,liveAccepted,mul_zero,add_zero]
#print axioms observed
#print axioms gated
end
end Short2755.Primary.RootGame.FitsCert
