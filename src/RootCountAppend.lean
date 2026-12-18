import RootFitsModel
namespace Short2755.Primary.RootGame.CountCert
open FitsCert Distinct ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

abbrev Bucket (n : ℕ) := FitsCert.Hist (FitsCert.code n)
def extend (n : ℕ) (h : n < 28) : Bucket n × Choice ≃ Bucket (n+1) :=
  let e : (FitsCert.code n).val+1 = (FitsCert.code (n+1)).val := by
    simp [FitsCert.code, h.le, Nat.succ_le_of_lt h]
  (Equiv.prodComm _ _).trans ((Fin.snocEquiv (fun _ : Fin ((FitsCert.code n).val + 1) => Choice)).trans
    (Equiv.arrowCongr (finCongr e) (Equiv.refl _)))

def append (n : ℕ) (u : Bucket n × Choice) : Bucket (n+1) :=
  if h : n < 28 then extend n h u else default

theorem appended (n : ℕ) (f : Bucket (n+1) → ℚ) :
    umean (Bucket n × Choice) (fun u => f (append n u)) = umean (Bucket (n+1)) f := by
  by_cases h : n < 28
  · simp only [append,dif_pos h]
    exact umean_equiv (extend n h) f
  · have e : (FitsCert.code (n+1)).val = 0 := by simp [FitsCert.code, not_le.mpr (by omega : 28 < n+1)]
    have eq : f = fun _ => f default := by
      funext x
      apply congrArg f
      funext i
      have := i.isLt
      omega
    rw [eq,umean_const,umean_const]

variable {J : Type} [Fintype J] [DecidableEq J]
abbrev Rest (c : J → ℕ) (j : J) := (i : {i // i ≠ j}) → Bucket (c i)
def before (c : J → ℕ) (j : J) :
    Body c × Choice ≃ Rest c j × (Bucket (c j) × Choice) :=
  let split := (Equiv.piSplitAt j (fun i => Bucket (c i))).trans (Equiv.prodComm _ _)
  (Equiv.prodCongr split (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)

def after (c : J → ℕ) (j : J) :
    Body (tick c j) ≃ Rest c j × Bucket (c j+1) :=
  let split := (Equiv.piSplitAt j (fun i => Bucket (tick c j i))).trans (Equiv.prodComm _ _)
  split.trans (Equiv.prodCongr (Equiv.piCongrRight (fun i : {i // i ≠ j} =>
    Equiv.cast (congrArg Bucket (show tick c j i = c i by simp [tick,Ne.symm i.property]))))
    (Equiv.cast (congrArg Bucket (show tick c j j = c j + 1 by simp [tick]))))

def insertAt (c : J → ℕ) (j : J) (H : Body c) (x : Choice) : Body (tick c j) :=
  let t := before c j (H,x)
  (after c j).symm (t.1,append (c j) t.2)

theorem inserted (c : J → ℕ) (j : J) (f : Body (tick c j) → ℚ) :
    umean (Body c) (fun H => umean Choice (fun x => f (insertAt c j H x))) =
      umean (Body (tick c j)) f := by
  let g := fun z : Rest c j × (Bucket (c j) × Choice) =>
    f ((after c j).symm (z.1,append (c j) z.2))
  rw [←umean_prod (fun z : Body c × Choice => f (insertAt c j z.1 z.2))]
  refine (umean_equiv (before c j) g).trans ?_
  rw [←umean_equiv (after c j).symm f,umean_prod,umean_prod]
  exact umean_congr fun R => appended (c j) (fun y => f ((after c j).symm (R,y)))

#print axioms inserted
end
end Short2755.Primary.RootGame.CountCert
