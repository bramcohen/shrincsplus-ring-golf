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
end
end Short2755.Primary.RootGame.CountCert
