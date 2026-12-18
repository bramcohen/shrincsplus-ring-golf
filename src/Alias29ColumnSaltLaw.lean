import Alias29ColumnSaltSwap
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899
open Counter92 (Salt)
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 240000
set_option maxRecDepth 2300
set_option exponentiation.threshold 10000
abbrev Raw := BitVec 256
abbrev SaltDraw := ($ᵗ Salt : ProbComp Salt)
variable {A D C : Type} [Finite A] [DecidableEq A] [Fintype D] [DecidableEq D]
    [SampleableType (D → Raw)]
def startTable (A : Type) [Finite A] [DecidableEq A] := tab (fun (_ : A) => SaltDraw)
def jointDraw (f : (D → Raw) → (A → Salt) → ProbComp C) :=
  ($ᵗ (D → Raw)) >>= fun x => startTable A >>= f x

theorem twoPoints (f : (D → Raw) → (A → Salt) → ProbComp C) (j : D) (m : A) :
    𝒮[jointDraw f] =
    𝒮[($ᵗ Raw) >>= fun a => SaltDraw >>= fun s =>
      jointDraw (fun x t => f (Function.update x j a) (Function.update t m s))] := by
  unfold jointDraw startTable
  rw [←_root_.Alias29.Contest.absorb j (fun x => tab (fun (_ : A) => SaltDraw) >>= f x)]
  apply evalSPMF_bind_congr'
  intro a
  rw [swap2 SaltDraw]
  apply evalSPMF_bind_congr'
  intro x
  exact (tab_absorb (fun _ => SaltDraw) m (f (Function.update x j a))).symm

def oneSwap (j : D) (m : A) (x : D → Raw) (t : A → Salt) :=
  (Function.update x j (writeStart (x j) (t m)),Function.update t m (start (x j)))

theorem swapLaw (j : D) (m : A) (f : (D → Raw) → (A → Salt) → ProbComp C) :
    𝒮[jointDraw (fun x t => f (oneSwap j m x t).1 (oneSwap j m x t).2)] = 𝒮[jointDraw f] := by
  rw [twoPoints _ j m,twoPoints f j m]
  simp only [oneSwap,Function.update_self,Function.update_idem]
  exact uniformPerm startSwap (fun z => jointDraw fun x t =>
    f (Function.update x j z.1) (Function.update t m z.2))
#print axioms swapLaw
end
end Short2755.Primary.RootGame.Alias29.External.Projection
