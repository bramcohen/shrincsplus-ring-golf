import Alias29ColumnEagerInv
import Alias29ColumnDraws
namespace Alias29.TableRun
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899 ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Short2755.Primary.RootGame.Alias29.External.Projection
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg] [Finite G] [Finite Msg]
    [Inhabited D] [Inhabited G]
variable (P : Prm G D) (d : ProbComp (Option D))
def supply : ProbComp (Tabs G Msg D) := do
  let r ← tab (fun _ => P.r0Dist)
  let t ← tab (fun _ => d)
  let g ← tab (fun _ => P.dist)
  pure ⟨r,t,g⟩

theorem absorption (e : 𝒮[accDist P] = 𝒮[d]) : Absorbs P (supply (Msg:=Msg) P d) where
  r0 := by
    intro m γ k
    simp only [supply, bind_assoc,pure_bind]
    exact tab_absorb (fun _ => P.r0Dist) m fun r => tab (fun _ => d) >>= fun t =>
      tab (fun _ => P.dist) >>= fun g => k ⟨r,t,g⟩
  T := by
    intro p γ k
    simp only [supply, bind_assoc,pure_bind]
    rw [swap2]
    apply evalSPMF_bind_congr'
    intro r
    refine Eq.trans (R97ProbBase.evalSPMF_bind_left e _) ?_
    exact tab_absorb (fun _ => d) p fun t => tab (fun _ => P.dist) >>= fun g => k ⟨r,t,g⟩
  Gd := by
    intro p γ k
    simp only [supply, bind_assoc,pure_bind]
    rw [swap2]
    apply evalSPMF_bind_congr'
    intro r
    rw [swap2]
    apply evalSPMF_bind_congr'
    intro t
    exact tab_absorb (fun _ => P.dist) p fun g => k ⟨r,t,g⟩

theorem gameEV (e : 𝒮[accDist P] = 𝒮[d]) (A : Adv G Msg D) (q L : ℕ)
    (F : Core G Msg D × ℕ → ℝ≥0∞) (hF : ∀ c b n, F ({ c with otherBad := b }, n) = F (c,n)) :
    expectedValue (runO P A q L (initSt [] [])) (fun p => F (p.1.core,p.2)) =
    expectedValue (tab (fun (_ : Msg) => P.r0Dist)) fun r =>
      expectedValue (tab (fun _ => d)) fun T => F (erun P r T A q L emptyCore) := by
  have h := ev_congr_S (runO_eager (absorption P d e) A q L emptyCore F hF) id
  simp only [expectedValue_bind, expectedValue_pure, ext_empty,id,supply,R97.ev_const] at h
  exact h
#print axioms gameEV
end
end Alias29.TableRun
