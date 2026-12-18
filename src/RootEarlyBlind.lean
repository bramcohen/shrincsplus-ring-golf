import RootEarlyActual
namespace Short2755.Primary.RootGame.Counter92
open Windows RateAudit Finset
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
variable {Msg D : Type} [Fintype Msg] [DecidableEq Msg]
    (T : ℕ) (acc : ProbComp Bool) (dist : ProbComp D) (oth : ProbComp Bool)
    (adv : Adv Salt Msg D) (q l m : ℕ)

def blind : ProbComp (List D × List D × St Salt Msg D) :=
  sampleList dist l >>= fun b => sampleList dist m >>= fun e =>
    run (params T acc dist oth) adv q l (initSt b e) >>= fun t => pure (b,e,t)

def tapeSample : Sample (blind T acc dist oth adv q l m) :=
  Classical.choice (represented _)

local notation "R" => tapeSample T acc dist oth adv q l m
theorem blindCountLaw : Marginal T acc dist oth adv q l (R).law
    (fun i => ((R).out i).2.2.core.early.length) := by
  intro f hf
  rw [ev_congr_S (detGame_eq_blind (params T acc dist oth) adv q l m)]
  refine ((R).lift (fun t => f t.2.2.core.early.length) (fun _ => hf _)).trans ?_
  simp only [blind,expectedValue_bind,expectedValue_pure]
  rfl

def tapeCount : FactorialCount (R).law q :=
  let n := fun i => ((R).out i).2.2.core.early.length
  have h : HasMoments (R).law q n := moments T acc dist oth adv q l _ _
    (blindCountLaw T acc dist oth adv q l m)
  ⟨n,fun i => h.support i ((R).pos i).ne',h⟩

theorem blindTapeLaw (f : List D → ℚ) (hf : ∀ t, 0 ≤ f t) :
    ENNReal.ofReal ((R).law.ev (fun i => f (((R).out i).1 ++ ((R).out i).2.1)) : ℝ) =
      expectedValue (sampleList dist l) (fun b => expectedValue (sampleList dist m)
        (fun e => ENNReal.ofReal (f (b ++ e) : ℝ))) := by
  refine ((R).lift (fun t => f (t.1 ++ t.2.1)) (fun _ => hf _)).trans ?_
  simp only [blind,expectedValue_bind,expectedValue_pure,ev_const]

#print axioms tapeCount
#print axioms blindTapeLaw
end
end Short2755.Primary.RootGame.Counter92
