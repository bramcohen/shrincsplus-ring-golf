import Uniform2752ReaderBoard
import Uniform2754TransportBottomFields

/-! A deep input witness is necessarily a plain non-seed read. The
gate priority rule charges the price of exactly that output degree. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open ShrincsGolf
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (frame DigTab)
open Outer.Joint.ExtMeterB.Seed
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 10000
attribute [local irreducible] frame
variable {sz : Sizes}

namespace SitePlan

private theorem form_fields (c : DCell) (q : Query) (low : q.2.toNat % 256 = 231)
    (eq : cellVal c = q.2.toNat) (hf : Form q) :
    c.1.2.1.val = 45 ∧ c.1.2.2.2.val = 35 := by
  rcases hf with ⟨-,s,-⟩ | ⟨-,e,-⟩ | ⟨-,p,i,x,y,e⟩
  · have d := Nat.mod_mod_of_dvd q.2.toNat (by norm_num : 256 ∣ 2^64)
    omega
  · omega
  · have h := eq.trans e.symm
    have a := congrArg (fun n : ℕ => n / 2^90 % 64) h
    have b := congrArg (fun n : ℕ => n / 2^72 % 64) h
    simp only [cellVal, Bottom.row_field, Bottom.degree_field] at a b
    exact ⟨a,Nat.add_right_cancel b⟩

theorem plain_deep (p : SitePlan sz) {q : Query} {c : DCell}
    (found : deepAt p.base q = some c) (ns : kind p.base c.1 ≠ .seed) :
    Route.Plain q := by
  have blocked (h : frame q ≠ none ∨ q = padding) : False := by
    have e := p.outside h
    rw [found] at e
    cases e
  refine ⟨Classical.byContradiction fun h => blocked (.inl h), fun h => blocked (.inr h), ?_⟩
  intro hf
  obtain ⟨valid,_,eq⟩ := deepAt_some p.base found
  have fields := form_fields c q (p.deep_low found) eq hf
  by_cases ok : p.base.siteOK c.1.2.1 c.1.2.2.1
  · apply ns
    rw [kind, if_neg (not_not.mpr ok), if_pos fields]
  · apply valid
    rw [kind, if_pos ok]

theorem plain_miss (p : SitePlan sz) (H : DigTab) (o : Message → Lookup)
    {q : Query} {c : DCell} {es : History sz} {v : Loc × Lab}
    (found : deepAt p.base q = some c) (hit : miss (p.layer H o) es c = some v) :
    Route.Plain q := by
  apply p.plain_deep found
  intro seed
  have h : kind (p.layer H o) c.1 = .seed := seed
  rw [miss, h] at hit
  cases hit

end SitePlan

theorem Board.deep_fee (b : Board sz) (H : DigTab) (o : Message → Lookup)
    (gd : GateDisj (Gated.families b.gates o) b.base) {q : Query} {c : DCell}
    (found : deepAt b.base q = some c) (es : History sz) :
    (b.route.quote (es.map (annotate o)) q).bid.lowFee =
      if (miss (b.plan.layer H o) es c).isSome then SitePlan.deepPrice c.1 else 0 := by
  rw [b.deep _ q found o gd]
  exact b.plan.layer_charge H o es c

end
end Uniform2754.Compiler.Tape.ReaderService
