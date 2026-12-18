import Uniform2754TransportBottomDriverOuterServiceSchedule
namespace Uniform2754.Compiler.Tape
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
namespace Outer
namespace Joint
namespace Services
variable {sz : Sizes} {n : ℕ} (c : Common sz) (ss : Place → Spec sz) (U : Table) (d : Tape n)

theorem place_eq (m : Width) (p : Place) (q : Query) (k : Cell)
    (use : selectedRegion (physicalLayout m p) q) (hk : one q = some k) : owner k = p := by
  have e : addr q = k.val := by
    unfold one at hk; split at hk
    · exact congrArg Fin.val (Option.some.inj hk)
    contradiction
  obtain ⟨o,_,b,v,r,h,hr⟩ := use
  have hp : site (place r) = Calls.Wire.widen p := by rw [hr]; cases o <;> rfl
  have he := h.symm.trans e
  apply owner_eq
  cases r <;> first | exact .inl ⟨_,he,hp⟩ | exact .inr ⟨_,he,hp⟩
def openCell (z : Config) (U : Table) (q : Query) (k : Cell) :=
  ∃ y, ∃ h : z.actual U z.fuel y, selectedRegion z.layout q ∧
    vacant z.layout (z.menus U y h) (z.study U y h) k
def free (q : Query) (k : Cell) := ∃ p, openCell (core c (ss p) p) U q k
def slot (q : Query) := eligible (free c ss U q) q
theorem slot_iff (q : Query) (k : Cell) :
    slot c ss U q = some k ↔ one q = some k ∧ free c ss U q k := by
  unfold slot eligible
  cases h : one q with
  | none => simp
  | some l =>
    by_cases e : l = k
    · subst l; simp [Option.filter]
    simp [Option.filter,e]
theorem valid (q : Query) (k : Cell) (h : slot c ss U q = some k) :
    one q = some k := ((slot_iff c ss U q k).mp h).1
def assignment (n : ℕ) := schedule c ss U (slot c ss U) (valid c ss U) n
theorem generated (i : Fin n) (k : Cell) (h : (assignment c ss U n).key d i = some k) :
    LocalKey k ∧ ∃ q, openCell (core c (ss (owner k)) (owner k)) U q k := by
  obtain ⟨q,_,_,_,_,e⟩ := picked c ss U d (slot c ss U) i k h
  obtain ⟨a,p,y,hy,use,v⟩ := (slot_iff c ss U q k).mp e
  rw [place_eq (ss p).m p q k use a]
  exact ⟨v.1,q,y,hy,use,v⟩
#print axioms assignment
#print axioms generated
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
