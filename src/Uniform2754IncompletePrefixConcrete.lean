import Uniform2754IncompletePrefixActual
import Uniform2754IncompletePrefixTerm
import Uniform2754IncompletePrefixIndex
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem
variable {A : Row (j.val+1)} {c : ℕ}

def prices (x : Index j k L q) := (actual x).rate k j L

def limit (A : Row (j.val+1)) (q L c : ℕ) : ℚ :=
  2 * ((A.primary L c).mass A.moment q c : ℚ)

def ExplicitChecks (A : Row (j.val+1)) (k : Fin 3) (q L c : ℕ) :=
  ∃ level : Fin (A.forest L c).length → ℕ,
    (∀ b, 1 ≤ b → b ≤ Secondary.height (j.val+1) L →
      (Forest.group q (j.val+1) L c b).Nonempty → ∃ i, level i = b) ∧
    ∀ i, let v := (A.forest L c).get i;
      (∀ s ∈ Forest.group q (j.val+1) L c (level i),
        totalColumn (fun x : Index j k L q => primary x) (fun _ => 1) prices s ≤
          limit (j:=j) A q L c) ∧
      ∀ r ≤ q, Required v r →
        (0 < r → labelPrice A.roots r 0 = 0) ∧
        markerBill A.roots q (j.val+1) L c (level i) r ≤ (v.marks r : ℚ)

theorem ExplicitChecks.indexed (checks : ExplicitChecks (j:=j) A k q L c)
    (time : j.val+1 ≤ 35) (pos : 0 < c) : Forest.Indexed (j:=j) A k q L c := by
  obtain ⟨level,all,fee⟩ := checks
  refine ⟨level,all,fun i => ?_⟩
  exact (primaryCover j k L q).term prices time pos (by positivity)
    (fun _ => rfl) (fun x => primaryKnown x (by omega))
    (fun x => primaryRates x (by unfold Secondary.height; omega))
    (fun r le req => ((fee i).2 r le req).1) (fee i).1
    (fun r le req => ((fee i).2 r le req).2)

#print axioms ExplicitChecks.indexed
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
