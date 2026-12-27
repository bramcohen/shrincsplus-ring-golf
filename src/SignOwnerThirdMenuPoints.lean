import SignOwnerThirdPoints
import SignOwnerLazyNext

/-! Statement and proofs; built by the lead before landing.

The third menu visit rewrites only the menu of the visited owner. Every preserved quarter pointer of
a half of any other owner that holds at the end of the first pair holds at the end of the visit, and
through the dispatch, the optional insertion of the joined record and the draw to the final state. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open Stores
open Owner (Height Target)
set_option autoImplicit false

variable {A : Word → Prop} {old d s v t u y : MachineState} {p : Place} {n b k : Nat} {q : Hash}

theorem Third.other_points (r : Third A old d p n b q s v t) :
    ∃ x k f z len o, AfterPair A old d p n b q s v x ∧
      Target (Route.height p) (x.getReg .x4) k f z len o ∧
      ∀ {o' i k' : Nat} {a c : Word}, o' < 64 → i < 2 → k' < 25 → o' ≠ o →
        Signer.MenuMiss.Points o' i k' x a c → Signer.MenuMiss.Points o' i k' t a c := by
  obtain ⟨x,w,m,k,f,z,len,o,prior,visit,_,_,_,out,_⟩ := r.trace
  refine ⟨x,k,f,z,len,o,prior,visit.target,?_⟩
  intro o' i k' a c ho hi hk ne pt
  have moved := Signer.MenuMiss.Points.keep_away ho hi hk pt
    (fun z _ => congrFun visit.mem z)
  exact out.points_other visit.entry ho hi hk (by rw [visit.number]; exact ne) moved

theorem AfterThird.other_points (r : AfterThird A old d p n b q s v t u y k) :
    ∃ x k₀ f z len o, AfterPair A old d p n b q s v x ∧
      Target (Route.height p) (x.getReg .x4) k₀ f z len o ∧
      ∀ {o' i k' : Nat} {a c : Word}, o' < 64 → i < 2 → k' < 25 → o' ≠ o →
        Signer.MenuMiss.Points o' i k' x a c → Signer.MenuMiss.Points o' i k' y a c := by
  rcases r.before.outcome with ⟨o₁,disp,_⟩|⟨w,disp,_,_,joined⟩
  · obtain ⟨x,k₀,f,z,len,o,prior,tg,H⟩ := disp.source.other_points
    refine ⟨x,k₀,f,z,len,o,prior,tg,?_⟩
    intro o' i k' a c ho hi hk ne pt
    have h1 := H ho hi hk ne pt
    have h2 := Signer.MenuMiss.Points.keep_away ho hi hk h1 (disp.decision.outside · ·)
    exact Signer.MenuMiss.Points.keep_away ho hi hk h2 (r.next.outside · ·)
  · obtain ⟨x,k₀,f,z,len,o,prior,tg,H⟩ := disp.source.other_points
    refine ⟨x,k₀,f,z,len,o,prior,tg,?_⟩
    intro o' i k' a c ho hi hk ne pt
    have h1 := H ho hi hk ne pt
    have h2 := Signer.MenuMiss.Points.keep_away ho hi hk h1 (disp.decision.outside · ·)
    have h3 := joined.points ho hi hk h2
    exact Signer.MenuMiss.Points.keep_away ho hi hk h3 (r.next.outside · ·)

#print axioms Third.other_points
#print axioms AfterThird.other_points
end Alias29.U2752.Signer.Scan.Attached.Route
