import Uniform2754OrdinaryHistoryProbeSignedLate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

variable {w a b : Path} {c f : PhysicalRanks.Column} {r : Atom (entire w)}
    {u v : ℕ → ℕ} {t : ℕ}
theorem directTransfer (e : report (entire w) a c = some r)
    (g : report (entire w) b f = some r) (lo : 36≤t) (up : t≤44)
    (h : Direct (unitTape (completePath a c)) w (fun _ => u) v t) :
    Direct (unitTape (completePath b f)) w (fun _ => u) v t := by
  have k := present e
  have fr : frontier w r.1.val.1.val ((completePath a c).site (36+r.1.val.1.val)) := by
    rw [k.2];exact k.1
  have late := directBefore fr (by omega) lo up h
  rcases h with ⟨_,p⟩ | ⟨_,p,q⟩
  · exact Or.inl ⟨(),(agreesSite e g (show 36+r.1.val.1.val ≤ t+1 by omega)).symm.trans p⟩
  right
  refine ⟨(),?_,q⟩
  change step ((completePath b f).site t) (!((completePath b f).dir t)) = Sibling w t
  rw [←agreesSite e g late,←agreesDir e g (Or.inl late)]
  exact p

variable {J : Type} {j : J} {ranks : Ranks J}
theorem serveTransfer (e : report (entire w) a c = some r)
    (g : report (entire w) b f = some r) {q : Probe}
    (h : serves w ranks (completePath a c) c j q) :
    serves w ranks (completePath b f) f j q := by
  cases q with
  | early | cover => exact False.elim h
  | last i =>
    rw [serves] at h ⊢
    rw [←agreesEnd e g ranks.column]
    exact h
  | later t ys =>
    obtain ⟨l,u,n,p⟩ := h
    refine ⟨l,u,n,?_⟩
    have k := present e
    have fr : frontier w r.1.val.1.val ((completePath a c).site (36+r.1.val.1.val)) := by
      rw [k.2];exact k.1
    rcases p with p|p
    · exact Or.inl (directTransfer e g l u.le p)
    rcases serveHit (u:=ranks.helper j) (v:=ranks.goal) fr (by omega) l u n p with p|⟨lo,eq⟩
    · exact Or.inl (directTransfer e g l u.le p)
    right
    exact childOf ys lo (by omega) ((agreesSite e g le_rfl).symm.trans eq)

#print axioms serveTransfer
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
