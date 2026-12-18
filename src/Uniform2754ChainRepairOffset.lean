import Uniform2754ChainRepairRewind
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Timing
variable {v : Role} {i : Fin n} {ys : OrderedOffers n} {b : Bucket n}

theorem reduced (h : chosen k B x b ys i v) : v.offset < 3073 := by
  by_contra! bad
  let t : Role := ⟨v.lag,v.offset-2049,v.bits⟩
  have a : accepts k B x b ys i t := by
    obtain ⟨u,⟨l,m,e⟩,p,c⟩ := h.1
    refine ⟨u,⟨l,m,Or.inr ?_⟩,?_,c⟩
    · unfold t;dsimp;rcases e with q|q <;> omega
    change (FrameOf.mk _ false).atSite v.lag _ (v.offset-2049)
    dsimp only [t]
    unfold FrameOf.atSite Geometry.same at p ⊢
    omega
  have q := h.2.2 t a rfl
  change v.offset.natAbs ≤ (v.offset-2049).natAbs at q
  omega

theorem offsetEq {v' : Role} {x' : Ticket} {b' : Bucket n} {a : Coins.Tape}
    (h : chosen k B x b ys i v) (p : chosen k B x' b' ys i v')
    (l : v.lag=v'.lag) (m : Coins.start B a v=Coins.start B a v') :
    v.offset=v'.offset := by
  have z (v : Role) : (Coins.through a (Coins.start B a v)).site (B+v.lag)=siteAt v.offset :=
    Coins.right _ _ _
  have t := z v
  rw [l,m,z] at t
  have u := congrArg Fin.val t
  simp only [siteAt] at u
  have e := h.1.2.1.2.2
  have f := p.1.2.1.2.2
  have g := reduced h
  have j := reduced p
  rcases e with e|e <;> rcases f with f|f <;> try omega
  · have h0 : size v'.lag = 1 := by rw [←l,e.1];rfl
    omega
  · have h0 : size v.lag = 1 := by rw [l,f.1];rfl
    omega

theorem firstLit {s u : ℕ} (m : startsAt a w s u) (l : s+4≤36) : exposedAt s w a u := by
  obtain ⟨t,p,g⟩ := directAt (a:=a) (w:=w) le_rfl l (by
    intro q
    have e := q.2 (u-s) (by have := m.2.1;omega)
    unfold slot at e
    rw [Nat.add_sub_of_le m.1] at e
    exact m.2.2.1 e) (fun _ => rfl)
  rcases lt_trichotomy u t with f|f|f
  · exact (m.2.2.1 (p.2.2.2 _ m.1 f)).elim
  · exact f.symm ▸ g
  exact (p.2.2.1 (m.2.2.2 _ p.1 f)).elim
#print axioms firstLit
#print axioms offsetEq
end Timing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

