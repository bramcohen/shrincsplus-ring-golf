import ReaderLinkPolicy2752

/-! ReaderLinkExceptions2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
open ShrincsGolf Finset
open Uniform2754.Menu (Answer)
open Short2755.Windows (floorQ)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000

variable {N : ℕ}

open _root_.Alias29.U2752.Verifier.Leaf (Packet)
open _root_.Alias29.U2752.PacketClassifier
open _root_.Alias29.U2752
open _root_.Alias29.Images
open Uniform2754.Compiler
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Channel Channel.Live

namespace Records
variable (R : Records)

def Exception (read : Fin N → Query → BitVec 256 → Prop) : Prop :=
  (∃ i q a, read i q a ∧ R.prescribed q = some a.toFin) ∨
  (∃ i j (p : Packet) a b y, read i p.query a ∧ read j (p.repeatQuery a) b ∧
    ¬ i < j ∧ LeafAnswer.width p.layer = 119 ∧
    R.node p.layer.val p.tree.toNat (p.leaf % 4096) = some y ∧
    LeafAnswer.node p.layer b = y) ∨
  ∃ i j k p a b c, read i (Pk.merge p) a ∧ read j (Pk.repeatQ 0 a) b ∧
    read k (Pk.repeatQ 1 b) c ∧ ¬ (i < j ∧ j < k) ∧
    Pk.pkRootOf p c = Pk.pkRootOf R.pair R.keyC

theorem exception_cover (s : Schedule N) (t : Words N)
    (presc : s.prescribed = R.prescribed) (nextEq : s.next = R.rule.next)
    (read : Fin N → Query → BitVec 256 → Prop)
    (obs : ∀ i q a, read i q a → s.ask i t = some q ∧ t i = a.toFin)
    (bad : R.Exception read) : s.Inversion R.two R.three t := by
  have sep : ∀ {i j q r}, s.ask i t = some q → s.ask j t = some r → q ≠ r → i ≠ j := by
    intro i j q r u v ne eq
    subst j
    exact ne (Option.some.inj (u.symm.trans v))
  have edge : ∀ {i j q r} {a : BitVec 256}, s.ask i t = some q → s.ask j t = some r →
      t i = BitVec.toFin a → step q a = some r → s.Link i j t := by
    intro i j q r a u v ans go
    refine ⟨q,r,u,v,?_⟩
    rw [nextEq, ans]
    exact go
  rcases bad with ⟨i,q,a,ri,hit⟩ | ⟨i,j,p,a,b,y,ri,rj,ord,width,sel,eq⟩ |
      ⟨i,j,k,p,a,b,c,ri,rj,rk,ord,eq⟩
  · obtain ⟨u,ai⟩ := obs _ _ _ ri
    refine .inl ⟨i,q,u,?_⟩
    rw [presc,ai,hit]
  · obtain ⟨u,ai⟩ := obs _ _ _ ri
    obtain ⟨v,bj⟩ := obs _ _ _ rj
    obtain ⟨go,_,ne⟩ := leaf_steps p a b
    have lt := lt_of_le_of_ne (le_of_not_gt ord) (sep u v ne).symm
    refine .inr (.inl ⟨i,j,lt,edge u v ai go,?_⟩)
    rw [Schedule.Terminal,v,bj]
    exact R.leaf_mem p a b y sel width eq
  · obtain ⟨u,ai⟩ := obs _ _ _ ri
    obtain ⟨v,bj⟩ := obs _ _ _ rj
    obtain ⟨w,ck⟩ := obs _ _ _ rk
    obtain ⟨go,again,_,ab,bc,ac⟩ := pk_steps p a b c
    refine .inr (.inr ⟨i,j,k,sep u v ab,sep v w bc,sep u w ac,ord,
      edge u v ai go,edge v w bj again,?_⟩)
    rw [Schedule.Terminal,w,ck]
    exact R.key_mem p b c eq

variable {sz : Sizes} {K V : Type} (G : ReaderGateP sz K V)
    (t : Raw sz Bool) (x : K × Coord → Label) (T : Query → BitVec 256) (d : Tp N)

def publicRead (i : Fin N) (q : Query) (a : BitVec 256) : Prop :=
  (∃ k es rel, Run ((schema G.Δ).service d) t x i.val = ((Raw.ask q k,es),rel) ∧
    q ∈ Nfree (N0 G.Δ (N1 G.fams)) G.sk ∧ cached q es = none) ∧
  destS (schema G.Δ) (N0 G.Δ (N1 G.fams)) t x G.sk T d q = a

theorem installed_exception (bad : R.Exception (publicRead G t x T d)) :
    (installedSchedule R.rule G t x N).Inversion R.two R.three (words N d) := by
  refine R.exception_cover _ _ rfl rfl _ ?_ bad
  rintro i q a ⟨occur,ans⟩
  have hit := (installedAsk_iff R.rule G t x d i q).2 occur
  exact ⟨hit,(installedAnswer R.rule G t x T d i hit).symm.trans (congrArg BitVec.toFin ans)⟩

#print axioms exception_cover
#print axioms installed_exception
end Records
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
