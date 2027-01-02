import ReaderLinkWhole2752

/-! ReaderLinkHistory2752. -/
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

open Uniform2754.Compiler
open _root_.Alias29.Contest (extend)
open _root_.Alias29.U2754.Images (request)
open _root_.Uniform2752.Reader.PM (Tab)
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (size programs)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 24000
set_option maxHeartbeats 3600000
namespace Exposure
open PoolReadout (Basis secret tape)
variable {Ω V E K : Type} [Fintype Ω] [Fintype E] {D : Finset Query} {Q : ℕ}
    {a : Adversary size} {Y : Draw Ω Empty V (Q-6) D}
    {sites : ∀ sk b, request (installationSeed sk) b ∈ D}
    (u : PoolReadout Y a sites E)
open OracleComp


open _root_.Alias29.Contest (Programs)

theorem read_origin {sz : Sizes} (pg : Programs sz) (sk : SecretKey) (h : Hash)
    (svc : Service sz K) (t : Raw sz Bool) (q : Query) (hq : q ∈ D)
    (v : BitVec 256) (n : ℕ) (hit : Event.read q v ∈ (real pg sk h svc t n).1.2) :
    v = h q ∧ ∃ j < n, address D (real pg sk h svc t j).1 = some ⟨q,hq⟩ := by
  induction n with
  | zero => cases hit
  | succ n ih =>
    by_cases old : Event.read q v ∈ (real pg sk h svc t n).1.2
    · obtain ⟨eq,j,hj,atj⟩ := ih old
      exact ⟨eq,j,Nat.lt_succ_of_lt hj,atj⟩
    have next : real pg sk h svc t (n+1) = follow pg sk h svc (real pg sk h svc t n) :=
      walk_step pg sk h svc _ n
    rw [next] at hit
    rcases state : real pg sk h svc t n with ⟨⟨raw,es⟩,rel⟩
    rw [state] at hit old
    cases raw with
    | done => exact (old hit).elim
    | sign m k =>
      simp only [follow,honest,List.mem_cons] at hit
      exact (old (hit.resolve_left (by intro e; cases e))).elim
    | ask r k =>
      have e : Event.read q v = Event.read (sz := sz) r (h r) :=
        (List.mem_cons.mp hit).resolve_right old
      obtain ⟨eq,val⟩ := Event.read.inj e
      subst r
      refine ⟨val,n,Nat.lt_succ_self n,?_⟩
      rw [state]
      simp [address,localCell,hq]

variable (service : Ω → Service size K)

def finalHistory (z : Ω × Half × Half) :=
  (real programs (key z.2.1 z.2.2) (extend D ∅ (lastTableAt Y z)) (service z.1)
    (treeAt a Q (Y.coins z.1) (drawKey Y z)) (Q-6)).1.2

theorem from_history (z : Ω × Half × Half) (q : Query) (v : BitVec 256)
    (mem : q ∈ hidden D (fullFrame u z).2.1.val)
    (seen : Event.read q v ∈ finalHistory (a := a) (Y := Y) service z) :
    ∃ i, wholeRead u service z i q v := by
  have hq := (mem_filter.mp mem).1
  obtain ⟨value,ex⟩ := read_origin programs (key z.2.1 z.2.2)
    (extend D ∅ (lastTableAt Y z)) (service z.1)
    (treeAt a Q (Y.coins z.1) (drawKey Y z)) q hq v (Q-6) seen
  obtain ⟨lt,hit⟩ := Nat.find_spec ex
  refine ⟨⟨Nat.find ex,lt⟩,mem,⟨q,hq⟩,hit,?_,rfl,?_⟩
  · intro j hj atj
    exact Nat.find_min ex hj ⟨lt_trans hj lt,atj⟩
  · rw [value]
    simp only [extend,dif_pos hq]
    rfl

#print axioms read_origin
#print axioms from_history
end Exposure
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
