import Uniform2752NonceGrantMessages
import Uniform2752NonceVectorSource
import ReaderPhysicalControlReplay2752
import SignLogInstalledGridColumn2752

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open CappedWriter (Trial size programs)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open _root_.Alias29.Contest (extend footprint)
open _root_.Alias29.U2752.SignerLog (sub)
open Uniform2752.Reader.Program (queryList)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
open Uniform2752.Reader.PM
open _root_.Alias29.Contest (machinePrograms)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.SignerLog.CapIssue (packetKey)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.Images.Pk (root merge repeatQ repeats)
open _root_.Alias29.U2754.Images
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)


open Finset
open _root_.Alias29.U2754.Images (request unpackCoefficients install RawTable select gather read_installed)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling

section
namespace PopulationScope
variable (a : Adversary size) (Q : ℕ)

def extra : Finset Query :=
  Bank.book ∪ trialSites a Q ∪
    (univ : Finset (ZMod (2^92) × Message)).image (fun t => msg t.1 t.2)

def domain := scope a (extra a Q)

theorem bank : Bank.book ⊆ domain a Q :=
  fun _ h => scope_extra a _ (mem_union.mpr (.inl (mem_union.mpr (.inl h))))

theorem trials : trialSites a Q ⊆ domain a Q :=
  fun _ h => scope_extra a _ (mem_union.mpr (.inl (mem_union.mpr (.inr h))))

theorem messages (r : ZMod (2^92)) (m : Message) : msg r m ∈ domain a Q :=
  scope_extra a _ (mem_union.mpr (.inr (mem_image.mpr ⟨(r,m),mem_univ _,rfl⟩)))

theorem sites (sk : SecretKey) (b : Address) : request (installationSeed sk) b ∈ domain a Q :=
  scope_request a _ sk b

#print axioms bank
#print axioms trials
#print axioms messages
#print axioms sites
end PopulationScope

namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow Supplier.Var) (Q : ℕ)
variable [MemberTab (Member F T a D R) D]
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)


variable [Nonempty R] {keys : ProbComp J}

theorem unusableMass (rep : T.Represents keys) :
    (Fintype.card {o // ¬ (installedDraw rows Q sites back).usable o} : ℚ) =
      lostMass F T * Fintype.card (carrier rows Q sites) := by
  let P := plan (compiled rows Q) sites
  letI : Nonempty P.spare := P.hasSpare
  exact carrier_count F T a D P.aux (Q-6) rep

#print axioms unusableMass
end SignedRow
end

section
structure PoolReadout {Ω V : Type} {n : ℕ} {D : Finset Query} (B : Draw Ω Empty V n D)
    (a : Adversary size) (sites : ∀ sk b, request (installationSeed sk) b ∈ D) (E : Type) where
  pool : Half → Half → Ω ≃ Pool a D E
  last : ∀ w i j, B.lastTable w i j =
    install (installationSeed (key i j)) D (sites (key i j))
      (pool i j w).1.1 (pool i j w).2.1
  coins : ∀ w i j, B.coins w = privateTape a D E (pool i j w)

namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow Supplier.Var) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
variable [MemberTab (Member F T a D R) D]


abbrev Replicas := Tickets T.p × R × Tables D × Tp (Q-6) × (plan (compiled rows Q) sites).spare

def Room : Prop := (plan (compiled rows Q) sites).room (coinAt T a D R)
  (originalAt T a D R installationSeed sites) (Q-6)

theorem poolReadout (room : Room rows Q sites) :
    ∃ b : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D,
      Nonempty (PoolReadout (installedDraw rows Q sites b) a sites (Replicas rows Q sites)) := by
  let G := plan (compiled rows Q) sites
  let n := Q-6
  let orig := originalAt T a D R installationSeed sites
  have matchAt (i j : Half) := fillFallback (active (D := D) (N := n) (eligible F T a D R))
    (fun w => coinAt T a D R w.1) (G.placed i j)
    (fun w => orig w.1 i j) (room i j)
  choose π hπ using matchAt
  let b := fun w i j => orig (π i j w).1 i j
  let B := G.expanded n b
  have exchanged (i j : Half) := B.free i j (G.fibres n b i j)
  choose ρ hρ using exchanged
  refine ⟨b,⟨⟨fun i j => (ρ i j).trans (G.poolIndex n (π i j)),?_,?_⟩⟩⟩
  · intro w i j
    change B.lastTable w i j = orig (π i j (G.flatten n (ρ i j w)).1).1 i j
    rw [← (hρ i j w).1]
    change (G.expanded n b).before _ _ _ = _
    rw [G.before_eq]
    unfold Draw.before
    split
    · rename_i h
      exact ((hπ i j).2 ⟨(G.flatten n (ρ i j w)).1,h⟩).symm
    · rfl
  · intro w i j
    exact (hρ i j w).2.symm.trans ((hπ i j).1 (G.flatten n (ρ i j w)).1).symm

#print axioms poolReadout
end SignedRow
end

section
namespace PoolReadout
variable {Ω V E : Type} {n : ℕ} {D : Finset Query} {B : Draw Ω Empty V n D}
    {a : Adversary size} {sites : ∀ sk b, request (installationSeed sk) b ∈ D}
    (u : PoolReadout B a sites E)

abbrev Basis (a : Adversary size) (E : Type) :=
  Half × Half × Tickets (rawMass unpackCoefficients) × Tickets (coinSample a).law.wt × E

def secret (b : Basis a E) : SecretKey := key b.1 b.2.1
def raw (b : Basis a E) : RawTable := b.2.2.1.1
def tape (b : Basis a E) : Coins := (coinSample a).out b.2.2.2.1.1

def index : (Ω × Half × Half) ≃ Basis a E × Unit × Tab D where
  toFun z :=
    let t := u.pool z.2.1 z.2.2 z.1
    ((z.2.1,z.2.2,t.1,t.2.2),(),t.2.1)
  invFun y :=
    let b := y.1
    ((u.pool b.1 b.2.1).symm (b.2.2.1,y.2.2,b.2.2.2),b.1,b.2.1)
  left_inv := by
    rintro ⟨w,i,j⟩
    exact Prod.ext ((u.pool i j).symm_apply_apply w) rfl
  right_inv := by
    rintro ⟨⟨i,j,r,c,e⟩,⟨⟩,x⟩
    dsimp only
    rw [(u.pool i j).apply_symm_apply]

def split (_ : Basis a E) (_ : Unit) : Tab D ≃ Tab D × Unit where
  toFun t := (t,())
  invFun := Prod.fst
  left_inv _ := rfl
  right_inv _ := rfl

def identity (_ : Basis a E) (_ : Unit) : Equiv.Perm (Tab D) := Equiv.refl _

def shuffle (_ : Basis a E) : Tab D ≃ Unit × Tab D where
  toFun t := ((),t)
  invFun := Prod.snd
  left_inv _ := rfl
  right_inv _ := rfl

def seed (b : Basis a E) := installationSeed (secret b)
theorem cover (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (b : Basis a E) (i : Address) : request (seed b) i ∈ D := sites _ _

theorem destinationAt (z : Ω × Half × Half) :
    destination (C := fun _ : Basis a E => Tab D) (R := fun _ _ => Unit)
      split identity shuffle seed (cover sites) raw u.index z = lastTableAt B z :=
  (u.last z.1 z.2.1 z.2.2).symm

theorem secretAt (z : Ω × Half × Half) :
    secret (u.index z).1 = key z.2.1 z.2.2 := rfl

theorem tapeAt (z : Ω × Half × Half) :
    B.coins z.1 = tape (u.index z).1 := u.coins z.1 z.2.1 z.2.2

theorem commonCoins (y z : Ω × Half × Half) (eq : (u.index y).1 = (u.index z).1) :
    B.coins y.1 = B.coins z.1 :=
  (u.tapeAt y).trans ((congrArg tape eq).trans (u.tapeAt z).symm)

#print axioms index
#print axioms cover
#print axioms destinationAt
#print axioms secretAt
#print axioms tapeAt
#print axioms commonCoins
end PoolReadout
end

section
namespace PoolReadout
variable {Ω V E : Type} {n : ℕ} {D : Finset Query} {B : Draw Ω Empty V n D}
    {a : Adversary size} {sites : ∀ sk b, request (installationSeed sk) b ∈ D}
    (u : PoolReadout B a sites E)

theorem selectedRaw (z : Ω × Half × Half) :
    gather (lastTableAt B z ∘ select (installationSeed (key z.2.1 z.2.2)) D
      (sites (key z.2.1 z.2.2))) = raw (u.index z).1 := by
  rw [lastTableAt,u.last]
  exact read_installed _ _ _ _ _
#print axioms selectedRaw
end PoolReadout

namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow Supplier.Var) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
variable [MemberTab (Member F T a D R) D]


theorem installedRaw (ω : {w // (installedDraw rows Q sites back).usable w}) (i j : Half) :
    gather ((installedDraw rows Q sites back).lastTable ω.val i j ∘
      select (installationSeed (key i j)) D (sites (key i j))) =
        (indexAt rows Q sites back ω).val.2.1.1 := by
  let B := installedDraw rows Q sites back
  let G := plan (compiled rows Q) sites
  let t := (G.link (Q-6)).symm ω
  let A := Installed.source (prepare (compiled rows Q))
  let g := G.gate t.1 i j
  let z := (swapCells t.2.1 (G.decode i j t.1 t.2.2.1).2).2
  have raw := (A.recordAt t.1).installed_raw D (key i j) (sites (key i j))
    t.1.val.2.1.1 (A.seedAt t.1) (A.saltAt t.1)
  refine Eq.trans (congrArg gather ?_) raw
  funext b
  let q := request (installationSeed (key i j)) b
  have mem : q ∈ D := sites (key i j) b
  have gen : Gen (key i j) q := request_gen _ _ b (installationSeed_ok _)
  have off : q ∉ freeP (B.gate ω i j).fams (B.gate ω i j).Δ (B.gate ω i j).sk := by
    intro h
    apply (mem_filter.mp h).2
    rw [B.hk]
    exact gen
  have kept := lastKeeps B ω i j q mem off
  simp only [extend,dif_pos mem] at kept
  have gg : Gen g.sk q := by
    change Gen (G.gate t.1 i j).sk q
    rw [G.hk]
    exact gen
  exact kept.trans (fullGate_genuine g z gg)

theorem memberRaw {E : Type}
    (u : PoolReadout (installedDraw rows Q sites back) a sites E)
    (z : carrier rows Q sites × Half × Half) (ok : (installedDraw rows Q sites back).usable z.1) :
    (indexAt rows Q sites back ⟨z.1,ok⟩).val.2.1.1 = PoolReadout.raw (u.index z).1 :=
  (installedRaw rows Q sites back ⟨z.1,ok⟩ z.2.1 z.2.2).symm.trans (u.selectedRaw z)

#print axioms installedRaw
#print axioms memberRaw
end SignedRow
end

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
