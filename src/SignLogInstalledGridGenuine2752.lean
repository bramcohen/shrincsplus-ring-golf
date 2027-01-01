import SignLogInstalledGridScope2752
import SignLogInstalledGridCarrier2752
import ReaderPlaceFill2752

/-! Key-specific genuine answers on a common ordinary reader record.
The background remains fixed across the columns. The free cells are
filled later by the carrier. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open _root_.Alias29.Images.FieldTree (packHdr0)
open ShrincsGolf Finset OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.U2752
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable Laws)
open _root_.Uniform2752.Reader.Prep (Tags)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ev_const)
open _root_.Alias29.U2754.Images (Address request unpackCoefficients install RawTable select gather gather_bij read_installed untouched)
open _root_.Alias29.Contest (footprint)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Uniform2754.Compiler
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Windows (biasFactor)
open scoped Classical BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 10000

section
variable {sz : Sizes} {K V : Type} (O : Ordinary sz K V)

private theorem degree_field (p j i d x y) :
    ((Bottom.packet p j i d x y).val / 2^72) % 64 = d.val + 1 := by
  rw [Bottom.test_layout]
  omega

private theorem salt_byte {q : Query} (s : Salt q) : q.2.toNat % 256 = 2 := by
  have h := s.2.1
  have := Nat.mod_mod_of_dvd q.2.toNat (show 256 ∣ 2^64 by norm_num)
  omega

theorem Ordinary.genuine_kind {sk : SecretKey} {q : Query} {c : DCell}
    (g : Gen sk q) (e : deepAt O.Δ q = some c) : kind O.Δ c.1 = .seed := by
  have shape := (deepAt_some O.Δ e).2.2
  have lo := deep_low c
  rw [shape] at lo
  rcases g with ⟨s,_⟩ | ⟨_,(coef|bot),_⟩
  · exact False.elim (by have := salt_byte s; omega)
  · exact False.elim (by have := coef.2.1; omega)
  obtain ⟨_,p,i,x,y,eq⟩ := bot
  have row := Bottom.row_field c.1.1 c.1.2.1 c.1.2.2.1 c.1.2.2.2 c.2.1 c.2.2
  have deg := degree_field c.1.1 c.1.2.1 c.1.2.2.1 c.1.2.2.2 c.2.1 c.2.2
  unfold cellVal at shape
  rw [shape, ← eq, Bottom.row_field] at row
  rw [shape, ← eq, degree_field] at deg
  have r : c.1.2.1.val = 45 := row.symm
  have d : c.1.2.2.2.val = 35 := (Nat.add_right_cancel deg).symm
  unfold kind
  rw [if_neg (not_not.mpr (O.allSites c.1.2.1 c.1.2.2.1)), if_pos (And.intro r d)]

variable (D : Finset Query) (sk : SecretKey)
  (sites : ∀ b, request (installationSeed sk) b ∈ D)
  (raw : RawTable) (S : Loc → BitVec 256) (saltWord : Message → BitVec 256)

def saltPayload (q : Query) : Message := BitVec.ofNat 256 (q.2.toNat / 2^192)

def Ordinary.answers (q : Query) : BitVec 256 :=
  if Salt q then saltWord (saltPayload q) else
  match deepAt O.Δ q with
  | some c => if c.2.2.val = 0 then S c.1 else O.Δ.bg q
  | none => O.table D (installationSeed sk) sites raw q

def Ordinary.installedGate : ReaderGateP sz K V :=
  { O.gateAtKey D (installationSeed sk) sites raw sk (installationSeed_ok sk) with
    T := placeT O.families O.Δ O.Δ.bg sk (O.answers D sk sites raw S saltWord)
    place := place_placeT O.families O.Δ O.Δ.bg sk
      (gate_disj4 O.U O.R O.Q O.zavail O.M O.hid O.vs O.fi O.vo O.un O.pl O.Δ O.rs O.us)
      (O.answers D sk sites raw S saltWord) }

theorem Ordinary.installed_read (q : Query) (g : Gen sk q) :
    (O.installedGate D sk sites raw S saltWord).T q = O.answers D sk sites raw S saltWord q :=
  hI_of_seed O.families O.Δ O.Δ.bg sk
    (gate_disj4 O.U O.R O.Q O.zavail O.M O.hid O.vs O.fi O.vo O.un O.pl O.Δ O.rs O.us)
    (O.answers D sk sites raw S saltWord)
    (fun _ _ h e => .inl (O.genuine_kind h e)) q g

theorem Ordinary.installed_salt (q : Query) (g : Gen sk q) (s : Salt q) :
    (O.installedGate D sk sites raw S saltWord).T q = saltWord (saltPayload q) := by
  rw [O.installed_read D sk sites raw S saltWord q g, Ordinary.answers, if_pos s]

theorem Ordinary.installed_seed (q : Query) (g : Gen sk q) {c : DCell}
    (e : deepAt O.Δ q = some c) (z : c.2.2.val = 0) :
    (O.installedGate D sk sites raw S saltWord).T q = S c.1 := by
  have lo := deep_low c
  rw [(deepAt_some O.Δ e).2.2] at lo
  have ns : ¬ Salt q := by intro h; have := salt_byte h; omega
  rw [O.installed_read D sk sites raw S saltWord q g, Ordinary.answers, if_neg ns, e]
  exact if_pos z

theorem Ordinary.installed_request (b : Address) :
    (O.installedGate D sk sites raw S saltWord).T (request (installationSeed sk) b) =
      O.table D (installationSeed sk) sites raw (request (installationSeed sk) b) := by
  have lo := request_low (installationSeed sk) b
  have ns : ¬ Salt (request (installationSeed sk) b) := by
    intro h
    have := salt_byte h
    omega
  rw [O.installed_read D sk sites raw S saltWord _ (request_gen sk _ b (installationSeed_ok sk)),
    Ordinary.answers, if_neg ns]
  cases e : deepAt O.Δ (request (installationSeed sk) b) with
  | none => rfl
  | some c =>
    have bad := deep_low c
    rw [(deepAt_some O.Δ e).2.2] at bad
    omega

theorem Ordinary.installed_raw :
    gather ((fun q : D => (O.installedGate D sk sites raw S saltWord).T q.val) ∘
      select (installationSeed sk) D sites) = raw := by
  refine Eq.trans (congrArg gather ?_) (read_installed (installationSeed sk) D sites raw
    (fun e => O.Δ.bg e.val))
  funext b
  change (O.installedGate D sk sites raw S saltWord).T (request (installationSeed sk) b) = _
  rw [O.installed_request D sk sites raw S saltWord, Ordinary.table, dif_pos (sites b)] <;> rfl

theorem fullGate_genuine (g : ReaderGateP sz K V) (z : WordMap (freeP g.fams g.Δ g.sk))
    {q : Query} (hg : Gen g.sk q) : (fullGate g z).T q = g.T q := by
  have off : q ∉ freeP g.fams g.Δ g.sk := fun h => (Finset.mem_filter.mp h).2 hg
  change _root_.Alias29.U2752.Coupled.fillFree g.T z q = g.T q
  rw [_root_.Alias29.U2752.Coupled.fillFree, dif_neg off]

#print axioms fullGate_genuine
#print axioms Ordinary.installed_raw
#print axioms degree_field
#print axioms salt_byte
#print axioms Ordinary.genuine_kind
#print axioms Ordinary.installed_read
#print axioms Ordinary.installed_salt
#print axioms Ordinary.installed_seed
#print axioms Ordinary.installed_request
end
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
