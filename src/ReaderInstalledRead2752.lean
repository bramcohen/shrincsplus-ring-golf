import ReaderInstalledSource2752
import ReaderInstalledDecode2752
import ReaderGateOff2752

/-! Agreement on both kinds of genuine deep reads. ReaderInstalledProducer2752 §6. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open CappedWriter (Trial)
open Channel Channel.Live
open Physical (Locator releasedAt isQuarter packed position_inj)
open Uniform2754.Calls.Wire (Position Ring widen)
open _root_.Alias29.U2754.DigestP (Point)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling (Ordinary)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.U2754.Images (request)
open _root_.Alias29.Contest (extend)
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000

variable {V : Type} {d : Menu V} {S : Loc → BitVec 256} {h H : Hash}
    {sk : SecretKey} {G : ReaderGateP CappedWriter.size Empty V} {D : Finset Query}

def Keeps (G : ReaderGateP CappedWriter.size Empty V) (D : Finset Query) (H : Hash) :=
  ∀ q ∈ D, q ∉ freeP G.fams G.Δ G.sk → H q = G.T q

/-- The attached gate prescribes the non-seed deep packet. -/
theorem deep_packet_prescribed (a : Attached d S h sk G)
    (l : Loc) (ok : form l ≠ .out) (ns : form l ≠ .seed) :
    let c : DCell := (l, operands (U S h) l)
    let q := deepQuery c
    deepAt G.Δ q = some c ∧ kind G.Δ c.1 ≠ .seed ∧
      c.2 = gen G.Δ c.1 ∧ q ∉ N0 G.Δ (N1 G.fams) := by
  let c : DCell := (l, operands (U S h) l)
  let q := deepQuery c
  have shape : kind G.Δ l = form l := by rw [a.layer]; rfl
  have ne : kind G.Δ c.1 ≠ .seed := fun e => ns (shape.symm.trans e)
  have dec : deepAt G.Δ q = some c :=
    decode G.Δ c (fun e => ok (shape.symm.trans e))
  have op : c.2 = gen G.Δ c.1 := by rw [a.layer]; rfl
  have gd : GateDisj G.fams G.Δ :=
    gate_disj4 G.U G.R G.Q G.zavail G.M G.hid G.vs G.fi G.vo G.un G.pl G.Δ G.rs G.us
  have off : q ∉ N0 G.Δ (N1 G.fams) := by
    apply not_mem_N0
    · rintro ⟨c',dec',bad⟩
      rw [dec] at dec'
      cases dec'
      exact bad.elim ne (fun f => f op)
    · rintro ⟨s,e,_⟩
      rw [(gd q s e).1] at dec
      cases dec
  exact ⟨dec, ne, op, off⟩

/-- Deep cells have row at least two, while every quarter has row one. -/
theorem mask_deep_query {D : Finset Query} (t : Tab D)
    (c : DCell) (mem : deepQuery c ∈ D) :
    mask t ⟨deepQuery c, mem⟩ = t ⟨deepQuery c, mem⟩ := by
  unfold mask
  apply if_neg
  rintro ⟨r, quarter, same⟩
  have value : (ringQuery r).2.toNat = r.packet := by
    unfold ringQuery
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Ring.bound r)
  have word : r.packet = cellVal c := by
    rw [encode_eq c, ← same]
    exact value.symm
  have row := ring_row r
  rw [word, quarter.2.1] at row
  have lo := deep_row c
  omega

/-- Agreement at prescribed deep packets survives the quarter mask. -/
theorem masked_deep_packet_agree (a : Attached d S h sk G)
    (t g : Tab D) (hash : h = extend D ∅ t)
    (cover : ∀ c, deepQuery c ∈ D)
    (agree : ∀ q : D, q.val ∉ freeP G.fams G.Δ G.sk → t q = g q)
    (l : Loc) (ok : form l ≠ .out) (ns : form l ≠ .seed) :
    let Ht := extend D ∅ (mask t)
    let Hg := extend D ∅ (mask g)
    Ht (packet (U S Ht) l) = Hg (packet (U S Ht) l) := by
  have mask_read (u : Tab D) (c : DCell) :
      extend D ∅ (mask u) (deepQuery c) = extend D ∅ u (deepQuery c) := by
    simp only [extend, dif_pos (cover c), mask_deep_query]
  have labels : U S h = U S (extend D ∅ (mask t)) := by
    apply labels_eq
    intro k _ _
    change h (deepQuery (k, operands (U S h) k)) =
      extend D ∅ (mask t) (deepQuery (k, operands (U S h) k))
    rw [mask_read]
    exact congrFun hash _
  change extend D ∅ (mask t) (packet (U S (extend D ∅ (mask t))) l) =
    extend D ∅ (mask g) (packet (U S (extend D ∅ (mask t))) l)
  rw [← labels]
  let c : DCell := (l, operands (U S h) l)
  change extend D ∅ (mask t) (deepQuery c) = extend D ∅ (mask g) (deepQuery c)
  have off := (deep_packet_prescribed a l ok ns).2.2.2
  have value := agree ⟨deepQuery c, cover c⟩ (fun m => off (Finset.mem_filter.mp m).1)
  rw [mask_read, mask_read]
  simp only [extend, dif_pos (cover c), value]

variable (a : Attached d S h sk G) (keep : Keeps G D H)
    (cover : ∀ c, deepQuery c ∈ D)
include a keep cover

theorem readSeed (l : Loc) (seed : form l = .seed) :
    H (deepQuery (seedCell sk l)) = S l := by
  have g := seed_gen sk l seed
  have ok : kind G.Δ l ≠ .out := by
    rw [a.layer]
    change form l ≠ .out
    rw [seed]
    exact fun e => by cases e
  have dec := decode G.Δ (seedCell sk l) ok
  refine (keep _ (cover _) ?_).trans (a.seeds _ g _ dec rfl)
  rw [a.key_eq]
  exact fun m => (Finset.mem_filter.mp m).2 g

theorem readDeep (l : Loc) (ok : form l ≠ .out) (ns : form l ≠ .seed) :
    H (packet (U S h) l) = h (packet (U S h) l) := by
  let c : DCell := (l,operands (U S h) l)
  let q := deepQuery c
  obtain ⟨dec, ne, op, off⟩ := deep_packet_prescribed a l ok ns
  have eq := keep q (cover c) (fun m => off (Finset.mem_filter.mp m).1)
  refine eq.trans ((G.place.1 q c dec ne op).trans ?_)
  rw [a.layer]
  change reply S h (U S h) l = h (packet (U S h) l)
  rw [reply,if_neg ns,if_neg ok]

#print axioms deep_packet_prescribed
#print axioms mask_deep_query
#print axioms masked_deep_packet_agree
#print axioms readSeed
#print axioms readDeep
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
