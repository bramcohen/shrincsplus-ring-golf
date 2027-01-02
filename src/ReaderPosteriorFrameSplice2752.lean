import ReaderMeasureSeedFootprint2752
import Uniform2752CoupledDisj

/-! Message coordinates are separate from the actual paid decoder inputs. -/
namespace Uniform2752.Reader.ConcreteKernel.InstalledPosterior

open Finset ShrincsGolf
open Alias29.Shortage (Ans)
open Alias29.U2752 (legacy2752)
open Alias29.U2752.PacketClassifier (classifyQuery classify_msg PacketKind)
open Alias29.U2752.MaskClasses (classes2752 row2752 kindRow htOfKind offerAddr2752 offerOf_class placeOf inG)
open Alias29.U2752.OfferClass (offerOf)
open Alias29.U2752.SignerLog.Scan.TargetStages.Isolated (focusedEntry)
open Alias29.Contest (extend)
open Alias29.U2754.Images (RawTable)
open Uniform2752.Reuse.Mask (layoutDeep)
open Uniform2752.Reuse.Mask.LogRows
open Uniform2752.Reader.PaidCylinder (paidBase)
open Uniform2752.Reader.FocusedOwner (E)
open Uniform2752.Reader.FocusedFoot (focusedFoot focused_replace)
open Uniform2752.Reader.Prep.Measure (Policy)
open Uniform2752.Reader.PM (quarter_book)
open Uniform2752.Reader.QuarterShift (cellSwap cellSwap_off_quarter cellSwap_involutive deepZeros)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
  (ringQuery ring_low DCell deepQuery cellVal deep_low)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
  (msg_low packet U labels_eq)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank messages)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg msg_inj)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (usable)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open Short2755.Primary.RootGame.Alias29.External.Strong2754.Physical (decoderP)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (quietScan)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid (Tables)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling.DirectColumn
  (SeedWords)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 26000

private theorem frame_class {q : Query} (h : q ∈ msgCoordinates) : classifyQuery q = .framed := by
  obtain ⟨⟨s, m⟩, _, rfl⟩ := Finset.mem_image.mp h
  exact classify_msg s m

private theorem frame_low {q : Query} (h : q ∈ msgCoordinates) : q.2.toNat % 256 = 3 := by
  obtain ⟨⟨s, m⟩, _, rfl⟩ := Finset.mem_image.mp h
  exact msg_low m s

private theorem frame_row {q : Query} (h : q ∈ msgCoordinates) : row2752 q = none := by
  have offer : offerOf q = none := by
    cases e : offerOf q with
    | none => rfl
    | some o =>
      obtain ⟨n, kind⟩ := offerOf_class e
      rw [frame_class h] at kind
      cases kind
  simp [row2752, frame_class h, kindRow, htOfKind, offerAddr2752, offer, placeOf]

private theorem footprint_off_frame {D : Finset Query} (p : Policy D)
    (extraOff : ∀ d : D, d.val ∈ msgCoordinates → ¬ p.extra d) (x : Tables D) (d : D)
    (h : focusedFoot p E x d) : d.val ∉ msgCoordinates := by
  intro msg
  obtain extra | ⟨l, n, hl, i, j, rfl⟩ | ⟨j, rfl, _⟩ |
      ⟨a, t, c, _, j, rfl, _⟩ | ⟨a, t, c, _, j, rfl, _⟩ |
      ⟨a, t, c, _, j, rfl, _⟩ | ⟨a, _, j, rfl, _, _⟩ := h
  · exact extraOff d msg extra
  · have fixed := endpoint_fixed p.hb l n hl i j
    change inG (classifyQuery (endpoint p.hb l n i j).val) at fixed
    rw [frame_class msg] at fixed
    exact fixed
  · have top := j.property
    change topPacket (classifyQuery j.val.val) at top
    rw [frame_class msg] at top
    exact top
  · have row := j.property
    change row2752 ((layoutDeep D).top.block a j).val = some (.top a) at row
    rw [frame_row msg] at row
    cases row
  · have row := j.property
    change row2752 ((layoutDeep D).suffix.block a j).val = some (.suffix a) at row
    rw [frame_row msg] at row
    cases row
  · have row := j.property
    change row2752 ((layoutDeep D).branch.block a j).val = some (.branch a) at row
    rw [frame_row msg] at row
    cases row
  · have row := j.property
    change row2752 ((layoutDeep D).leaf.block a j).val = some (.leaf a) at row
    rw [frame_row msg] at row
    cases row

private theorem deep_query_low (c : DCell) : (deepQuery c).2.toNat % 256 = 231 := by
  simp only [deepQuery, BitVec.toNat_ofNat]
  change (cellVal c % 2^512) % 256 = 231
  rw [Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 2^512)]
  exact deep_low c

private theorem deepZeros_splice {D : Finset Query} (seed : SeedWords) (h : Tables D)
    (w : ↥msgCoordinates → BitVec 256) :
    deepZeros D seed (spliceMsg h w) = deepZeros D seed h := by
  have eq : U seed (extend D ∅ (Uniform2752.Reader.PM.mask h)) =
      U seed (extend D ∅ (Uniform2752.Reader.PM.mask (spliceMsg h w))) := by
    apply labels_eq
    intro l _ _
    let q := packet (U seed (extend D ∅ (Uniform2752.Reader.PM.mask h))) l
    change extend D ∅ (Uniform2752.Reader.PM.mask h) q =
      extend D ∅ (Uniform2752.Reader.PM.mask (spliceMsg h w)) q
    have off : q ∉ msgCoordinates := fun mem => by
      have low := frame_low mem
      have deep : q.2.toNat % 256 = 231 := deep_query_low _
      omega
    by_cases inside : q ∈ D
    · simp [extend, inside, Uniform2752.Reader.PM.mask, spliceMsg, off]
    · simp [extend, inside]
  unfold deepZeros
  rw [eq]

theorem rowDecisions_splice (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ)
    (input : Input legacy2752.sizes .sign) (seed : SeedWords)
    (h : Tables (domain a Q)) (w : ↥msgCoordinates → BitVec 256) :
    rowDecisions a Q input (spliceMsg h w) seed = rowDecisions a Q input h seed := by
  let p : Policy (domain a Q) :=
    ⟨bank a Q, paidBase (bank a Q) input, _root_.Uniform2752.Reader.Prep.Measure.Owner.zeroExit, focusedEntry input, fun _ => False⟩
  let turn := cellSwap (quarter_book (bank a Q)) (deepZeros (domain a Q) seed h)
  have fixes (c : ↥(domain a Q)) (mem : c.val ∈ msgCoordinates) : turn c = c := by
    apply cellSwap_off_quarter
    rintro ⟨r, _, eq⟩
    have tag := frame_low mem
    rw [← eq] at tag
    simp only [ringQuery, BitVec.toNat_ofNat, Nat.mod_eq_of_lt r.bound, ring_low] at tag
    omega
  have preserve (d : ↥(domain a Q)) (off : d.val ∉ msgCoordinates) :
      (turn d).val ∉ msgCoordinates := by
    intro mem
    have inj : Function.Injective turn := (cellSwap_involutive _ _).injective
    have same : turn d = d := inj (fixes (turn d) mem)
    exact off (same ▸ mem)
  have agree (d : ↥(domain a Q)) (off : d.val ∉ msgCoordinates) :
      shift a Q seed h d = shift a Q seed (spliceMsg h w) d := by
    change h (turn d) = spliceMsg h w
      (cellSwap (quarter_book (bank a Q)) (deepZeros (domain a Q) seed (spliceMsg h w)) d)
    rw [deepZeros_splice]
    exact (dif_neg (preserve d off)).symm
  exact (focused_replace p E _ _ (fun d hd =>
    agree d (footprint_off_frame p (fun _ _ bad => bad) (shift a Q seed h) d hd))).mask_eq.symm

theorem observedWords_splice (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ)
    (h : Tables (domain a Q)) (w : ↥msgCoordinates → BitVec 256) (rm : Salt × Message) :
    observedWords a Q (spliceMsg h w) rm =
      w ⟨msg rm.1 rm.2, Finset.mem_image.mpr ⟨rm, Finset.mem_univ _, rfl⟩⟩ :=
  dif_pos (Finset.mem_image.mpr ⟨rm, Finset.mem_univ _, rfl⟩)

def frameIndex : (Salt × Message) ≃ ↥msgCoordinates := by
  let index (t : Salt × Message) : ↥msgCoordinates :=
    ⟨msg t.1 t.2, Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩⟩
  refine Equiv.ofBijective index ⟨?_, ?_⟩
  · intro a b eq
    exact Prod.ext (msg_inj (congrArg Subtype.val eq)).1 (msg_inj (congrArg Subtype.val eq)).2
  · intro d
    obtain ⟨p, _, eq⟩ := Finset.mem_image.mp d.property
    exact ⟨p, Subtype.ext eq⟩

def frameWords : (↥msgCoordinates → BitVec 256) ≃ (Salt × Message → BitVec 256) :=
  Equiv.arrowCongr frameIndex.symm (Equiv.refl _)

section ActualKernel

variable (a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes) (Q : ℕ) (input : Input legacy2752.sizes .sign)

def frameLive (h : Tables (domain a Q)) (seed : SeedWords) : Bool :=
  decide (usable (rowDecisions a Q input h seed))

def frameDecoder (raw : RawTable) (h : Tables (domain a Q)) (seed : SeedWords) :=
  decoderP point2752 (quietScan (carryOfTop raw (shift a Q seed h))) (rowDecisions a Q input h seed)

theorem frameDecoder_splice (raw : RawTable) (h : Tables (domain a Q))
    (w : ↥msgCoordinates → BitVec 256) (seed : SeedWords) :
    frameDecoder a Q input raw (spliceMsg h w) seed = frameDecoder a Q input raw h seed := by
  simp only [frameDecoder, carry_shift, carry_splice, rowDecisions_splice]

theorem kernel_frame_sum (raw : RawTable) (h : Tables (domain a Q)) (x : Payload) :
    (∑ w : ↥msgCoordinates → BitVec 256, kernel a Q input raw (spliceMsg h w) x) =
      (Fintype.card (BitVec 256) : ℚ) ^ Fintype.card (Salt × Message) *
        priorProductWt (frameLive a Q input h) (frameDecoder a Q input raw h) x := by
  have weight (w : ↥msgCoordinates → BitVec 256) :
      kernel a Q input raw (spliceMsg h w) x =
        posteriorProductWt (frameLive a Q input h) (frameDecoder a Q input raw h) (frameWords w) x := by
    change posteriorProductWt (frameLive a Q input (spliceMsg h w))
      (frameDecoder a Q input raw (spliceMsg h w)) (observedWords a Q (spliceMsg h w)) x = _
    have hl : frameLive a Q input (spliceMsg h w) = frameLive a Q input h := by
      funext seed
      simp only [frameLive, rowDecisions_splice]
    have hd := funext (frameDecoder_splice a Q input raw h w)
    have words : observedWords a Q (spliceMsg h w) = frameWords w :=
      funext (observedWords_splice a Q h w)
    rw [hl, hd, words]
  simp_rw [weight]
  rw [Equiv.sum_comp frameWords]
  exact posteriorProductWt_frame_sum _ _ x

theorem decoded_positive (raw : RawTable) (h : Tables (domain a Q))
    (i : Fin (decoded a Q input).N) :
    0 < kernel a Q input raw h ((decoded a Q input).dec raw h i) := by
  let dk := decoded a Q input
  let x := dk.dec raw h i
  letI : Nonempty {j : Fin dk.N // dk.dec raw h j = x} := ⟨⟨i, rfl⟩⟩
  have card : (0 : ℚ) < Fintype.card {j : Fin dk.N // dk.dec raw h j = x} := by positivity
  rw [dk.count] at card
  change 0 < kernel a Q input raw h x
  by_contra! nonpos
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg dk.N) nonpos)) card

theorem decoded_live_frames (raw : RawTable) (h : Tables (domain a Q))
    (i : Fin (decoded a Q input).N)
    (on : frameLive a Q input h ((decoded a Q input).dec raw h i).1 = true) :
    let x := (decoded a Q input).dec raw h i
    ∃ fib, x.2.2.2.2 = some fib ∧ ∀ k : Salt × Message,
      fib (k, frameDecoder a Q input raw h x.1 (observedWords a Q h k)) = observedWords a Q h k :=
  posteriorProductWt_live (frameLive a Q input h) (frameDecoder a Q input raw h)
    (observedWords a Q h) _ on (decoded_positive a Q input raw h i)

theorem decoded_inactive_frame (raw : RawTable) (h : Tables (domain a Q))
    (i : Fin (decoded a Q input).N)
    (off : frameLive a Q input h ((decoded a Q input).dec raw h i).1 = false) :
    ((decoded a Q input).dec raw h i).2.2.2.2 = none :=
  posteriorProductWt_inactive (frameLive a Q input h) (frameDecoder a Q input raw h)
    (observedWords a Q h) _ off (decoded_positive a Q input raw h i)

end ActualKernel

#print axioms kernel_frame_sum
#print axioms decoded_live_frames
#print axioms decoded_inactive_frame
#print axioms rowDecisions_splice
#print axioms observedWords_splice

end
end Uniform2752.Reader.ConcreteKernel.InstalledPosterior
