import Uniform2752ReaderUnlinked
import Uniform2752ReaderFour

/-! An input hit from one of the four replayed gate families reaches
the correct nonlinked row. Decode and the history both come from the
physical family, independently of the digest table. -/
namespace Uniform2754.Compiler.Tape.ReaderService.Four
open ShrincsGolf
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Calls.Wire (Ring)
open Outer.Joint.ExtMeterB.Seed
open _root_.Alias29.U2752.Verifier.Leaf (Packet)
open _root_.Alias29.U2752.PacketClassifier
open _root_.Alias29.U2752.ChainDigit (Address)
open Short2755.Primary.RootGame.Alias29.External.Projection (FibTab frame)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 10000
attribute [local irreducible] frame
variable {sz : Sizes} {V : Type} (f : Four sz V)

/-- The enlarged payload length is immaterial to the address decoder. -/
private def shadow (d : Deep sz Empty) : Deep (enlarged sz) Empty where
  siteOK := d.siteOK
  avail _ _ := false
  U := d.U
  D := d.D
  bg := d.bg
  other _ _ _ := none
  grant _ _ _ := false
  sign _ _ _ := none

theorem disjoint (d : Deep sz Empty) (o : Message → Lookup)
    (rs : RecShape f.R) (us : UpShape f.U) :
    GateDisj (Gated.families f.gates o) d :=
  gate_disj4 f.U f.R f.Q f.avail f.M f.hid f.vs f.fi f.vo f.un f.pl (shadow d) rs us

def ChainQueries := ∀ q, f.U.chain q →
  ∃ (a : Address) (st : ℕ) (x : BitVec 129), a.layer < 4 ∧ st < 128 ∧ a.query st x = q

private theorem ring_kind (r : Ring) : PacketLinks.unlinked (classifyQuery (ringQuery r)) := by
  apply PacketLinks.nonzero_tag
  have e : (ringQuery r).2.toNat = r.packet := by
    show (BitVec.ofNat _ r.packet).toNat = r.packet
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Ring.bound r)
      (by rw [show (ringQuery r).fst = 0 from rfl]))
  rw [e, ring_low]
  decide

theorem ordinary (cq : f.ChainQueries) {q : Query} {s : GCell f.gates}
    (found : gateAt f.gates q = some s) {es : History (enlarged sz)}
    {v : View (Empty × Coord)} (h : (f.gates s.1).Hit es s.2 v) :
    PacketLinks.unlinked (classifyQuery q) := by
  have dc := gateAt_some f.gates found
  obtain ⟨j,c⟩ := s
  simp only at dc h
  match j, c, dc, h with
  | ⟨0,_⟩, r, e, _ => rw [f.Q.dec_enc q r e]; exact ring_kind r
  | ⟨1,_⟩, r, e, _ => rw [f.M.dec_enc q r e]; exact ring_kind r
  | ⟨2,_⟩, _, _, hit => exact False.elim hit
  | ⟨3,_⟩, c, e, hit =>
    have eq : q = (show {q // q ∈ f.U.cells} from c).1 := (f.gates 3).dec_enc q c e
    have hu : f.U.Hit es (show {q // q ∈ f.U.cells} from c).1 := hit
    rw [eq]
    obtain ⟨a,st,x,hl,hs,hq⟩ := cq _ hu.1
    rw [← hq]
    exact PacketLinks.chain_kind (classify_chain a st x hl hs)

structure Setup (sz : Sizes) where
  base : Deep sz Empty
  selector : FibTab
  available : List (Entry sz) → Loc → Bool
  payload : List (Entry sz) → Message → Lookup → Option (Signature sz)
  site : Packet → Prop
  tip : List (Entry sz) → Query → Option ℕ
  pk : PublicKey

def board (b : Setup sz) : Board sz :=
  ⟨b.base,b.selector,b.available,b.payload,4,f.gates,f.choose,b.site,b.tip,b.pk⟩

theorem price (b : Setup sz) (cq : f.ChainQueries) (clear : Gated.Clear f.gates)
    (rs : RecShape f.R) (us : UpShape f.U) (o : Message → Lookup)
    {q : Query} {s : GCell f.gates} (found : gateAt f.gates q = some s)
    {es : History sz} {v : View (Empty × Coord)}
    (hit : ((Gated.families f.gates o) s.1).Hit es s.2 v) :
    Route.Plain q ∧ charged s.1
      ((f.board b).route.quote (es.map (annotate o)) q).bid := by
  obtain ⟨out,nf⟩ := f.disjoint b.base o rs us q s found
  have notSpecial (h : frame q ≠ none ∨ q = padding) : False := by
    have bad := clear q h
    rw [found] at bad
    cases bad
  refine ⟨⟨Classical.byContradiction fun h => notSpecial (.inl h),
    fun h => notSpecial (.inr h),nf⟩,?_⟩
  have actual : (f.gates s.1).Hit ((es.map (annotate o)).map Gated.pack) s.2 v := by
    rw [Gated.ticket]
    exact hit
  have hs : (f.board b).route.stage q = .other :=
    PacketLinks.ordinary (FreeGate f.gates) (PacketLinks.starts b.site)
      (PacketLinks.finishes b.site) q (f.ordinary cq found actual)
  rw [(f.board b).gate _ q (g := s) out found hs]
  exact preserved _ _ _ (f.charge _ s v actual)

end
end Uniform2754.Compiler.Tape.ReaderService.Four
