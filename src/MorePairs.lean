import Conditional
import AllMean
namespace Short2755.Primary.MorePairs
open Windows Credit Coverage Pooled Headroom
set_option maxHeartbeats 140000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def totals : List ℕ := [1928735352679717595715108045027494546996092572949,
8321302096225540086816143917165722538953207307303,
33282420167287728690510427586039789893978572157507,
124908379191217268859219908324345910969830641811825,
443911174164489419363061555253465396024837865624322,
1504605151101718696884946482663315011417146460526394,
4891414367050015002687865948573065494370343226190140,
15322524432664574473270561401494710718943523062327298,
46425589840496005482424968814950744199456006523228689,
136487312866177279865607251311639837810866072771795452,
390390273699291659140210448098805401902702309122404690,
1088861231692032743624573011181146752091156040254064213,
2967368473327605091215845163898394671490325762429229431,
7914855986562275405368793812159132025147319960564928071,
20693908256688505623917075697322571809528026517795017189,
53106670608187280078021958647836465763165289122708792240,
133930231767974277569094572905954678969145540852996151210,
332273912309357691532256389613860014522158790149819762805,
52402876403478420691206956561880331775546892727277,
158126719708785531217570396315913261081942337434820,
460520435717023858878862022189115530533857966559676,
1299184002767023352202448823679155417533298231003173,
3561183907736944141071331388166948852589576253775498,
9509090492903520688008892614897822059182265384578315,
24789040609837979017008645312559088891949121274376425,
63209130975873380772728054662052380683400196307311955,
157911786939342887015663182552428312746206066457334162,
387070546807648816415868183705457344972852992431675239,
932092159521684498602906317423731014909837845783157950,
2207557351501119953447916925139254414114513838589066778,
5147448479599188156093915718441805443327280288169061959]

def indices := ((List.range 18).map fun i => (16,i+10)) ++
  ((List.range 13).map fun i => (32,i+15))
def rates := indices.zipWith (fun z v =>
    let t := if z.1 = 16 then PairJoint.data16 else PairJoint.data32
    2 * (v : ℚ) * z.1 / (16 * (t.ref.getD z.2 0 : ℚ))) totals
def charge (w : Row) : ℚ :=
  ((PairJoint.costs w).zipWith (fun v x => (v : ℚ)*x) rates).sum/10^12
def free : ℚ := 277151/10^7
def fraction : ℚ := 173264/10^7

theorem fits (w : Row) (hw : w ∈ tightTable) :
    charge w ≤ fraction * (part true w).v ∧
    charge w/(4*d .equal) + free * (part true w).m ≤ Shared.active w := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

structure Left (w : Row) (r : Raw) : Prop where
  mean : (r.norm 0).m ≤ (part false w).m + Headroom.priced w + added w + topCost w + (6-allCap)*selectM w
  high : (r.norm 0).u ≤ (Shared.t w).u
  fire : (r.norm 0).f ≤ (Shared.t w).f
  heavy : 0 ≤ (r.norm 0).h ∧ (r.norm 0).h ≤ (r.norm 0).m
  lower : (r.norm 0).h ≤ Shared.payAll r
  combined : Shared.payAll r ≤ Shared.inactive w + charge w/(4*d .equal) + free * (part true w).m

theorem bridge {w : Row} (hw : w ∈ tightTable) {r : Raw} (h : Left w r) :
    Shared.Bounds w r := by
  refine ⟨?_,h.high,h.fire,h.heavy,h.lower,?_⟩
  · linarith only [h.mean,(allFit w hw).2]
  · unfold Shared.budget
    linarith only [h.combined,(fits w hw).2]

theorem fromIsolatedAndPairs (q : ℕ) (low : 761376 ≤ q) (high : q ≤ 2^127) (p : ℚ)
    (raw : Row → Raw) (inputs : ∀ w ∈ tightTable, Left w (raw w))
    (rates : ∀ w (_hw : w ∈ tightTable), w.lo ≤ q → q ≤ w.hi →
      Shared.Ready w (raw w) → ∀ data, momentsOK data w →
      ∃ t e : ℚ, p ≤ allowance * combined131 q t e ∧
        t ≤ tier*(q*tape131 .equal w)+2/2^160 ∧ e ≤ q*early131 w) :
    p ≤ q * (limit .equal/2^127) := by
  exact Shared.close q low high p raw (fun w hw => bridge hw (inputs w hw)) rates

#print axioms bridge
#print axioms fits
#print axioms fromIsolatedAndPairs
end Short2755.Primary.MorePairs
