"""Exact checks and small reader examples for WorkerThreeMachineReader.

Python 3.11+, standard library. Read only the pinned public sources. The
examples below are finite models of the event accounting, not image runs.
"""
from fractions import Fraction as Q
from functools import cache
from itertools import permutations, product
from pathlib import Path
import re
import subprocess


if not __debug__:
    raise SystemExit("Run without -O so the checks are active.")

ROOT = Path(__file__).resolve().parents[3]
PIN = "32dcc5c6bcb008c9985d5a703a08378f26accb0b"
READER = "c32b017aa92485ad4c4e6ad654ed895ed13c8ea9"
FINAL = "Uniform2752FinalP"
DRIVER = "Uniform2754TransportBottomDriver"
S = 2**128
F = Q(1, S)
BETA = 1 + Q(1, 2**80)
LIFETIME = 2**40
J = 255
PADDING = 4
C0 = 119808
B = 26 * C0


@cache
def source(name, rev=PIN):
    file = name if name.endswith(".md") else f"src/{name}.lean"
    return subprocess.check_output(["git", "show", f"{rev}:{file}"], cwd=ROOT, text=True)


def expect(name, *pieces, rev=PIN):
    body = " ".join(source(name, rev).split())
    for piece in pieces:
        assert piece in body, (name, piece)


def interfaces():
    expect("Images2752", "submission Keygen.Image2752.image Signer.image Verifier.image",
           "images2752.sizes.signature = 2752")
    expect("ShrincsGolf/Parameters", "LIFETIME : Nat := 2 ^ 40", "SECURITY_BITS : Nat := 127",
           "FAILURE : ENNReal := 1 / 2 ^ 128")
    expect("ShrincsGolf/Statements", "def Submission.Security",
           "won = true ∧ calls ≤ Q | submission.securityExperiment adversary]")
    expect("Alias29ColumnContest", "theorem machine_game", "theorem security_below_keygen_of")
    expect("Uniform2752Leaf221Glue", "theorem security_of_leaf",
           "3 ≤ Q → Q - 2 ≤ 2 ^ 127", "submission.Security := by")
    expect("Uniform2752RunDomain", "Alias29.U2754.Images.Bank.book ∪",
           "InstallGame.domain (Alias29.Contest.machinePrograms Alias29.U2752.images2752)")
    expect(FINAL + "Tops2752", "fun _ => layoutDeep D", "theorem law2752",
           "FirstPasses (L2752 D) (W2752 Ut Us Ub Uo ρ)",
           "productFail (L2752 D) (W2752 Ut Us Ub Uo)")
    expect("Uniform2752MaskClasses", ".ringUnary => some ((unpackWord q.2 0).toNat / 256)",
           "posAddr (o.leaf % 512 + 512 * o.parent)")
    expect("Uniform2752OfferClass", "some ⟨w0 / 256 % 16, w0 / 4096, w1⟩",
           "treeAddr 0 (o.leaf + 1024 * o.parent)", "treeAddr 1 (o.leaf + 512 * o.parent)",
           "treeAddr 2 (o.leaf + 512 * o.parent)")
    expect("MomentKeyMass", "Pr[fun x => ¬usable (a x) | keys] ≤ eps 160")
    expect("Rates", "def biasFactor : ℚ := 1+1/2^80")
    expect("Uniform2754FinalOuter", "def perAction : ℚ := 17*(1/2^128)^2+4/2^272")
    expect(DRIVER + "LiveTimed", "h.length = j + i.val", "d i = e i →")
    expect(DRIVER + "UnderCap", "restrict (adv key) (min q LIFETIME)", "theorem under_safe")
    expect(DRIVER + "Trace", "Trace.other (next a (.read q a :: es) rel)",
           "next a (.issue m a :: es) avail")
    expect(DRIVER + "Visible", "if signal g c ∨ R.hit z then 1 else 0")
    expect(FINAL + "ExtMeterBaseB", "rate.k ≤ e + 1", "rate = ⟨0, 0, 0⟩",
           "rate = ⟨1, 0, 0⟩", "def rewardExt")
    expect(FINAL + "ExtMeterBound", "theorem posted_pay_ext", "(safe : pg.Safe L)",
           "(quiet : game.oth = pure false) (timed : Timed V 0)")
    expect(FINAL + "Averaged", "main : ∀ L, Stopped.permitted (Q-2) L → ∀ w k",
           "rare : ∀ w k, ¬strong (fail k)", "other : ∀ k, ¬usable (fail k) → amount k ≤ 1")
    expect(FINAL + "Point2752", "point2752.K = 5713", "⟨197, by decide, 75723, by decide⟩")
    expect("Uniform2754DrawPScale", "def ratio (P : Point) : ℚ := (P.K : ℚ) / 4002")
    expect(FINAL + "ProductAssemblyStoreC", "tableRead Draw2754P.trueDirectFee k i ≤ qFeeSC",
           "rd k i Draw2754P.ordDiag ≤ quoteDiagSC")
    expect(FINAL + "TopPoint36StoreUAC", "theorem witnessed_point2752_36cStoreUAC",
           "a+dd ≤ 21150", "dd ≤ 1150", "≤ 40000/10^6", "30980811/151000000000000",
           "largeBill coreHeavy + 92/10^6 + 2/10^16", "c ≤ (36/100 * 19573)/10^6",
           "Comparison point2752 fail coin v adv n Q amount gap", "law : Laws keys fail",
           "n k i ≤ 2^41", "expectedValue keys gap", "1/2^132", "expectedValue keys amount",
           "actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ)")


def bridges():
    expect("Uniform2754ImagesDomain", "theorem included {q : Query} (h : q.1 = 0) : q ∈ book")
    expect("Uniform2754ImagesPhysical", "∀ a,request seed a ∈ book := fun _ => included rfl")
    expect("Uniform2752PacketClassifier",
           "if (frame q).isSome then .framed else if q.1 ≠ 0 then .other")
    expect("Uniform2752MaskOwnerWitness", "def layoutDeep (D : Finset Query) : Layout D")
    expect("Alias29ColumnReseed", "def original : ProbComp (Seed D)", "let x ← tableDraw D")
    expect(FINAL + "Tops2752", "theorem law2752 {D : Finset Query}",
           "avgKeys nu (Short2755.Primary.RootGame.Alias29.External.Experiment.original D)")
    expect(DRIVER + "Visible", "let z := {c with otherBad := false} "
           "(if signal g c ∨ R.hit z then 1 else 0) + R.fee z",
           "def tables := expectedValue (tab (fun (_ : Msg) => (config g).r0Dist)) fun r => "
           "expectedValue (tab (fun _ => d)) fun T => "
           "readout g R (erun (config g) r T A q L emptyCore).1")
    expect(DRIVER + "Capped", "(erun d r T (c.project x t es rel).player n L b).1")
    expect("Alias29ColumnEagerInv", "theorem tinv_empty", "TInv P r0t V (emptyCore : Core G Msg D)")
    expect(DRIVER + "RecoveredStates", "theorem states_from_terminal",
           "states x (c.responding frame (fun z => digestAt f z.1 z.2) (signedAt f)) t n = "
           "states x (c.responding frame T (opening d r T)) t n")
    choice = "(traceChoices P n d (revisedExt P pg c f n) P.initMem 0 i)"
    expect(FINAL + "ExtMeterBaseB", "incidence : ∀ m e s,",
           "states P.x (c.responding frame (fun z => digestAt f z.1 z.2) (signedAt f)) pg n",
           f"hit f := ∃ i, {choice}.mark (d i)",
           f"fee f := ∑ i : Fin n, ENNReal.ofReal ({choice}.rate.fee : ℝ)")
    expect(FINAL + "ExtMeterBound",
           "let AA := fun t => ((V t).project P.x pg [] (fun _ => false)).player "
           "let RR := fun t => rewardExt P pg t (V t) "
           "avg (fair n) (fun t => tables game dd (AA t) n L (RR t)) ≤ "
           "avg (fair n) (Stopped.Reader.posted game AA n L row)")
    expect(DRIVER + "Lists", "def posted (i : I) := ENNReal.ofReal "
           "((sample g (A i) q L w).law.ev (charge g (A i) q L w):ℝ)")
    expect(FINAL + "Schedule", "(L : ℕ) (row : Row) := "
           "(sample g a q L row).law.ev (Stopped.charge g a q L row)")
    expect(DRIVER + "TapePrice",
           "avg μ (fun i => ENNReal.ofReal (f i:ℝ)) = ENNReal.ofReal (μ.ev f:ℝ)")
    expect(FINAL + "Averaged",
           "Strong2754P.quote (Q-2) (postedMasked P (v k i) (fail k) h).game (adv k i) L w",
           "Strong2754P.quote (Q-2) (Wide.Scan2754P.game P (Wide.data h) (v k i)) "
           "(adv k i) (2^40) w + (1-(Wide.Scan2754P.tries P h (v k i).t)^(n k i))")


def reader_inputs():
    def reader(name, *pieces):
        expect(name, *pieces, rev=READER)

    reader("Uniform2752SecurityImages2752",
           "structure RowsPremise",
           "rec_top : ∀ ρ sk y t, (Ut ρ sk).W t y ↔ bt (record (ρ, (sk, y))) t",
           "rec_suffix : ∀ ρ sk y s, (Us ρ sk).W s y ↔ bs (record (ρ, (sk, y))) s",
           "rec_branch : ∀ ρ sk y b, (Ub ρ sk).W b y ↔ bb (record (ρ, (sk, y))) b",
           "rec_owner : ∀ ρ sk y p, (Uo ρ sk).W p y ↔ bo (record (ρ, (sk, y))) p",
           "joint_fst : Prod.fst <$> joint = _root_.Uniform2752.Reuse.Mask.avgKeys",
           "rec_keep : ∀ z ∈ support joint, record z.1 = keep z.2",
           "structure Reader2752", "hDm : _root_.Uniform2752.Reuse.Mask.runDomain2752 a ⊆ Dm",
           "ft : ∀ ρ sk t x,", "fs : ∀ ρ sk s x,", "fb : ∀ ρ sk b x,", "fo : ∀ ρ sk p x,",
           "rows : RowsPremise Dm Ut Us Ub Uo",
           "coin v adv (fun _ _ => 0) Q amount (fun _ => 0)",
           "top : win a Q ≤ ENNReal.ofReal (biasFactor:ℝ) *")
    reader(DRIVER + "Projection", "theorem projects",
           "erun d r T (c.project x t es rel).player n L b = c.track d r T x n L ((t,es),rel) b")
    reader(DRIVER + "Trace", "def tickAsk", "(cached q es).getD (c.fiber es q v (T (z,m)))",
           "prev L ((f a,.read q a :: es),rel) (askHash d r T z m b)",
           "let rest := prev L ((f a,.read q a :: es),rel) b",
           "def tickSign", "prev L ((f a,.issue m a :: es),avail) (askSign d r T m b)")
    reader("Alias29ColumnSync", "def askHash (x : Salt) (m : Message) (c : View) :="
           " (ehqLookup T x m (etouch d m r T c)).2",
           "def askSign (m : Message) (c : View) := (esignLookup T m (etouch d m r T c)).2")
    reader("Uniform2752SecurityImagesRootCost", "theorem security_images2752_rootCostV",
           "380724 ≤ Q → Q - 2 ≤ 2^127 → Reader2752 a Q",
           "(hM1 : 10^6 * (5713/4002 : ℚ) * Reentry.tableCost repairRate ≤ 10375)",
           "(hH1 : 10^6 * largeBill coreHeavy ≤ 71358/100)",
           "Columns.tbounds_of_rootCostV rc) hM1 hH1 hkg")
    reader("Uniform2752ColumnsCellData",
           "(k.val = 0 ∧ 8 ≤ i.val ∧ i.val ≤ 26) ∨ (k.val = 1 ∧ 11 ≤ i.val ∧ i.val ≤ 24)",
           "def RootCostV (k : Fin 3) (i : Fin 28) : Prop := "
           "∀ j : Fin (i.val + 1), j.val < 8 → ∀ r, r ≤ 48 → "
           "Reentry.fee1 (nuLawProd k (i.val + 1) (j.val + 1)) "
           "(Reentry.ZProd k (i.val + 1)) (Reentry.Th (CellCommon.t16Of k) r) ≤ "
           "Load.unitCap k * (CellCommon.scRoot (Event.width k) (i.val + 1) j * "
           "productPage k i 0 (CellCommon.rsRoot j) r)")
    reader("Uniform2752ColumnsTargets",
           "theorem colMean", "tgt33 hT)) ≤ 29625/10^6",
           "theorem colFee", "tgt33 hT)) + (30980811/151000000000000 : ℚ) ≤ 9625/10^6",
           "theorem colDiag", "tgt33 hT)) ≤ 704628/10^8")
    reader("Uniform2752Security2752",
           "witnessed_point2752_36cStoreUAV _ _ coin v adv (fun _ _ => 0) Q amount (fun _ => 0)",
           "(a := 20000) (dd := 1150) (by norm_num) le_rfl ?hm ?hr ?hh (704628/10^8) colDiag",
           "case top => exact top.trans le_add_self")
    chosen = {(0, i) for i in range(8, 27)} | {(1, i) for i in range(11, 25)}
    cases = sum(min(i + 1, 8) * 49 for _, i in chosen)
    assert len(chosen) == 33 and cases == 12936
    print("root comparison inputs", len(chosen), "index cases", cases)


def call_room():
    prefix = 34 * 13 + 5 + 412 * (41 + 21 * 42) + 1
    issue = prefix + 2 * 512 * 21 * 53 + 992 * 22 * 42 + 780143
    assert (prefix, issue, B) == (380724, 3217187, 3115008)
    # The slack is increasing in signs, including at the smallest live Q.
    assert prefix - 2 - PADDING == 380718
    assert issue - B - 1 == 102178
    for signs in (0, 1, 2, LIFETIME - 1, LIFETIME):
        for other in (0, 1, 2**127 + 2 - prefix - signs * issue):
            q = other + prefix + signs * issue - 2
            assert signs <= min(q, LIFETIME)
            assert q - PADDING - other - signs * (B + 1) == 380718 + 102178 * signs
    print("minimum key and successful sign counts", prefix, issue, "pre-sign asks", B)


def ceilings():
    # Keep the unscaled high price and the scaled regular reserve distinct.
    text = source("docs/reduction/Uniform2754WorkerThreeColumns.md")
    row, = re.findall(r"^\| 33 \| d = 2 \| (.*) \|$", text, flags=re.M)
    mean, regular, diag = (Q(x) for x in row.split(" | "))
    assert mean - 9712 <= Q("28079.497")
    assert regular - 9712 <= Q("9624.192")
    assert diag <= Q("7034.284")
    bare, = re.findall(r"^\| 51 scalar and 33 Product \| (.*) \|$", text, flags=re.M)
    _, fee, _ = map(Q, bare.split(" | "))
    reserve = Q(30980811 * 10**6, 151000000000000)
    assert fee + reserve <= Q("9624.192")
    a, dd, repair = 20000, 1150, 10375
    assert a + dd == 21150 and dd <= 1150
    assert repair + 29625 == 40000 and repair + 9625 == a
    assert repair + Q("28079.497") == Q("38454.497") < 40000
    assert repair + Q("9624.192") == Q("19999.192") < a
    assert Q("7034.284") < Q(36, 100)*19573 == Q("7046.28")
    ratio = Q(5713, 4002)
    extra = 92 + Q(2, 10**10)
    cap = dd / ratio - extra
    assert cap == Q(702879999999803, 985000000000)
    assert ratio * (Q("713.58") + extra) < dd
    print("sufficient repair", repair, "exact unscaled high cap", cap)


def loss():
    # The lower bound decreases in epsilon and q. Check the joint maximum.
    epsilon = Q(1, 2**160)
    delta = Q(1, 2**1500) + B * LIFETIME * F * epsilon
    assert C0 * F <= Q(1, 2**60)
    assert 4*epsilon + delta/F < Q(1, 2**97) < Q(1, 2**81) < 1 - 1/BETA
    assert PADDING*(1-epsilon) - 3 - delta/F > 1/BETA
    n = 2**127 - PADDING
    assert 6*n*F < 3
    assert F + BETA * (delta + 6*n*F**2) < BETA * PADDING*F*(1-epsilon)
    # The same numerical relaxation cannot certify the bound with three reads.
    assert 3*F < F/BETA + 6*(2**127-3)*F**2
    print("gap and additive remainder", 0, 0)


def image_inputs():
    """Compare local sources behind the three program definitions at the paper pins."""
    pins = (
        "99cd7236450b45383ed40e8c3a66927019e899d1",
        "a37ff80d8f24f108da3adcf070232593c1848c4c",
        "f2c0aeecd0f58e1d8caff2b62ada0c9edb72fad1",
        "a5260b9df4abb06ec4d0acdbef39b85aed0f19d2",
        "42def88dbea789555e75762afc764b43ecb60fc9",
        "27432a7b26b9420f273042dc172511eec85b27ba",
        "dd5e4e6dd346a347fd1b0731a590d00ce3f376f3",
        "804ba7fb940f52f4990ee3dd9a1c668be421363f",
        READER,
    )

    def git(*args):
        return subprocess.check_output(["git", *args], cwd=ROOT, text=True).splitlines()

    files = set(git("ls-tree", "-r", "--name-only", PIN, "src"))
    pending, found, external = ["Images2752"], set(), set()
    with subprocess.Popen(["git", "cat-file", "--batch"], cwd=ROOT,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        while pending:
            path = "src/" + pending.pop().replace(".", "/") + ".lean"
            if path in found:
                continue
            if path not in files:
                external.add(path)
                continue
            found.add(path)
            proc.stdin.write(f"{PIN}:{path}\n".encode())
            proc.stdin.flush()
            _, kind, size = proc.stdout.readline().split()
            assert kind == b"blob"
            text = proc.stdout.read(int(size)).decode()
            assert proc.stdout.read(1) == b"\n"
            for line in re.findall(r"^(?:public[ \t]+)?import[ \t]+(.+)$", text, re.M):
                names = line.split("--")[0].split()
                assert all(re.fullmatch(r"[\w.]+", name) for name in names), line
                pending.extend(names)
        proc.stdin.close()
        assert proc.wait() == 0
    assert {f"src/{name}Image2752.lean" for name in ("Keygen", "Sign", "Verifier")} <= found
    for rev in pins:
        changed = set(git("diff", "--no-renames", "--name-only", PIN, rev, "--", "src"))
        assert not changed & (found | external), (rev, sorted(changed & (found | external)))
    print("unchanged local image sources", len(found), "comparison pins", len(pins))



def valid(k, fee, hit):
    c = Q(2**59 + 131, 131 * 2**179)
    assert 0 <= fee <= k*F and 0 <= hit <= 1
    assert fee + hit <= k*F + 1 - (1 - (c-F))**k


def rate_rows():
    expect("Alt131", "def A : Nat := 131", "def c : ℚ := (2^59 + A : Nat) / (A * 2^179 : Nat)")
    expect("Uniform2754Menu", "def m : ℚ := (((2^64 + 130) / 131 : ℕ) : ℚ) / 2^185")
    expect(DRIVER + "Probe", "def ceiling : ℚ := m / (1 - 24*m)")
    expect("Alias29JointWord", "K_HIT_144 : Nat := 128070")
    name = FINAL + "ExtMeterRates"
    expect(name, "r.fee + r.hit ≤ r.k * floorQ + (1 - decayC ^ r.k)",
           "def rateC : ℚ := 1 / (131 * 2^121) + 1 / 2^185",
           "def rateV : ℚ := 1 / (135 * 2^121) + 1 / 2^185",
           "def rateM : ℚ := 2 * rateC", "def rateP0 : ℚ := 1 / (131 * 2^121 - 33 : ℚ)",
           "K_HIT_144 : ℚ) / 2^144",
           "def ratePk3 : ℚ := (1 + 1 / 2^129) / ((2^128 / 5 : ℕ) : ℚ)")
    m = Q((2**64+130)//131, 2**185)
    v = Q((2**64+134)//135, 2**185)
    rc = Q(1, 131*2**121) + Q(1, 2**185)
    rv = Q(1, 135*2**121) + Q(1, 2**185)
    start = Q(1, 131*2**121 - 33)
    gamma = m/(1-24*m)
    middle = gamma * (1+Q(1, 2**60))
    pk = (1 + F/2)/(S//5)
    offer = Q(128070, 2**144)
    vals = {"0": Q(0), "Uniform2754.Menu.m": m, "rateC": rc, "rateV": rv,
            "Uniform2754.Menu.Transport.Probe.ceiling": gamma, "floorQ": F,
            "rateOffer2752": offer, "rateP0": start, "rateM": 2*rc, "ratePk3": pk}
    vals.update({"2 * Uniform2754.Menu.m": 2*m, "2 * rateM": 4*rc})
    rows = re.findall(r"^  \| (\d+) +=> ⟨(\d+), (.*?), (.*?)⟩$", source(name), flags=re.M)
    assert [int(r[0]) for r in rows] == list(range(14))
    rates = [(int(k), vals[g], vals[h]) for _, k, g, h in rows]
    assert rates == [(1, 0, 0), (1, gamma, m), (1, m, m), (1, 0, 2*m),
                     (1, 0, 2*rc), (1, 0, offer), (1, F, 0), (1, F, rv),
                     (1, rv, rc), (1, rc, rc), (1, start, rc), (0, 0, 0),
                     (2, 0, 4*rc), (3, 0, pk)]
    assert m <= rc and v <= rv and (1+C0*F)*gamma <= middle
    assert -(-(S*S)//(S//5)) == 5*S+6
    assert 5*F+6*F*F <= pk
    assert 128070 == 2**24 // 131
    # The two exceptional orders use five further units per action.
    n = 2**127
    assert Q(n-1, 2)*(4*m+3*(5*F+6*F**2)) < 5
    for k, g, h in [*rates, (1, middle, m)]:
        valid(k, g, h)
        valid(k, 0, h)
    print("rates checked", len(rates), "plus increased middle fee, with and without live inputs")


def packet_indices():
    # Carry all four mixed-radix digits. The 992 true leaves use a 1024 stride.
    cases = 0
    for a, b, c, d in product((0, 1, 255, 256, 511), range(992),
                              (0, 1, 255, 256, 511), (0, 1, 255, 256, 411)):
        p = a + 512 * (b + 1024 * (c + 512 * d))
        assert (p % 512, (p >> 9) % 1024, (p >> 19) % 512, p >> 28) == (a, b, c, d)
        assert (p << 8 | 231) >> 8 == p
        for l, dist, leaf, width, pos in zip(range(4), (9, 19, 28, 37),
                                              (a, b, c, d), (512, 1024, 512, 512),
                                              (p, p >> 9, p >> 19, p >> 28)):
            head = 4 + 256*l + 4096*leaf
            parent = p >> dist
            assert (head % 256, (head >> 8) % 16, head >> 12) == (4, l, leaf)
            assert leaf + width*parent == pos
        for hi in range(4):
            extended = 4 + 4096*a + (hi << 48)
            assert (extended >> 12) % 512 + 512*(p >> 9) == p
        cases += 1
    print("addresses sampled", cases, "at all four levels")



def ticket_examples():
    # Keep both option bits, including the absent versus present all-zero cases.
    bits = 8*2752
    count = 0
    for sig, ticket in product((None, 0, 1, 2**(bits-1), 2**bits-1),
                               (None, (0, 0), (1, 1), (2**92-1, 2**256-1))):
        x, y = ticket or (0, 0)
        prefix = (sig or 0) + ((sig is not None) << bits)
        packed = prefix + ((x + (y << 92) + ((ticket is not None) << 348)) << (bits+1))
        assert packed < 2**(8*2796-2)
        top = packed >> (bits+1)
        recovered = ((top % 2**92, (top >> 92) % 2**256) if top >> 348 & 1 else None)
        assert (recovered, packed % 2**bits if packed >> bits & 1 else None) == (ticket, sig)
        count += 1
    print("full-width internal ticket encodings", count)


def run_toy(commands, tape, pad, ticket, issued):
    """Use two toy silent steps per sign. The shared address is always cached normally."""
    events = []
    digest = []
    moves = []
    previous = 0
    entries = 0
    paid = 0
    hit = False
    for op in "*"*pad + commands.replace("s", "**s"):
        at = len(events)
        if at == len(tape) or op == ".":
            break
        past = events[pad:]
        if op == "s":
            digest.append(("sign", ticket))
            events.append(("issue", ticket, issued))
            previous = int(issued is not None)
            continue
        if op == "v":
            # A verifier continuation can choose a repeat.
            op = ("f", "*")[previous]
        if op == "a":
            op = ("x", "u")[previous]
        query = J if op == "*" else op
        if op == "f":
            digest.append(("frame", ticket))
        cached = next((w for tag, j, w in reversed(events) if tag == "read" and j == query), None)
        if query == J:
            paid += 1
        if cached is not None:
            value = cached
        elif query == J:
            value = 1
        elif op == "f":
            value = int(ticket is not None)
        elif op == "x":
            value = tape[at]
            moves.append((len(past), query))
            hit |= value == 0
        else:
            assert op == "u"
            entries += 1
            opened = any(tag == "issue" and t is not None for tag, t, _ in past)
            value = 0 if opened else tape[at]
            hit |= not opened
        events.append(("read", query, value))
        if at >= pad:
            previous = value
    assert entries <= 1
    assert events[:pad] == [("read", J, 1)]*pad
    return (events[pad:], digest, moves, hit), paid


def replay_toy(cmds, tape, result, paid):
    """Recover the fee, union and original asks from the terminal suffix log."""
    events, _, _, hit = result
    assert len(events) == min(len(tape), len(cmds.split(".")[0].replace("s", "**s")))
    # '+' denotes a pre-sign insertion, '*' an original ask at the very same address.
    constructors = cmds.split(".")[0].replace("s", "++s")[:len(events)]
    charged = 0
    original = 0
    opened = False
    seen = set()
    marks = []
    previous = 0
    for i, (op, (tag, j, answer)) in enumerate(zip(constructors, events, strict=True)):
        if op == "s":
            assert tag == "issue"
            opened |= j is not None
            previous = int(answer is not None)
            continue
        assert tag == "read"
        if j == J:
            charged += 1
            original += op != "+"
        if op == "+":
            assert j == J
        elif op == "v":
            assert j == (J if previous else "f")
        if j not in seen:
            if j == "x":
                marks.append(tape[i] == 0)
            if j == "u":
                marks.append(not opened)
            seen.add(j)
        previous = answer
    assert charged == paid - PADDING
    assert original == charged - constructors.count("+")
    assert original >= constructors.count("*")
    assert any(marks) == hit
    for signal in (False, True):
        # Work in units of f. A mark and signal together pay one indicator.
        readout = paid + S * int(signal or hit)
        assert readout == PADDING + charged + S * min(1, int(signal) + sum(marks))
    return (original > 0, "+" in constructors, hit)


def shared_address():
    count = 0
    covered = set()
    outcomes = set()
    for seq in product("*fxusav.", repeat=3):
        cmds = "".join(seq)
        for suffix in product((0, 1), repeat=5):
            for ticket, sig in ((None, None), (0, None), (1, 0)):
                before, g = run_toy(cmds, suffix, 0, ticket, sig)
                after, h = run_toy(cmds, (1, 0, 1, 0)+suffix, PADDING, ticket, sig)
                assert before == after and h == g + PADDING
                outcomes.add(replay_toy(cmds, suffix, after, h))
                if cmds == "fff":
                    assert len(after[1]) == 3
                if cmds == "sus" and ticket is not None:
                    assert after[0][3] == ("read", "u", 0)
                covered.add(len(after[0]))
                count += 1
    assert covered == set(range(6))
    assert outcomes == set(product((False, True), repeat=3))
    print("suffix histories compared, including cache hits and early stops", count)


def linked_slots():
    # A,B feed one double terminal C. D feeds F, then G. H feeds I.
    # H,I give another independent claim after the first two have spent slots.
    links = {"A": "C", "B": "C", "D": "F", "F": "G", "H": "I"}
    need = {"C": 1, "G": 2, "I": 1}
    count = 0
    costs = set()
    for order in permutations("ABCDFGHI"):
        for fixed in ("", "A", "F"):
            reserve, saved, spent = 0, 0, 0
            seen, reached = set(), {}
            for packet in (*order, *reversed(order)):
                k = 1
                if packet not in seen and packet != fixed:
                    if packet in links:
                        k = 0
                        saved += 1
                        nxt = links[packet]
                        # F can be a first read without D. It still saves a slot.
                        r = 1 + reached.get(packet, 0)
                        reached[nxt] = max(reached.get(nxt, 0), r)
                    elif reached.get(packet, 0) == need[packet]:
                        assert reserve >= need[packet]
                        spent += need[packet]
                        k += need[packet]
                assert k <= reserve + 1
                reserve += 1-k
                assert reserve == saved-spent
                seen.add(packet)
            costs.add(spent)
            count += 1
    assert costs == set(range(5))
    print("linked histories with distinct orders, fixed cells and repeats", count)


if __name__ == "__main__":
    interfaces()
    bridges()
    reader_inputs()
    image_inputs()
    call_room()
    rate_rows()
    packet_indices()
    ticket_examples()
    shared_address()
    linked_slots()
    loss()
    ceilings()
    print("pinned files checked", source.cache_info().currsize)
