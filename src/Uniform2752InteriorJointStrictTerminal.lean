import Uniform2752InteriorParamGuard
import Uniform2752InteriorJointEnds

/-!
Computable strict-guard count table (`13 × 5`) and terminal vector evaluator,
certified equal to `History.strictTotal` and `Bands.Dated.terminalVec`.
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.StrictTerminal
open Finset Contacts Contacts.Masks Contacts.GuardMask PhysicalRanks
open Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

/-! ### Computable 16-slot mask counter and strict recurrence -/

def stepN (x : Nat) (b : Bool) : Nat := (2 * x + b.toNat) % 2049

def dist6N : List Nat := [512, 513, 1024, 1025, 1536, 1537]

def maskRaw (dx : Nat) (ua va : Bool) (aa ab ac : Nat)
    (ub vb : Bool) (ba bb bc : Nat) : Nat :=
  let a_mid := stepN dx ua
  let a_opp := stepN dx (!ua)
  let a_leaf := stepN a_mid va
  let a_sib := stepN a_mid (!va)
  let b_mid := stepN 0 ub
  let b_opp := stepN 0 (!ub)
  let b_leaf := stepN b_mid vb
  let b_sib := stepN b_mid (!vb)
  let s0 := (a_leaf == b_sib) || ((a_sib == b_sib) && decide (bb ≤ ab))
  let s1 := ((a_leaf == b_leaf) && decide (bc ≤ ac)) ||
            ((a_sib == b_leaf) && (ab == 13) && (bc == 0))
  let gr := (a_mid == b_opp) || ((a_opp == b_opp) && decide (ba ≤ aa))
  let al0 := stepN a_mid false
  let al1 := stepN a_mid true
  let bo0 := stepN b_opp false
  let bo1 := stepN b_opp true
  let s2 := gr || (bo0 == al0) || (bo0 == al1)
  let s3 := gr || (bo1 == al0) || (bo1 == al1)
  GuardMask.bits s0 s1 s2 s3

theorem maskRaw_lt (dx : Nat) (ua va : Bool) (aa ab ac : Nat)
    (ub vb : Bool) (ba bb bc : Nat) :
    maskRaw dx ua va aa ab ac ub vb ba bb bc < 16 :=
  GuardMask.bits_lt _ _ _ _

structure Quad where
  x0 : Nat
  x1 : Nat
  x2 : Nat
  x3 : Nat
deriving DecidableEq

def Quad.zero : Quad := ⟨0, 0, 0, 0⟩

def Quad.get (q : Quad) : Nat → Nat
  | 0 => q.x0
  | 1 => q.x1
  | 2 => q.x2
  | 3 => q.x3
  | _ => 0

def Quad.add (q : Quad) (i w : Nat) : Quad :=
  match i with
  | 0 => ⟨q.x0 + w, q.x1, q.x2, q.x3⟩
  | 1 => ⟨q.x0, q.x1 + w, q.x2, q.x3⟩
  | 2 => ⟨q.x0, q.x1, q.x2 + w, q.x3⟩
  | 3 => ⟨q.x0, q.x1, q.x2, q.x3 + w⟩
  | _ => q

private theorem quad_add_get (q : Quad) (i w j : Nat) (hi : i < 4) (hj : j < 4) :
    (q.add i w).get j = q.get j + (if i = j then w else 0) := by
  interval_cases i <;> interval_cases j <;> simp [Quad.add, Quad.get]

structure Vec16 where
  q0 : Quad
  q1 : Quad
  q2 : Quad
  q3 : Quad
deriving DecidableEq

def Vec16.zero : Vec16 := ⟨Quad.zero, Quad.zero, Quad.zero, Quad.zero⟩

def Vec16.get (v : Vec16) (z : Nat) : Nat :=
  match z / 4 with
  | 0 => v.q0.get (z % 4)
  | 1 => v.q1.get (z % 4)
  | 2 => v.q2.get (z % 4)
  | 3 => v.q3.get (z % 4)
  | _ => 0

def Vec16.add (v : Vec16) (m w : Nat) : Vec16 :=
  match m / 4 with
  | 0 => ⟨v.q0.add (m % 4) w, v.q1, v.q2, v.q3⟩
  | 1 => ⟨v.q0, v.q1.add (m % 4) w, v.q2, v.q3⟩
  | 2 => ⟨v.q0, v.q1, v.q2.add (m % 4) w, v.q3⟩
  | 3 => ⟨v.q0, v.q1, v.q2, v.q3.add (m % 4) w⟩
  | _ => v

theorem vec16_zero_get (z : Nat) : Vec16.zero.get z = 0 := by
  unfold Vec16.get Vec16.zero
  cases z / 4 with
  | zero => cases z % 4 with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
  | succ a => cases a with
    | zero => cases z % 4 with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
    | succ a => cases a with
      | zero => cases z % 4 with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
      | succ a => cases a with
        | zero => cases z % 4 with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k <;> rfl
        | succ _ => rfl

theorem vec16_get_ge16 (v : Vec16) {z : Nat} (hz : 16 ≤ z) : v.get z = 0 := by
  have hd : 4 ≤ z / 4 := by omega
  unfold Vec16.get
  rcases hq : z / 4 with _ | a
  · omega
  rcases a with _ | a
  · omega
  rcases a with _ | a
  · omega
  rcases a with _ | a
  · omega
  rfl

theorem vec16_add_get (v : Vec16) (m w z : Nat) (hm : m < 16) :
    (v.add m w).get z = v.get z + (if m = z then w else 0) := by
  by_cases hz : z < 16
  · have hm4 : m / 4 < 4 := by omega
    have hz4 : z / 4 < 4 := by omega
    have hmr : m % 4 < 4 := by omega
    have hzr : z % 4 < 4 := by omega
    have heq : (m % 4 = z % 4 ∧ m / 4 = z / 4) ↔ m = z := by omega
    unfold Vec16.add Vec16.get
    rcases h1 : m / 4 with _ | _ | _ | _ | _ <;> try omega
    all_goals
      rcases h2 : z / 4 with _ | _ | _ | _ | _ <;> try omega
      all_goals
        simp only [quad_add_get _ _ _ _ hmr hzr]
        by_cases hmz : m = z
        · have hr : m % 4 = z % 4 := by omega
          have hd : m / 4 = z / 4 := by omega
          rw [h1, h2] at hd
          try contradiction
          simp [hr, hmz]
        · by_cases hr : m % 4 = z % 4
          · have hd : m / 4 ≠ z / 4 := fun hd => hmz (heq.mp ⟨hr, hd⟩)
            rw [h1, h2] at hd
            try contradiction
            simp [hmz]
          · simp [hr, hmz]
  · have hne : m ≠ z := by omega
    rw [if_neg hne, Nat.add_zero, vec16_get_ge16 _ (by omega), vec16_get_ge16 _ (by omega)]

def addGeom (dx : Nat) (ua va ub vb : Bool) (ba bb bc : Nat) (acc : Vec16) : Vec16 :=
  let a_mid := stepN dx ua
  let a_opp := stepN dx (!ua)
  let a_leaf := stepN a_mid va
  let a_sib := stepN a_mid (!va)
  let b_mid := stepN 0 ub
  let b_opp := stepN 0 (!ub)
  let b_leaf := stepN b_mid vb
  let b_sib := stepN b_mid (!vb)
  let wdep := (a_opp == b_opp) || (a_sib == b_sib) ||
              (a_leaf == b_leaf) || (a_sib == b_leaf)
  if !wdep then
    acc.add (maskRaw dx ua va 0 0 0 ub vb ba bb bc) 255
  else
    (List.finRange 165).foldl (fun v i =>
      let w := PhysicalRanks.weight i
      if w == 0 then v
      else v.add (maskRaw dx ua va (PhysicalRanks.first i)
        (PhysicalRanks.second i) (PhysicalRanks.third i) ub vb ba bb bc) w) acc

def addAllUV (dx : Nat) (ub vb : Bool) (ba bb bc : Nat) (acc : Vec16) : Vec16 :=
  let a1 := addGeom dx false false ub vb ba bb bc acc
  let a2 := addGeom dx false true  ub vb ba bb bc a1
  let a3 := addGeom dx true  false ub vb ba bb bc a2
  addGeom dx true true ub vb ba bb bc a3

def centerVec (ub vb : Bool) (k : PhysicalRanks.Key) : Vec16 :=
  addAllUV 0 ub vb (PhysicalRanks.first k) (PhysicalRanks.second k)
    (PhysicalRanks.third k) Vec16.zero

def outerVec (ub vb : Bool) (k : PhysicalRanks.Key) : Vec16 :=
  let ba := PhysicalRanks.first k
  let bb := PhysicalRanks.second k
  let bc := PhysicalRanks.third k
  dist6N.foldl (fun acc dx => addAllUV dx ub vb ba bb bc acc) Vec16.zero

def e0Vec : Vec16 := Vec16.zero.add 0 1

def conv16 (v w : Vec16) : Vec16 :=
  (List.range 16).foldl (fun acc i =>
    let vi := v.get i
    if vi == 0 then acc
    else (List.range 16).foldl (fun acc2 j => acc2.add (i ||| j) (vi * w.get j)) acc)
    Vec16.zero

def finishStep16 (w f : Vec16) : Vec16 :=
  (List.range 16).foldl (fun acc i =>
    let s := ((List.range 16).map fun j =>
      if (i ||| j) == i then 0 else w.get j * f.get (i ||| j)).sum
    acc.add i s) Vec16.zero

def finishAll16 (w : Vec16) : List Vec16 :=
  let f0 := Vec16.zero.add 15 1
  let f1 := finishStep16 w f0
  let f2 := finishStep16 w f1
  let f3 := finishStep16 w f2
  let f4 := finishStep16 w f3
  [f0, f1, f2, f3, f4]

def dot16 (v f : Vec16) : Nat :=
  ((List.range 16).map fun i => v.get i * f.get i).sum

def iterConv (inCnt : Vec16) : Nat → Vec16 → List Vec16
  | 0, _ => []
  | n + 1, cur => cur :: iterConv inCnt n (conv16 cur inCnt)

def targetGrid (ub vb : Bool) (k : PhysicalRanks.Key) : List (List Nat) :=
  let w := PhysicalRanks.weight k
  if w == 0 then List.replicate 13 (List.replicate 5 0)
  else
    let inCnt := centerVec ub vb k
    let outCnt := outerVec ub vb k
    let fs := finishAll16 outCnt
    let cs := iterConv inCnt 13 e0Vec
    cs.map fun cur => fs.map fun f => w * dot16 cur f

def quadGrid (ub vb : Bool) : List (List Nat) :=
  let grids := (List.finRange 165).map (targetGrid ub vb)
  (List.range 13).map fun c =>
    (List.range 5).map fun h =>
      (grids.map fun g => (g.getD c []).getD h 0).sum

def strictTabFF : List (List Nat) := [
  [0, 0, 9278696, 925610119326, 1551845302836804],
  [580, 31784177, 207326732934, 250718822707152, 0],
  [19685158, 82480447125, 104360544313014, 42529752427237488, 0],
  [53847362758, 81956467457651, 50101439246719590, 8138416597188542544, 0],
  [85256133695842, 72552849284990937, 24103520183740321542, 1665996722284837700592, 0],
  [112502818372342150, 62063478407357612867, 11734395841340897401974, 356619242341789939720272, 0],
  [136049155526937685978, 52506401602058722528305, 5784647040322117064398614, 78853943957836707152416368, 0],
  [156547849622369760282958, 44384292739672108791320891, 2882950350712546053633427110, 17877219238048067780702485584, 0],
  [174600106141285606599199042, 37689571988664626642863979097, 1449813055817168431067365692582, 4135251771646922568006313854192, 0],
  [190714186172470302507643462390, 32242711182047215302976139922707, 734463646117652523889548553026774, 972597289220270833844255833495632, 0],
  [205303777892256626467413520857898, 27826148610052087377080049916352385, 374304776005827197681788516085420214, 232001646829586879108387119716667248, 0],
  [218698438949152966334146408709000158, 24236813193529012931436916180809589931, 191700228101082671044605848668209988230, 56018526708483876212821762809845638224, 0],
  [231157686346733851430461592128399474642, 21303180624817809405792998824552140759657, 98585693476571744260377333552713611358022, 13670594268552496690969860472336587754992, 0]
]

def strictTabFT : List (List Nat) := [
  [0, 0, 9278696, 949773113318, 2275483852457064],
  [580, 31784177, 201729417654, 302724337539288, 0],
  [19685158, 82480447125, 105209373180294, 42385206603027000, 0],
  [53847362758, 81956467457651, 50492814175845750, 7050968781497602536, 0],
  [85256133695842, 72552849284990937, 24218063527683655062, 1290716910639736369176, 0],
  [112502818372342150, 62063478407357612867, 11764529152712608610694, 252089473002674709552168, 0],
  [136049155526937685978, 52506401602058722528305, 5792272550183219769581094, 51680137243326193721700120, 0],
  [156547849622369760282958, 44384292739672108791320891, 2884850039145644371668124470, 11008284059519920429578002856, 0],
  [174600106141285606599199042, 37689571988664626642863979097, 1450283607683151179763080648502, 2419365717127297143481374275736, 0],
  [190714186172470302507643462390, 32242711182047215302976139922707, 734580100171104274496714789630694, 545786426610762266008780532154408, 0],
  [205303777892256626467413520857898, 27826148610052087377080049916352385, 374333645217274256616000289992285894, 125873905021111273232546027075106840, 0],
  [218698438949152966334146408709000158, 24236813193529012931436916180809589931, 191707406976270882289014532654752992790, 29582278347077100574627053785785271976, 0],
  [231157686346733851430461592128399474642, 21303180624817809405792998824552140759657, 98587485536044141140601139032605006384342, 7065593357212064672406197335007203097496, 0]
]

def strictTab : List (List Nat) := [
  [0, 0, 37114784, 3750766465288, 7654658310587736],
  [2320, 127136708, 818112301176, 1106886320492880, 0],
  [78740632, 329921788500, 419139834986616, 169829918060528976, 0],
  [215389451032, 327825869830604, 201188506845130680, 30378770757372290160, 0],
  [341024534783368, 290211397139963748, 96643167422847953208, 5913427265849148139536, 0],
  [450011273489368600, 248253913629430451468, 46997849988107012025336, 1217417430688929298544880, 0],
  [544196622107750743912, 210025606408234890113220, 23153839181010673667959416, 261068162402325801748232976, 0],
  [626191398489479041131832, 177537170958688435165283564, 11535600779716380850603103160, 57771006595135976420560976880, 0],
  [698400424565142426396796168, 150758287954658506571455916388, 5800193327000639221660892682168, 13109234977548439422975376259856, 0],
  [762856744689881210030573849560, 128970844728188861211904559690828, 2938087492577513596772526685314936, 3036767431662066199706072731300080, 0],
  [821215111569026505869654083431592, 111304594440208349508320199665409540, 1497276842446202908595577612155412216, 715751103701396304681866293583548176, 0],
  [874793755796611865336585634836000632, 96947252774116051725747664723238359724, 766815270154707106667240762645925962040, 171201610111121953574897633191261820400, 0],
  [924630745386935405721846368513597898568, 85212722499271237623171995298208563038628, 394346358025231770801956945170637235484728, 41472375251529122726752115614687581704976, 0]
]

theorem quadGrid_ff : quadGrid false false = strictTabFF := by decide +kernel
theorem quadGrid_ft : quadGrid false true  = strictTabFT := by decide +kernel
theorem quadGrid_tf : quadGrid true  false = strictTabFT := by decide +kernel
theorem quadGrid_tt : quadGrid true  true  = strictTabFF := by decide +kernel

theorem strictTab_sum :
    ((List.range 13).map fun c => (List.range 5).map fun h =>
      ((strictTabFF.getD c []).getD h 0) + ((strictTabFT.getD c []).getD h 0) +
      ((strictTabFT.getD c []).getD h 0) + ((strictTabFF.getD c []).getD h 0)) =
    strictTab := by decide +kernel

/-! ### Computable terminal vector evaluator -/

def guardMult : Nat → Nat
  | 0 => 1020 ^ 4 * 24 * 2048 ^ 4
  | 1 => 1020 ^ 3 * 24 * 2048 ^ 3
  | 2 => 1020 ^ 2 * 12 * 2048 ^ 2
  | 3 => 1020 * 4 * 2048
  | _ => 1

def guardNum (g c : Nat) : Nat :=
  (((List.range 5).map fun h =>
    ((strictTab.getD c []).getD h 0) * g ^ h * guardMult h).sum) * 2 ^ 200

def guardDen (c : Nat) : Nat :=
  1020 ^ (c + 5) * 24 * 2048 ^ 4 * 16 ^ (c - 4)

def fastDigit (g h : Nat) : Nat :=
  (((List.range 13).filter fun c => decide (min c 4 = h)).map fun c =>
    let num := guardNum g c
    let den := guardDen c
    (num + den - 1) / den).foldl max 0

def fastTerminalVec (g : Nat) : Uniform2752InteriorBandValue.Vec :=
  (List.range 5).map fun h => (fastDigit g h, 0)

/-! ### Soundness against `History.strictTotal` and `Bands.Dated.terminalVec` -/

section Proofs
open scoped Classical

private theorem step_val (x : Site) (b : Bool) :
    (Short2755.Primary.RootGame.Alias29.step x b).val = stepN x.val b := rfl

private theorem site_eq_iff (x y : Site) : x = y ↔ x.val = y.val :=
  ⟨congrArg Fin.val, Fin.ext⟩

private theorem bool_eq_decide {b : Bool} {P : Prop} [Decidable P]
    (h : b = true ↔ P) : b = decide P := by
  by_cases hb : b = true <;> simp_all

theorem maskRaw_eq_mask (dx : Site) (x t : Column) :
    maskRaw dx.val x.1 x.2.1
      (PhysicalRanks.first x.2.2.1) (PhysicalRanks.second x.2.2.1) (PhysicalRanks.third x.2.2.1)
      t.1 t.2.1
      (PhysicalRanks.first t.2.2.1) (PhysicalRanks.second t.2.2.1) (PhysicalRanks.third t.2.2.1) =
    GuardMask.mask (PhysicalRanks.realize dx x) (PhysicalRanks.realize 0 t) := by
  unfold maskRaw GuardMask.mask
  dsimp only []
  have h0 : (0 : Site).val = 0 := rfl
  have e0 : ((stepN (stepN dx.val x.1) x.2.1 == stepN (stepN 0 t.1) (!t.2.1)) ||
      ((stepN (stepN dx.val x.1) (!x.2.1) == stepN (stepN 0 t.1) (!t.2.1)) &&
        decide (PhysicalRanks.second t.2.2.1 ≤ PhysicalRanks.second x.2.2.1))) =
      decide (supplies (PhysicalRanks.realize dx x) (PhysicalRanks.realize 0 t) 0) := by
    apply bool_eq_decide
    simp only [supplies, show (0 : Fin 4) = 0 from rfl, ite_true, GuardS,
      End.leaf, End.sib, End.mid, PhysicalRanks.realize, PhysicalRanks.word,
      Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      site_eq_iff, step_val, h0]
    tauto
  have e1 : (((stepN (stepN dx.val x.1) x.2.1 == stepN (stepN 0 t.1) t.2.1) &&
        decide (PhysicalRanks.third t.2.2.1 ≤ PhysicalRanks.third x.2.2.1)) ||
      ((stepN (stepN dx.val x.1) (!x.2.1) == stepN (stepN 0 t.1) t.2.1) &&
        (PhysicalRanks.second x.2.2.1 == 13) && (PhysicalRanks.third t.2.2.1 == 0))) =
      decide (supplies (PhysicalRanks.realize dx x) (PhysicalRanks.realize 0 t) 1) := by
    apply bool_eq_decide
    simp only [supplies, show (1 : Fin 4) ≠ 0 by decide, show (1 : Fin 4) = 1 from rfl,
      ite_false, ite_true, GuardT, End.leaf, End.sib, End.mid,
      PhysicalRanks.realize, PhysicalRanks.word,
      Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      site_eq_iff, step_val, h0]
    tauto
  have e2 : (((stepN dx.val x.1 == stepN 0 (!t.1)) ||
        ((stepN dx.val (!x.1) == stepN 0 (!t.1)) &&
          decide (PhysicalRanks.first t.2.2.1 ≤ PhysicalRanks.first x.2.2.1))) ||
      (stepN (stepN 0 (!t.1)) false == stepN (stepN dx.val x.1) false) ||
      (stepN (stepN 0 (!t.1)) false == stepN (stepN dx.val x.1) true)) =
      decide (supplies (PhysicalRanks.realize dx x) (PhysicalRanks.realize 0 t) 2) := by
    apply bool_eq_decide
    simp only [supplies, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
      show decide ((2 : Fin 4) = 3) = false by decide,
      ite_false, GuardR, GuardX, Contacts.Pair, End.mid, End.opp,
      PhysicalRanks.realize, PhysicalRanks.word,
      Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      site_eq_iff, step_val, h0]
    tauto
  have e3 : (((stepN dx.val x.1 == stepN 0 (!t.1)) ||
        ((stepN dx.val (!x.1) == stepN 0 (!t.1)) &&
          decide (PhysicalRanks.first t.2.2.1 ≤ PhysicalRanks.first x.2.2.1))) ||
      (stepN (stepN 0 (!t.1)) true == stepN (stepN dx.val x.1) false) ||
      (stepN (stepN 0 (!t.1)) true == stepN (stepN dx.val x.1) true)) =
      decide (supplies (PhysicalRanks.realize dx x) (PhysicalRanks.realize 0 t) 3) := by
    apply bool_eq_decide
    simp only [supplies, show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
      show decide ((3 : Fin 4) = 3) = true by decide,
      ite_false, GuardR, GuardX, Contacts.Pair, End.mid, End.opp,
      PhysicalRanks.realize, PhysicalRanks.word,
      Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      site_eq_iff, step_val, h0]
    tauto
  rw [e0, e1, e2, e3]

private theorem sum_range_eq_list (g : ℕ → ℕ) :
    ∀ n, (∑ i ∈ Finset.range n, g i) = ((List.range n).map g).sum
  | 0 => rfl
  | n + 1 => by
      rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
        sum_range_eq_list g n]
      simp

private theorem sum_column_eq (f : Bool → Bool → PhysicalRanks.Key → ℕ) :
    (∑ a : Column, f a.1 a.2.1 a.2.2.1) =
      ∑ u : Bool, ∑ v : Bool, ((List.finRange 165).map fun k =>
        PhysicalRanks.weight k * f u v k).sum := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Fintype.sum_sigma, ← PhysicalRanks.sumTotal]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Finset.sum_const]

private theorem foldl_add_keys :
    ∀ (ks : List PhysicalRanks.Key) (acc : Vec16) (mOf : PhysicalRanks.Key → Nat)
      (hm : ∀ k ∈ ks, mOf k < 16) (z : Nat),
      (ks.foldl (fun v i =>
        let w := PhysicalRanks.weight i
        if w == 0 then v else v.add (mOf i) w) acc).get z =
      acc.get z + (ks.map fun i =>
        if mOf i = z then PhysicalRanks.weight i else 0).sum
  | [], acc, _, _, z => by simp
  | k :: ks, acc, mOf, hm, z => by
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [foldl_add_keys ks _ mOf (fun j hj => hm j (List.mem_cons_of_mem _ hj)) z]
      by_cases hw : PhysicalRanks.weight k = 0
      · simp [hw]
      · have hne : (PhysicalRanks.weight k == 0) = false := beq_false_of_ne hw
        rw [hne]
        dsimp only []
        rw [vec16_add_get acc (mOf k) (PhysicalRanks.weight k) z
          (hm k (List.mem_cons_self ..))]
        omega

private theorem sum_ite_const (P : Prop) [Decidable P] :
    ∀ (ks : List PhysicalRanks.Key),
      (ks.map fun i => if P then PhysicalRanks.weight i else 0).sum =
      if P then (ks.map PhysicalRanks.weight).sum else 0
  | [] => by split <;> rfl
  | k :: ks => by
      simp only [List.map_cons, List.sum_cons, sum_ite_const P ks]
      split <;> simp

private theorem addGeom_get (dx : Nat) (ua va ub vb : Bool) (ba bb bc : Nat)
    (acc : Vec16) (z : Nat) :
    (addGeom dx ua va ub vb ba bb bc acc).get z =
      acc.get z + ((List.finRange 165).map fun i =>
        if maskRaw dx ua va (PhysicalRanks.first i) (PhysicalRanks.second i)
            (PhysicalRanks.third i) ub vb ba bb bc = z then
          PhysicalRanks.weight i
        else 0).sum := by
  unfold addGeom
  dsimp only []
  set a_mid := stepN dx ua
  set a_opp := stepN dx (!ua)
  set a_leaf := stepN a_mid va
  set a_sib := stepN a_mid (!va)
  set b_mid := stepN 0 ub
  set b_opp := stepN 0 (!ub)
  set b_leaf := stepN b_mid vb
  set b_sib := stepN b_mid (!vb)
  set wdep := (a_opp == b_opp) || (a_sib == b_sib) ||
              (a_leaf == b_leaf) || (a_sib == b_leaf)
  cases hw : wdep with
  | false =>
      simp only [Bool.not_false, ↓reduceIte]
      rw [vec16_add_get acc _ 255 z (maskRaw_lt _ _ _ _ _ _ _ _ _ _ _)]
      have hconst : ∀ i : PhysicalRanks.Key,
          maskRaw dx ua va (PhysicalRanks.first i) (PhysicalRanks.second i)
            (PhysicalRanks.third i) ub vb ba bb bc =
          maskRaw dx ua va 0 0 0 ub vb ba bb bc := by
        intro i
        have h4s : (a_opp == b_opp) = false ∧ (a_sib == b_sib) = false ∧
            (a_leaf == b_leaf) = false ∧ (a_sib == b_leaf) = false := by
          dsimp only [wdep] at hw
          cases (a_opp == b_opp) <;> cases (a_sib == b_sib) <;>
            cases (a_leaf == b_leaf) <;> cases (a_sib == b_leaf) <;> simp_all
        rcases h4s with ⟨h1, h2, h3, h4⟩
        unfold maskRaw
        change GuardMask.bits
          ((a_leaf == b_sib) || ((a_sib == b_sib) && _))
          (((a_leaf == b_leaf) && _) || (((a_sib == b_leaf) && _) && _))
          (((a_mid == b_opp) || ((a_opp == b_opp) && _)) || _ || _)
          (((a_mid == b_opp) || ((a_opp == b_opp) && _)) || _ || _) = _
        rw [h1, h2, h3, h4]
        rfl
      simp_rw [hconst]
      rw [sum_ite_const, show ((List.finRange 165).map PhysicalRanks.weight).sum = 255
        from PhysicalRanks.size]
  | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact foldl_add_keys (List.finRange 165) acc _
        (fun _ _ => maskRaw_lt _ _ _ _ _ _ _ _ _ _ _) z

private theorem addAllUV_get (dx : Site) (t : Column) (acc : Vec16) (z : Nat) :
    (addAllUV dx.val t.1 t.2.1 (PhysicalRanks.first t.2.2.1)
      (PhysicalRanks.second t.2.2.1) (PhysicalRanks.third t.2.2.1) acc).get z =
    acc.get z + ∑ x : Column,
      if GuardMask.mask (PhysicalRanks.realize dx x) (PhysicalRanks.realize 0 t) = z then 1 else 0 := by
  unfold addAllUV
  rw [addGeom_get, addGeom_get, addGeom_get, addGeom_get]
  have hcol := sum_column_eq (fun ua va k =>
    if maskRaw dx.val ua va (PhysicalRanks.first k) (PhysicalRanks.second k)
        (PhysicalRanks.third k) t.1 t.2.1 (PhysicalRanks.first t.2.2.1)
        (PhysicalRanks.second t.2.2.1) (PhysicalRanks.third t.2.2.1) = z then 1 else 0)
  simp_rw [maskRaw_eq_mask] at hcol
  rw [hcol, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  have hmul (ua va : Bool) :
      ((List.finRange 165).map fun i => PhysicalRanks.weight i *
        (if maskRaw dx.val ua va (PhysicalRanks.first i) (PhysicalRanks.second i)
            (PhysicalRanks.third i) t.1 t.2.1 (PhysicalRanks.first t.2.2.1)
            (PhysicalRanks.second t.2.2.1) (PhysicalRanks.third t.2.2.1) = z then 1 else 0)).sum =
      ((List.finRange 165).map fun i =>
        if maskRaw dx.val ua va (PhysicalRanks.first i) (PhysicalRanks.second i)
            (PhysicalRanks.third i) t.1 t.2.1 (PhysicalRanks.first t.2.2.1)
            (PhysicalRanks.second t.2.2.1) (PhysicalRanks.third t.2.2.1) = z then
          PhysicalRanks.weight i else 0).sum := by
    refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
    split <;> simp
  rw [hmul, hmul, hmul, hmul]
  omega

theorem centerVec_eq (t : Column) (z : Nat) :
    (centerVec t.1 t.2.1 t.2.2.1).get z = cnt (centerMask t) z := by
  unfold centerVec
  have h := addAllUV_get 0 t Vec16.zero z
  change (addAllUV (0 : Nat) _ _ _ _ _ Vec16.zero).get z = _ at h
  rw [h, vec16_zero_get, Nat.zero_add, cnt_eq_sum]
  rfl

theorem outerVec_eq (t : Column) (z : Nat) :
    (outerVec t.1 t.2.1 t.2.2.1).get z = cnt (outerMask t) z := by
  unfold outerVec
  have hd : dist6N = [
      (distance6 0).val, (distance6 1).val, (distance6 2).val,
      (distance6 3).val, (distance6 4).val, (distance6 5).val] := rfl
  rw [hd]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [addAllUV_get (distance6 5) t, addAllUV_get (distance6 4) t,
    addAllUV_get (distance6 3) t, addAllUV_get (distance6 2) t,
    addAllUV_get (distance6 1) t, addAllUV_get (distance6 0) t,
    vec16_zero_get, Nat.zero_add]
  rw [cnt_eq_sum, Fintype.sum_prod_type]
  have hU : (univ : Finset (Fin 6)) =
      insert 0 (insert 1 (insert 2 (insert 3 (insert 4 {5})))) := by decide
  rw [hU, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton]
  unfold outerMask
  omega

private theorem foldl_conv_inner (vi : Nat) (w : Vec16) (i : Nat) (hi : i < 16) :
    ∀ (js : List Nat) (acc : Vec16) (hjs : ∀ j ∈ js, j < 16) (z : Nat),
      (js.foldl (fun acc2 j => acc2.add (i ||| j) (vi * w.get j)) acc).get z =
      acc.get z + (js.map fun j => if (i ||| j) = z then vi * w.get j else 0).sum
  | [], acc, _, z => by simp
  | j :: js, acc, hjs, z => by
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [foldl_conv_inner vi w i hi js _ (fun k hk => hjs k (List.mem_cons_of_mem _ hk)) z,
        vec16_add_get acc (i ||| j) _ z
          (Nat.or_lt_two_pow (n := 4) hi (hjs j (List.mem_cons_self ..)))]
      omega

private theorem foldl_conv_outer (v w : Vec16) :
    ∀ (is_ : List Nat) (acc : Vec16) (his : ∀ i ∈ is_, i < 16) (z : Nat),
      (is_.foldl (fun acc i =>
        let vi := v.get i
        if vi == 0 then acc
        else (List.range 16).foldl (fun acc2 j => acc2.add (i ||| j) (vi * w.get j)) acc)
        acc).get z =
      acc.get z + (is_.map fun i => ((List.range 16).map fun j =>
        if (i ||| j) = z then v.get i * w.get j else 0).sum).sum
  | [], acc, _, z => by simp
  | i :: is_, acc, his, z => by
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [foldl_conv_outer v w is_ _ (fun k hk => his k (List.mem_cons_of_mem _ hk)) z]
      by_cases hvi : v.get i = 0
      · have hzero : ((List.range 16).map fun j =>
            if (i ||| j) = z then 0 * w.get j else 0).sum = 0 := by simp
        simp [hvi, hzero]
      · have hne : (v.get i == 0) = false := beq_false_of_ne hvi
        rw [hne]
        dsimp only []
        rw [foldl_conv_inner (v.get i) w i (his i (List.mem_cons_self ..))
          (List.range 16) acc (fun j hj => List.mem_range.mp hj) z]
        omega

theorem conv16_get (v w : Vec16) (z : Nat) :
    (conv16 v w).get z = GuardMask.conv v.get w.get z := by
  unfold conv16 GuardMask.conv
  rw [foldl_conv_outer v w (List.range 16) Vec16.zero (fun i hi => List.mem_range.mp hi) z,
    vec16_zero_get, Nat.zero_add, sum_range_eq_list]
  refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
  rw [sum_range_eq_list]

theorem e0Vec_get (z : Nat) : e0Vec.get z = GuardMask.e0 z := by
  unfold e0Vec GuardMask.e0
  rw [vec16_add_get Vec16.zero 0 1 z (by decide), vec16_zero_get, Nat.zero_add]
  by_cases hz : z = 0 <;> simp [hz]

private theorem iter_conv16_get (w : Vec16) :
    ∀ (c : Nat) (cur : Vec16),
      ((fun v => conv16 v w)^[c] cur).get = (fun v => GuardMask.conv v w.get)^[c] cur.get
  | 0, _ => rfl
  | c + 1, cur => by
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        iter_conv16_get w c (conv16 cur w)]
      funext z
      exact conv16_get cur w z

private theorem iterConv_get (w : Vec16) :
    ∀ (n : Nat) (cur : Vec16) (c : Nat), c < n →
      (iterConv w n cur).getD c Vec16.zero = (fun v => conv16 v w)^[c] cur
  | 0, _, _, hc => absurd hc (Nat.not_lt_zero _)
  | n + 1, cur, 0, _ => rfl
  | n + 1, cur, c + 1, hc => by
      change (iterConv w n (conv16 cur w)).getD c Vec16.zero = _
      rw [iterConv_get w n (conv16 cur w) c (by omega), Function.iterate_succ_apply]

private theorem cnt_orTuple {X : Type} [Fintype X] (m : X → ℕ) (hm : ∀ x, m x < 16)
    (c : ℕ) : cnt (orTuple m (n := c)) = (fun v => GuardMask.conv v (cnt m))^[c] GuardMask.e0 := by
  funext w
  have u := cnt_stages (fun _ : Unit => (0 : ℕ)) m (fun _ => by decide) hm c w
  have e0c : cnt (fun _ : Unit => (0 : ℕ)) = GuardMask.e0 := by
    funext z; unfold cnt GuardMask.e0; split <;> simp_all [eq_comm]
  rw [e0c] at u
  rw [← u]
  have k : (fun p : Unit × (Fin c → X) => (0 : ℕ) ||| orTuple m p.2) =
      fun p => orTuple m ((Equiv.uniqueProd (Fin c → X) Unit) p) := by
    funext p; simp
  rw [k, cnt_congr]

private theorem foldl_set16 (g : Nat → Nat) :
    ∀ (is_ : List Nat) (acc : Vec16) (his : ∀ i ∈ is_, i < 16) (hn : is_.Nodup) (z : Nat),
      (is_.foldl (fun v i => v.add i (g i)) acc).get z =
      acc.get z + (if z ∈ is_ then g z else 0)
  | [], acc, _, _, z => by simp
  | i :: is_, acc, his, hn, z => by
      obtain ⟨hni, hnd⟩ := List.nodup_cons.mp hn
      simp only [List.foldl_cons, List.mem_cons]
      rw [foldl_set16 g is_ _ (fun k hk => his k (List.mem_cons_of_mem _ hk)) hnd z,
        vec16_add_get acc i (g i) z (his i (List.mem_cons_self ..))]
      by_cases hiz : i = z
      · subst hiz; simp [hni]
      · have hzi : z ≠ i := Ne.symm hiz
        simp [hiz, hzi]

private theorem finishStep16_get (w f : Vec16) (i : Nat) (hi : i < 16) :
    (finishStep16 w f).get i =
      ∑ j ∈ Finset.range 16, w.get j * (if (i ||| j) = i then 0 else f.get (i ||| j)) := by
  unfold finishStep16
  rw [foldl_set16 _ (List.range 16) Vec16.zero (fun k hk => List.mem_range.mp hk)
    List.nodup_range i, vec16_zero_get, Nat.zero_add, if_pos (List.mem_range.mpr hi),
    sum_range_eq_list]
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  by_cases hij : (i ||| j) = i <;> simp [hij]

private theorem finishAll16_get (w : Vec16) (h : Nat) (hh : h < 5) (i : Nat) (hi : i < 16) :
    ((finishAll16 w).getD h Vec16.zero).get i = finishStrict w.get h i := by
  have h0 : ∀ k < 16, (Vec16.zero.add 15 1).get k = finishStrict w.get 0 k := by
    intro k hk
    rw [vec16_add_get Vec16.zero 15 1 k (by decide), vec16_zero_get, Nat.zero_add]
    unfold finishStrict
    by_cases hk15 : k = 15 <;> simp [hk15, eq_comm]
  have hstep : ∀ (n : Nat) (f : Vec16),
      (∀ k < 16, f.get k = finishStrict w.get n k) →
      ∀ k < 16, (finishStep16 w f).get k = finishStrict w.get (n + 1) k := by
    intro n f ih k hk
    rw [finishStep16_get w f k hk, finishStrict]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj16 : j < 16 := Finset.mem_range.mp hj
    have hor : (k ||| j) < 16 := Nat.or_lt_two_pow (n := 4) hk hj16
    rw [ih (k ||| j) hor]
  have h1 := hstep 0 _ h0
  have h2 := hstep 1 _ h1
  have h3 := hstep 2 _ h2
  have h4 := hstep 3 _ h3
  unfold finishAll16
  interval_cases h
  · exact h0 i hi
  · exact h1 i hi
  · exact h2 i hi
  · exact h3 i hi
  · exact h4 i hi

private theorem targetGrid_get (t : Column) (c h : Nat) (hc : c < 13) (hh : h < 5) :
    ((targetGrid t.1 t.2.1 t.2.2.1).getD c []).getD h 0 =
      PhysicalRanks.weight t.2.2.1 *
        strictRow (cnt (orTuple (centerMask t) (n := c))) (cnt (outerMask t)) h := by
  unfold targetGrid
  by_cases hw : PhysicalRanks.weight t.2.2.1 = 0
  · have hbeq : (PhysicalRanks.weight t.2.2.1 == 0) = true := beq_iff_eq.mpr hw
    rw [hbeq]
    simp only [↓reduceIte, hw, Nat.zero_mul]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate,
      List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
  · have hbeq : (PhysicalRanks.weight t.2.2.1 == 0) = false := beq_false_of_ne hw
    rw [hbeq]
    dsimp only []
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcs_len : (iterConv (centerVec t.1 t.2.1 t.2.2.1) 13 e0Vec).length = 13 := by
      have hlen : ∀ n cur, (iterConv (centerVec t.1 t.2.1 t.2.2.1) n cur).length = n := by
        intro n; induction n with
        | zero => intro _; rfl
        | succ n ih => intro cur; simp [iterConv, ih]
      exact hlen 13 e0Vec
    have hfs_len : (finishAll16 (outerVec t.1 t.2.1 t.2.2.1)).length = 5 := rfl
    rw [List.getD_eq_getElem _ _ (by simp [hcs_len]; omega), List.getElem_map,
      List.getD_eq_getElem _ _ (by simp [hfs_len]; omega), List.getElem_map]
    have hcur : (iterConv (centerVec t.1 t.2.1 t.2.2.1) 13 e0Vec)[c]'(by omega) =
        (fun v => conv16 v (centerVec t.1 t.2.1 t.2.2.1))^[c] e0Vec := by
      have := iterConv_get (centerVec t.1 t.2.1 t.2.2.1) 13 e0Vec c hc
      rwa [List.getD_eq_getElem _ _ (by omega)] at this
    rw [hcur]
    congr 1
    unfold dot16 strictRow
    rw [sum_range_eq_list]
    refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
    have hi16 : i < 16 := List.mem_range.mp hi
    have hf : ((finishAll16 (outerVec t.1 t.2.1 t.2.2.1))[h]'(by omega)).get i =
        finishStrict (cnt (outerMask t)) h i := by
      have h1 := finishAll16_get (outerVec t.1 t.2.1 t.2.2.1) h hh i hi16
      rw [List.getD_eq_getElem _ _ (by omega)] at h1
      have hfun : (outerVec t.1 t.2.1 t.2.2.1).get = cnt (outerMask t) :=
        funext (outerVec_eq t)
      rwa [hfun] at h1
    have hcnt : (((fun v => conv16 v (centerVec t.1 t.2.1 t.2.2.1))^[c] e0Vec).get i) =
        cnt (orTuple (centerMask t) (n := c)) i := by
      have h1 := congrFun (iter_conv16_get (centerVec t.1 t.2.1 t.2.2.1) c e0Vec) i
      have hfun_in : (centerVec t.1 t.2.1 t.2.2.1).get = cnt (centerMask t) :=
        funext (centerVec_eq t)
      have hfun_e0 : e0Vec.get = GuardMask.e0 := funext e0Vec_get
      rw [hfun_in, hfun_e0] at h1
      rw [h1, cnt_orTuple (centerMask t) (fun _ => mask_lt _ _) c]
    rw [hf, hcnt]

private theorem get_grid13x5 (f : Nat → Nat → Nat) {c h : Nat} (hc : c < 13) (hh : h < 5) :
    (((List.range 13).map fun i => (List.range 5).map (f i)).getD c []).getD h 0 = f c h := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range,
    List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]

theorem strictTotal_eq_strictTab (c h : Nat) (hc : c < 13) (hh : h < 5) :
    strictTotal c h = (strictTab.getD c []).getD h 0 := by
  rw [← strictTab_sum, get_grid13x5 _ hc hh, ← quadGrid_ff, ← quadGrid_ft]
  conv_rhs =>
    rw [show ((quadGrid false false).getD c []).getD h 0 +
          ((quadGrid false true).getD c []).getD h 0 +
          ((quadGrid false true).getD c []).getD h 0 +
          ((quadGrid false false).getD c []).getD h 0 =
        ((quadGrid false false).getD c []).getD h 0 +
          ((quadGrid false true).getD c []).getD h 0 +
          ((quadGrid true false).getD c []).getD h 0 +
          ((quadGrid true true).getD c []).getD h 0 by
      rw [quadGrid_ff, quadGrid_ft, quadGrid_tf, quadGrid_tt]]
  have hq (ub vb : Bool) :
      ((quadGrid ub vb).getD c []).getD h 0 =
        ((List.finRange 165).map fun k =>
          ((targetGrid ub vb k).getD c []).getD h 0).sum := by
    unfold quadGrid
    dsimp only []
    rw [get_grid13x5 _ hc hh, List.map_map]
    rfl
  rw [hq, hq, hq, hq]
  unfold strictTotal
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  have hinner (ub vb : Bool) :
      (∑ r : PhysicalRanks.Rank,
        strictRow (cnt (orTuple (centerMask (ub, vb, r)) (n := c)))
          (cnt (outerMask (ub, vb, r))) h) =
      ((List.finRange 165).map fun k =>
        ((targetGrid ub vb k).getD c []).getD h 0).sum := by
    rw [Fintype.sum_sigma, ← PhysicalRanks.sumTotal]
    refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
    by_cases hwk : PhysicalRanks.weight k = 0
    · haveI : IsEmpty (Fin (PhysicalRanks.weight k)) := by rw [hwk]; infer_instance
      rw [Finset.univ_eq_empty, Finset.sum_empty]
      unfold targetGrid
      have hbeq : (PhysicalRanks.weight k == 0) = true := beq_iff_eq.mpr hwk
      rw [hbeq]
      simp only [↓reduceIte]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate,
        List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
    · have w0 : Fin (PhysicalRanks.weight k) := ⟨0, Nat.pos_of_ne_zero hwk⟩
      have hconst : ∀ j : Fin (PhysicalRanks.weight k),
          strictRow (cnt (orTuple (centerMask (ub, vb, ⟨k, j⟩)) (n := c)))
            (cnt (outerMask (ub, vb, ⟨k, j⟩))) h =
          strictRow (cnt (orTuple (centerMask (ub, vb, ⟨k, w0⟩)) (n := c)))
            (cnt (outerMask (ub, vb, ⟨k, w0⟩))) h := fun _ => rfl
      simp_rw [hconst]
      rw [Finset.sum_const, Finset.card_fin, smul_eq_mul,
        ← targetGrid_get (ub, vb, ⟨k, w0⟩) c h hc hh]
  rw [hinner, hinner, hinner, hinner]
  omega

private theorem nat_ceil_div_eq (N D : ℕ) (hD : 0 < D) :
    ⌈(N : ℚ) / (D : ℚ)⌉₊ = (N + D - 1) / D := by
  have hDq : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD
  have hdiv := Nat.div_add_mod (N + D - 1) D
  have hmod := Nat.mod_lt (N + D - 1) hD
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ hDq]
    exact_mod_cast (show N ≤ ((N + D - 1) / D) * D by rw [Nat.mul_comm]; omega)
  · rcases hq : (N + D - 1) / D with _ | k
    · exact Nat.zero_le _
    · rw [Nat.succ_le_iff, Nat.lt_ceil, lt_div_iff₀ hDq]
      exact_mod_cast (show k * D < N by rw [Nat.mul_comm]; omega)

private theorem sum_fin5 (F : Fin 5 → ℚ) :
    (∑ h : Fin 5, F h) = F 0 + F 1 + F 2 + F 3 + F 4 := by
  have hU : (univ : Finset (Fin 5)) = insert 0 (insert 1 (insert 2 (insert 3 {4}))) := by decide
  rw [hU, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]
  ring

private theorem guardRate_scaled_eq (rate : ℕ → ℚ) (flag g c : ℕ)
    (hg : rate flag = (g : ℚ)) (hc : c < 13) :
    guardRate rate flag c * 2 ^ 200 / Boundary.scale 11 c =
      (guardNum g c : ℚ) / (guardDen c : ℚ) := by
  unfold guardRate guardUnit Boundary.scale Boundary.centers
  rw [hg, sum_fin5]
  change ((strictTotal c 0 : ℚ) * ((g : ℚ) ^ 0 / (1020 ^ (1 + c + 0) * ((0 : Nat).factorial : ℚ) * 2048 ^ 0)) +
          (strictTotal c 1 : ℚ) * ((g : ℚ) ^ 1 / (1020 ^ (1 + c + 1) * ((1 : Nat).factorial : ℚ) * 2048 ^ 1)) +
          (strictTotal c 2 : ℚ) * ((g : ℚ) ^ 2 / (1020 ^ (1 + c + 2) * ((2 : Nat).factorial : ℚ) * 2048 ^ 2)) +
          (strictTotal c 3 : ℚ) * ((g : ℚ) ^ 3 / (1020 ^ (1 + c + 3) * ((3 : Nat).factorial : ℚ) * 2048 ^ 3)) +
          (strictTotal c 4 : ℚ) * ((g : ℚ) ^ 4 / (1020 ^ (1 + c + 4) * ((4 : Nat).factorial : ℚ) * 2048 ^ 4))) *
        2 ^ 200 / (16 ^ (c - (if (11 : ℕ) = 0 then 29 else if (11 : ℕ) = 1 then 7 else 4))) =
      (guardNum g c : ℚ) / (guardDen c : ℚ)
  rw [strictTotal_eq_strictTab c 0 hc (by decide),
      strictTotal_eq_strictTab c 1 hc (by decide),
      strictTotal_eq_strictTab c 2 hc (by decide),
      strictTotal_eq_strictTab c 3 hc (by decide),
      strictTotal_eq_strictTab c 4 hc (by decide)]
  unfold guardNum guardDen guardMult
  have h5 : List.range 5 = [0, 1, 2, 3, 4] := rfl
  rw [h5]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    show (0 : Nat).factorial = 1 from rfl, show (1 : Nat).factorial = 1 from rfl,
    show (2 : Nat).factorial = 2 from rfl, show (3 : Nat).factorial = 6 from rfl,
    show (4 : Nat).factorial = 24 from rfl]
  generalize (strictTab.getD c []).getD 0 0 = t0
  generalize (strictTab.getD c []).getD 1 0 = t1
  generalize (strictTab.getD c []).getD 2 0 = t2
  generalize (strictTab.getD c []).getD 3 0 = t3
  generalize (strictTab.getD c []).getD 4 0 = t4
  interval_cases c <;> { push_cast; ring }

private theorem le_foldl_max_list (f : ℕ → ℕ) :
    ∀ (xs : List ℕ) (a x : ℕ), x ∈ xs → f x ≤ (xs.map f).foldl max a
  | [], _, _, hx => absurd hx List.not_mem_nil
  | y :: ys, a, x, hx => by
      simp only [List.map_cons, List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hx
      · have hbase : ∀ (zs : List ℕ) (b : ℕ), b ≤ zs.foldl max b := by
          intro zs; induction zs with
          | nil => intro b; exact le_rfl
          | cons z zs ih => intro b; exact (Nat.le_max_left b z).trans (ih _)
        exact (Nat.le_max_right a (f x)).trans (hbase _ _)
      · exact le_foldl_max_list f ys _ x hx

private theorem foldl_max_le_of_all :
    ∀ (xs : List ℕ) (a M : ℕ), a ≤ M → (∀ x ∈ xs, x ≤ M) → xs.foldl max a ≤ M
  | [], a, _, ha, _ => ha
  | x :: xs, a, M, ha, hall =>
      foldl_max_le_of_all xs (max a x) M
        (Nat.max_le.mpr ⟨ha, hall x (List.mem_cons_self ..)⟩)
        (fun y hy => hall y (List.mem_cons_of_mem _ hy))

theorem fastDigit_eq (rate : ℕ → ℚ) (flag g h : ℕ) (hg : rate flag = (g : ℚ)) :
    fastDigit g h = Bands.Dated.digit (guardRate rate flag) h := by
  unfold fastDigit Bands.Dated.digit
  have hden_pos (c : ℕ) : 0 < guardDen c := by unfold guardDen; positivity
  apply le_antisymm
  · refine foldl_max_le_of_all _ 0 _ (Nat.zero_le _) fun y hy => ?_
    obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hc_rng, hc_eq⟩ := List.mem_filter.mp hc_mem
    have hc13 : c < 13 := List.mem_range.mp hc_rng
    have hidx : Boundary.index 11 c = h := by
      simpa [Boundary.index, Boundary.centers] using of_decide_eq_true hc_eq
    have hval : (guardNum g c + guardDen c - 1) / guardDen c =
        ⌈guardRate rate flag c * 2 ^ 200 / Boundary.scale 11 c⌉₊ := by
      rw [guardRate_scaled_eq rate flag g c hg hc13, nat_ceil_div_eq _ _ (hden_pos c)]
    rw [hval]
    exact Finset.le_sup (f := fun i => ⌈guardRate rate flag i * 2 ^ 200 / Boundary.scale 11 i⌉₊)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc13, hidx⟩)
  · refine Finset.sup_le fun c hc => ?_
    obtain ⟨hc_rng, hidx⟩ := Finset.mem_filter.mp hc
    have hc13 : c < 13 := Finset.mem_range.mp hc_rng
    have hc_mem : c ∈ (List.range 13).filter (fun i => decide (min i 4 = h)) := by
      refine List.mem_filter.mpr ⟨List.mem_range.mpr hc13, decide_eq_true ?_⟩
      simpa [Boundary.index, Boundary.centers] using hidx
    rw [guardRate_scaled_eq rate flag g c hg hc13, nat_ceil_div_eq _ _ (hden_pos c)]
    exact le_foldl_max_list
      (fun i => (guardNum g i + guardDen i - 1) / guardDen i) _ 0 c hc_mem

theorem fastTerminalVec_eq (rate : ℕ → ℚ) (flag g : ℕ) (hg : rate flag = (g : ℚ)) :
    fastTerminalVec g = Bands.Dated.terminalVec (guardRate rate flag) := by
  unfold fastTerminalVec Bands.Dated.terminalVec
  refine List.map_congr_left fun h _ => ?_
  rw [fastDigit_eq rate flag g h hg]

#print axioms strictTotal_eq_strictTab
#print axioms fastTerminalVec_eq
end Proofs
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.StrictTerminal
