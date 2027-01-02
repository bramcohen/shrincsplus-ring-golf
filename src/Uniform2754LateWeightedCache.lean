import Mathlib.Tactic.Eval
import Uniform2754LateWeightedTargets

/-! A binary search tree for repeated sums of products. Only exact list
matches are used. The branching key affects performance alone. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Rank

def key (l : List Nat) := l.foldl (fun a i => 16*a+i) 1

inductive Tree
  | leaf (ms : List Nat) (value : Nat)
  | fork (cut : Nat) (left right : Tree)

namespace Tree

def check (test : List Nat → Nat → Bool) : Tree → Bool
  | leaf ms v => test ms v
  | fork _ l r => check test l && check test r

def find (k : Nat) (ms : List Nat) : Tree → Option Nat
  | leaf xs v => if ms == xs then some v else none
  | fork cut l r => if k < cut then find k ms l else find k ms r

theorem sound {test : List Nat → Nat → Bool} {tree : Tree}
    (ok : tree.check test) (k : Nat) (ms : List Nat) (v : Nat)
    (hit : tree.find k ms = some v) : test ms v := by
  induction tree with
  | leaf xs a =>
    rw [find] at hit
    split at hit
    next eq =>
      have := eq_of_beq eq
      obtain rfl := Option.some.inj hit
      subst xs
      exact ok
    · contradiction
  | fork cut l r il ir =>
    rw [check,Bool.and_eq_true] at ok
    rw [find] at hit
    split at hit
    · exact il ok.1 hit
    · exact ir ok.2 hit

end Tree

def testMoment (l : List Target) (ms : List Nat) (v : Nat) :=
  ms.all (fun m => m < 16) && (moment l ms == v)


def decKeys (s : String) : List (List Nat) :=
  (s.splitOn ",").map fun tok =>
    tok.toList.map fun ch =>
      let v := ch.toNat
      if v < 58 then v - 48 else v - 87

def buildTreeGo : Nat → List (List Nat × Nat) → Tree
  | 0, (ms, v) :: _ => .leaf ms v
  | 0, [] => .leaf [] 0
  | _, [] => .leaf [] 0
  | _, [(ms, v)] => .leaf ms v
  | n + 1, xs =>
    let mid := xs.length / 2
    let l := xs.take mid
    let r := xs.drop mid
    let cut := match r with | (ms, _) :: _ => key ms | [] => 0
    .fork cut (buildTreeGo n l) (buildTreeGo n r)

def buildTree (xs : List (List Nat × Nat)) : Tree :=
  buildTreeGo xs.length xs

def costKeys : Nat → Nat → List (List Nat)
  | 0, 0 => decKeys ",1,11,111"
  | 1, 0 => decKeys ",1,2,3,11,12,22,23,33,111,112,122,222,223,233,333,1112,1222"
  | 2, 0 => decKeys ",1,2,3,4,5,6,7,11,12,14,15,16,22,23,24,25,33,34,44,45,46,47,55,56,66,67,77,111,112,114,115,116,122,124,125,144,145,146,155,156,166,222,223,224,233,234,244,245,255,333,334,444,445,446,447,455,456,466,467,477,555,556,666"
  | 2, 1 => decKeys "667,677,777,1112,1114,1116,1124,1125,1144,1145,1146,1156,1222,1224,1244,1245,1255,1444,1445,1446,1455,1456,1466,1556,1666,2224,2234,2334,2444,2445,2455,2555,3334,11124,11144,11146,11244,11245,11444,11445,11446,11456,12224,12444,12445,12455,111244,111444,111446,112444,112445,1112444"
  | 3, 0 => decKeys ",1,2,3,4,5,6,7,8,9,a,b,c,d,e,f,11,12,14,15,16,18,19,1a,1c,1d,1e,22,23,24,25,28,29,2a,2b,2c,2d,33,34,38,3a,3b,3c,44,45,46,47,48,49,4a,4b,55,56,58,66,67,68,77,78,88,89,8a,8b,8c"
  | 3, 1 => decKeys "8d,8e,8f,99,9a,9c,aa,ab,ac,bb,bc,cc,cd,ce,cf,dd,de,ee,ef,ff,111,112,114,115,116,118,119,11a,11c,11d,11e,122,124,125,128,129,12a,12c,12d,144,145,146,148,149,14a,155,156,158,166,168,188,189,18a,18c,18d,18e,199,19a,19c,1aa,1ac,1cc,1cd,1ce"
  | 3, 2 => decKeys "1dd,1de,1ee,222,223,224,228,22a,22b,22c,233,234,238,23a,23b,23c,244,245,248,249,24a,24b,255,258,288,289,28a,28b,28c,28d,299,29c,2aa,2ab,2ac,2bb,2bc,2cc,2cd,2dd,333,334,338,33a,33b,33c,348,34a,34b,388,38a,38b,38c,3aa,3ab,3ac,3bb,3bc,444,445,446,447,448,455"
  | 3, 3 => decKeys "456,458,466,467,468,477,478,488,489,48a,48b,499,49a,4aa,4ab,4bb,555,556,558,568,666,667,668,677,678,777,778,888,889,88a,88b,88c,88d,88e,88f,899,89a,89c,8aa,8ab,8ac,8bb,8bc,8cc,8cd,8ce,8cf,8dd,8de,8ee,8ef,8ff,999,99a,99c,9ac,aaa,aab,aac,abb,abc,bbb,bbc,ccc"
  | 3, 4 => decKeys "ccd,cce,ccf,cdd,cde,cee,cef,cff,ddd,dde,eee,eef,eff,fff,1112,1114,1116,1118,111a,111c,111e,1124,1125,1128,1129,112c,112d,1144,1145,1146,1148,1149,114a,1156,1158,1168,1188,1189,118a,118c,118d,118e,119a,119c,11ac,11cc,11cd,11ce,11de,1222,1224,1228,122a,122c,1244,1245,1248,1249,124a,1255,1258,1288,1289,128a"
  | 3, 5 => decKeys "128c,128d,1299,129c,12aa,12ac,12cc,12cd,12dd,1444,1445,1446,1448,1455,1456,1458,1466,1468,1488,1489,148a,1499,149a,14aa,1556,1558,1568,1666,1668,1888,1889,188a,188c,188d,188e,1899,189a,189c,18aa,18ac,18cc,18cd,18ce,18dd,18de,18ee,199a,199c,19ac,1aaa,1aac,1ccc,1ccd,1cce,1cdd,1cde,1cee,1dde,1eee,2224,2228,222c,2234,2238"
  | 3, 6 => decKeys "223c,2248,224a,224b,2288,228a,228b,228c,22ac,22bc,2334,2338,233c,2348,234a,234b,2388,238a,238b,238c,23ac,23bc,2444,2445,2448,2455,2458,2488,2489,248a,248b,2499,24aa,24ab,24bb,2555,2558,2888,2889,288a,288b,288c,288d,2899,289c,28aa,28ab,28ac,28bb,28bc,28cc,28cd,28dd,2999,299c,2aac,2abc,2bbc,2ccc,2ccd,2cdd,2ddd,3334,3338"
  | 3, 7 => decKeys "333c,3348,334a,334b,3388,338a,338b,338c,33ac,33bc,3488,348a,348b,34aa,34ab,34bb,3888,388a,388b,388c,38aa,38ab,38ac,38bb,38bc,3aac,3abc,3bbc,4448,4458,4468,4478,4558,4568,4668,4678,4778,4888,4889,488a,488b,4899,489a,48aa,48ab,48bb,4999,499a,4aaa,4aab,4abb,4bbb,5558,5568,6668,6678,6778,7778,11124,11128,1112c,11144,11146,11148"
  | 3, 8 => decKeys "1114a,11168,11188,1118a,1118c,1118e,111ac,111cc,111ce,11244,11245,11248,11249,11258,11288,11289,1128c,1128d,1129c,112cc,112cd,11444,11445,11446,11448,11456,11458,11468,11488,11489,1148a,1149a,11568,11888,11889,1188a,1188c,1188d,1188e,1189a,1189c,118ac,118cc,118cd,118ce,118de,119ac,11ccc,11ccd,11cce,11cde,12224,12228,1222c,12248,1224a,12288,1228a,1228c,122ac,12444,12445,12448,12455"
  | 3, 9 => decKeys "12458,12488,12489,1248a,12499,124aa,12558,12888,12889,1288a,1288c,1288d,12899,1289c,128aa,128ac,128cc,128cd,128dd,1299c,12aac,12ccc,12ccd,12cdd,14448,14458,14468,14558,14568,14668,14888,14889,1488a,14899,1489a,148aa,1499a,14aaa,15568,16668,22248,22288,2228c,22348,22388,2238c,22488,2248a,2248b,22888,2288a,2288b,2288c,228ac,228bc,23348,23388,2338c,23488,2348a,2348b,23888,2388a,2388b"
  | 3, 10 => decKeys "2388c,238ac,238bc,24448,24458,24558,24888,24889,2488a,2488b,24899,248aa,248ab,248bb,24999,25558,33348,33388,3338c,33488,3348a,3348b,33888,3388a,3388b,3388c,338ac,338bc,34888,3488a,3488b,348aa,348ab,348bb,111244,111248,111288,11128c,1112cc,111444,111446,111448,111468,111488,11148a,111888,11188a,11188c,11188e,1118ac,1118cc,1118ce,111ccc,111cce,112444,112445,112448,112458,112488,112489,112888,112889,11288c,11288d"
  | 3, 11 => decKeys "11289c,1128cc,1128cd,112ccc,112ccd,114448,114458,114468,114568,114888,114889,11488a,11489a,122248,122288,12228c,122488,12248a,122888,12288a,12288c,1228ac,124448,124458,124558,124888,124889,12488a,124899,1248aa,222488,222888,22288c,223488,223888,22388c,224888,22488a,22488b,233488,233888,23388c,234888,23488a,23488b,333488,333888,33388c,334888,33488a,33488b,1112444,1112448,1112488,1112888,111288c,11128cc,1112ccc,1114448,1114468,1114888,111488a,1124448,1124458"
  | 3, 12 => decKeys "1124888,1124889,1222488,1222888,122288c,1224888,122488a,2224888,2234888,2334888,3334888,11124448,11124888,12224888"
  | 4, j => costKeys 3 j
  | _, _ => []

#print axioms Tree.sound
end Rank
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
