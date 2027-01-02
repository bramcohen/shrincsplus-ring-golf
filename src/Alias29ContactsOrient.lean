import Alias29ContactsPairTwoCaps
namespace Short2755.Primary.RootGame.Alias29.FastPairs
open PhysicalRanks Finset Contacts
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

def orient (x : Site) (u v : Bool) (w : GuardWord) : End := ⟨x,u,v,w⟩

private theorem blk0 (u1 v1 u2 v2 : Bool) (a b : GuardWord) :
    countBoth (orient 0 u1 v1 a) (orient 0 u2 v2 b) =
      (match u1, v1, u2, v2 with
      | false, false, false, false => g0
      | false, false, false, true => g1
      | false, false, true, false => g2
      | false, false, true, true => g2
      | false, true, false, false => g1
      | false, true, false, true => g0
      | false, true, true, false => g2
      | false, true, true, true => g2
      | true, false, false, false => g2
      | true, false, false, true => g2
      | true, false, true, false => g0
      | true, false, true, true => g1
      | true, true, false, false => g2
      | true, true, false, true => g2
      | true, true, true, false => g1
      | true, true, true, true => g0) a.a a.b a.c b.a b.b b.c := by
  cases u1 <;> cases v1 <;> cases u2 <;> cases v2 <;>
  (simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g0,g1,g2,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
   all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm])
theorem t000 (a b : GuardWord) : countBoth (orient 0 false false a) (orient 0 false false b) = g0 a.a a.b a.c b.a b.b b.c := blk0 false false false false a b
theorem t001 (a b : GuardWord) : countBoth (orient 0 false false a) (orient 0 false true b) = g1 a.a a.b a.c b.a b.b b.c := blk0 false false false true a b
theorem t002 (a b : GuardWord) : countBoth (orient 0 false false a) (orient 0 true false b) = g2 a.a a.b a.c b.a b.b b.c := blk0 false false true false a b
theorem t003 (a b : GuardWord) : countBoth (orient 0 false false a) (orient 0 true true b) = g2 a.a a.b a.c b.a b.b b.c := blk0 false false true true a b
theorem t010 (a b : GuardWord) : countBoth (orient 0 false true a) (orient 0 false false b) = g1 a.a a.b a.c b.a b.b b.c := blk0 false true false false a b
theorem t011 (a b : GuardWord) : countBoth (orient 0 false true a) (orient 0 false true b) = g0 a.a a.b a.c b.a b.b b.c := blk0 false true false true a b
theorem t012 (a b : GuardWord) : countBoth (orient 0 false true a) (orient 0 true false b) = g2 a.a a.b a.c b.a b.b b.c := blk0 false true true false a b
theorem t013 (a b : GuardWord) : countBoth (orient 0 false true a) (orient 0 true true b) = g2 a.a a.b a.c b.a b.b b.c := blk0 false true true true a b
theorem t020 (a b : GuardWord) : countBoth (orient 0 true false a) (orient 0 false false b) = g2 a.a a.b a.c b.a b.b b.c := blk0 true false false false a b
theorem t021 (a b : GuardWord) : countBoth (orient 0 true false a) (orient 0 false true b) = g2 a.a a.b a.c b.a b.b b.c := blk0 true false false true a b
theorem t022 (a b : GuardWord) : countBoth (orient 0 true false a) (orient 0 true false b) = g0 a.a a.b a.c b.a b.b b.c := blk0 true false true false a b
theorem t023 (a b : GuardWord) : countBoth (orient 0 true false a) (orient 0 true true b) = g1 a.a a.b a.c b.a b.b b.c := blk0 true false true true a b
theorem t030 (a b : GuardWord) : countBoth (orient 0 true true a) (orient 0 false false b) = g2 a.a a.b a.c b.a b.b b.c := blk0 true true false false a b
theorem t031 (a b : GuardWord) : countBoth (orient 0 true true a) (orient 0 false true b) = g2 a.a a.b a.c b.a b.b b.c := blk0 true true false true a b
theorem t032 (a b : GuardWord) : countBoth (orient 0 true true a) (orient 0 true false b) = g1 a.a a.b a.c b.a b.b b.c := blk0 true true true false a b
theorem t033 (a b : GuardWord) : countBoth (orient 0 true true a) (orient 0 true true b) = g0 a.a a.b a.c b.a b.b b.c := blk0 true true true true a b

private theorem blk1 (u1 v1 u2 v2 : Bool) (a b : GuardWord) :
    countBoth (orient 0 u1 v1 a) (orient 1536 u2 v2 b) =
      (match u1, v1, u2, v2 with
      | false, false, false, false => g3
      | false, false, false, true => g3
      | false, false, true, false => g4
      | false, false, true, true => g5
      | false, true, false, false => g3
      | false, true, false, true => g3
      | false, true, true, false => g6
      | false, true, true, true => g7
      | true, false, false, false => g3
      | true, false, false, true => g3
      | true, false, true, false => g3
      | true, false, true, true => g3
      | true, true, false, false => g3
      | true, true, false, true => g3
      | true, true, true, false => g3
      | true, true, true, true => g3) a.a a.b a.c b.a b.b b.c := by
  cases u1 <;> cases v1 <;> cases u2 <;> cases v2 <;>
  (simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,g4,g5,g6,g7,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
   all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm])
theorem t100 (a b : GuardWord) : countBoth (orient 0 false false a) (orient 1536 false false b) = g3 a.a a.b a.c b.a b.b b.c := blk1 false false false false a b
theorem t101 (a b : GuardWord) : countBoth (orient 0 false false a) (orient 1536 false true b) = g3 a.a a.b a.c b.a b.b b.c := blk1 false false false true a b
theorem t102 (a b : GuardWord) : countBoth (orient 0 false false a) (orient 1536 true false b) = g4 a.a a.b a.c b.a b.b b.c := blk1 false false true false a b
theorem t103 (a b : GuardWord) : countBoth (orient 0 false false a) (orient 1536 true true b) = g5 a.a a.b a.c b.a b.b b.c := blk1 false false true true a b
theorem t110 (a b : GuardWord) : countBoth (orient 0 false true a) (orient 1536 false false b) = g3 a.a a.b a.c b.a b.b b.c := blk1 false true false false a b
theorem t111 (a b : GuardWord) : countBoth (orient 0 false true a) (orient 1536 false true b) = g3 a.a a.b a.c b.a b.b b.c := blk1 false true false true a b
theorem t112 (a b : GuardWord) : countBoth (orient 0 false true a) (orient 1536 true false b) = g6 a.a a.b a.c b.a b.b b.c := blk1 false true true false a b
theorem t113 (a b : GuardWord) : countBoth (orient 0 false true a) (orient 1536 true true b) = g7 a.a a.b a.c b.a b.b b.c := blk1 false true true true a b
theorem t120 (a b : GuardWord) : countBoth (orient 0 true false a) (orient 1536 false false b) = g3 a.a a.b a.c b.a b.b b.c := blk1 true false false false a b
theorem t121 (a b : GuardWord) : countBoth (orient 0 true false a) (orient 1536 false true b) = g3 a.a a.b a.c b.a b.b b.c := blk1 true false false true a b
theorem t122 (a b : GuardWord) : countBoth (orient 0 true false a) (orient 1536 true false b) = g3 a.a a.b a.c b.a b.b b.c := blk1 true false true false a b
theorem t123 (a b : GuardWord) : countBoth (orient 0 true false a) (orient 1536 true true b) = g3 a.a a.b a.c b.a b.b b.c := blk1 true false true true a b
theorem t130 (a b : GuardWord) : countBoth (orient 0 true true a) (orient 1536 false false b) = g3 a.a a.b a.c b.a b.b b.c := blk1 true true false false a b
theorem t131 (a b : GuardWord) : countBoth (orient 0 true true a) (orient 1536 false true b) = g3 a.a a.b a.c b.a b.b b.c := blk1 true true false true a b
theorem t132 (a b : GuardWord) : countBoth (orient 0 true true a) (orient 1536 true false b) = g3 a.a a.b a.c b.a b.b b.c := blk1 true true true false a b
theorem t133 (a b : GuardWord) : countBoth (orient 0 true true a) (orient 1536 true true b) = g3 a.a a.b a.c b.a b.b b.c := blk1 true true true true a b

private theorem blk2 (u1 v1 u2 v2 : Bool) (a b : GuardWord) :
    countBoth (orient 0 u1 v1 a) (orient 1024 u2 v2 b) =
      (match u1, v1, u2, v2 with
      | false, false, false, false => g3
      | false, false, false, true => g3
      | false, false, true, false => g8
      | false, false, true, true => g9
      | false, true, false, false => g3
      | false, true, false, true => g3
      | false, true, true, false => g9
      | false, true, true, true => g8
      | true, false, false, false => g10
      | true, false, false, true => g10
      | true, false, true, false => g2
      | true, false, true, true => g2
      | true, true, false, false => g10
      | true, true, false, true => g10
      | true, true, true, false => g2
      | true, true, true, true => g2) a.a a.b a.c b.a b.b b.c := by
  cases u1 <;> cases v1 <;> cases u2 <;> cases v2 <;>
  (simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g10,g2,g3,g8,g9,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
   all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm])
theorem t200 (a b : GuardWord) : countBoth (orient 0 false false a) (orient 1024 false false b) = g3 a.a a.b a.c b.a b.b b.c := blk2 false false false false a b
theorem t201 (a b : GuardWord) : countBoth (orient 0 false false a) (orient 1024 false true b) = g3 a.a a.b a.c b.a b.b b.c := blk2 false false false true a b
theorem t202 (a b : GuardWord) : countBoth (orient 0 false false a) (orient 1024 true false b) = g8 a.a a.b a.c b.a b.b b.c := blk2 false false true false a b
theorem t203 (a b : GuardWord) : countBoth (orient 0 false false a) (orient 1024 true true b) = g9 a.a a.b a.c b.a b.b b.c := blk2 false false true true a b
theorem t210 (a b : GuardWord) : countBoth (orient 0 false true a) (orient 1024 false false b) = g3 a.a a.b a.c b.a b.b b.c := blk2 false true false false a b
theorem t211 (a b : GuardWord) : countBoth (orient 0 false true a) (orient 1024 false true b) = g3 a.a a.b a.c b.a b.b b.c := blk2 false true false true a b
theorem t212 (a b : GuardWord) : countBoth (orient 0 false true a) (orient 1024 true false b) = g9 a.a a.b a.c b.a b.b b.c := blk2 false true true false a b
theorem t213 (a b : GuardWord) : countBoth (orient 0 false true a) (orient 1024 true true b) = g8 a.a a.b a.c b.a b.b b.c := blk2 false true true true a b
theorem t220 (a b : GuardWord) : countBoth (orient 0 true false a) (orient 1024 false false b) = g10 a.a a.b a.c b.a b.b b.c := blk2 true false false false a b
theorem t221 (a b : GuardWord) : countBoth (orient 0 true false a) (orient 1024 false true b) = g10 a.a a.b a.c b.a b.b b.c := blk2 true false false true a b
theorem t222 (a b : GuardWord) : countBoth (orient 0 true false a) (orient 1024 true false b) = g2 a.a a.b a.c b.a b.b b.c := blk2 true false true false a b
theorem t223 (a b : GuardWord) : countBoth (orient 0 true false a) (orient 1024 true true b) = g2 a.a a.b a.c b.a b.b b.c := blk2 true false true true a b
theorem t230 (a b : GuardWord) : countBoth (orient 0 true true a) (orient 1024 false false b) = g10 a.a a.b a.c b.a b.b b.c := blk2 true true false false a b
theorem t231 (a b : GuardWord) : countBoth (orient 0 true true a) (orient 1024 false true b) = g10 a.a a.b a.c b.a b.b b.c := blk2 true true false true a b
theorem t232 (a b : GuardWord) : countBoth (orient 0 true true a) (orient 1024 true false b) = g2 a.a a.b a.c b.a b.b b.c := blk2 true true true false a b
theorem t233 (a b : GuardWord) : countBoth (orient 0 true true a) (orient 1024 true true b) = g2 a.a a.b a.c b.a b.b b.c := blk2 true true true true a b

private theorem blk3 (u1 v1 u2 v2 : Bool) (a b : GuardWord) :
    countBoth (orient 0 u1 v1 a) (orient 512 u2 v2 b) =
      (match u1, v1, u2, v2 with
      | false, false, false, false => g4
      | false, false, false, true => g5
      | false, false, true, false => g7
      | false, false, true, true => g6
      | false, true, false, false => g6
      | false, true, false, true => g7
      | false, true, true, false => g5
      | false, true, true, true => g4
      | true, false, false, false => g3
      | true, false, false, true => g3
      | true, false, true, false => g4
      | true, false, true, true => g5
      | true, true, false, false => g3
      | true, true, false, true => g3
      | true, true, true, false => g6
      | true, true, true, true => g7) a.a a.b a.c b.a b.b b.c := by
  cases u1 <;> cases v1 <;> cases u2 <;> cases v2 <;>
  (simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,g4,g5,g6,g7,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
   all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm])
theorem t300 (a b : GuardWord) : countBoth (orient 0 false false a) (orient 512 false false b) = g4 a.a a.b a.c b.a b.b b.c := blk3 false false false false a b
theorem t301 (a b : GuardWord) : countBoth (orient 0 false false a) (orient 512 false true b) = g5 a.a a.b a.c b.a b.b b.c := blk3 false false false true a b
theorem t302 (a b : GuardWord) : countBoth (orient 0 false false a) (orient 512 true false b) = g7 a.a a.b a.c b.a b.b b.c := blk3 false false true false a b
theorem t303 (a b : GuardWord) : countBoth (orient 0 false false a) (orient 512 true true b) = g6 a.a a.b a.c b.a b.b b.c := blk3 false false true true a b
theorem t310 (a b : GuardWord) : countBoth (orient 0 false true a) (orient 512 false false b) = g6 a.a a.b a.c b.a b.b b.c := blk3 false true false false a b
theorem t311 (a b : GuardWord) : countBoth (orient 0 false true a) (orient 512 false true b) = g7 a.a a.b a.c b.a b.b b.c := blk3 false true false true a b
theorem t312 (a b : GuardWord) : countBoth (orient 0 false true a) (orient 512 true false b) = g5 a.a a.b a.c b.a b.b b.c := blk3 false true true false a b
theorem t313 (a b : GuardWord) : countBoth (orient 0 false true a) (orient 512 true true b) = g4 a.a a.b a.c b.a b.b b.c := blk3 false true true true a b
theorem t320 (a b : GuardWord) : countBoth (orient 0 true false a) (orient 512 false false b) = g3 a.a a.b a.c b.a b.b b.c := blk3 true false false false a b
theorem t321 (a b : GuardWord) : countBoth (orient 0 true false a) (orient 512 false true b) = g3 a.a a.b a.c b.a b.b b.c := blk3 true false false true a b
theorem t322 (a b : GuardWord) : countBoth (orient 0 true false a) (orient 512 true false b) = g4 a.a a.b a.c b.a b.b b.c := blk3 true false true false a b
theorem t323 (a b : GuardWord) : countBoth (orient 0 true false a) (orient 512 true true b) = g5 a.a a.b a.c b.a b.b b.c := blk3 true false true true a b
theorem t330 (a b : GuardWord) : countBoth (orient 0 true true a) (orient 512 false false b) = g3 a.a a.b a.c b.a b.b b.c := blk3 true true false false a b
theorem t331 (a b : GuardWord) : countBoth (orient 0 true true a) (orient 512 false true b) = g3 a.a a.b a.c b.a b.b b.c := blk3 true true false true a b
theorem t332 (a b : GuardWord) : countBoth (orient 0 true true a) (orient 512 true false b) = g6 a.a a.b a.c b.a b.b b.c := blk3 true true true false a b
theorem t333 (a b : GuardWord) : countBoth (orient 0 true true a) (orient 512 true true b) = g7 a.a a.b a.c b.a b.b b.c := blk3 true true true true a b

private theorem blk4 (u1 v1 u2 v2 : Bool) (a b : GuardWord) :
    countBoth (orient 0 u1 v1 a) (orient 1537 u2 v2 b) =
      (match u1, v1, u2, v2 with
      | false, false, false, false => g7
      | false, false, false, true => g6
      | false, false, true, false => g3
      | false, false, true, true => g3
      | false, true, false, false => g5
      | false, true, false, true => g4
      | false, true, true, false => g3
      | false, true, true, true => g3
      | true, false, false, false => g4
      | true, false, false, true => g5
      | true, false, true, false => g7
      | true, false, true, true => g6
      | true, true, false, false => g6
      | true, true, false, true => g7
      | true, true, true, false => g5
      | true, true, true, true => g4) a.a a.b a.c b.a b.b b.c := by
  cases u1 <;> cases v1 <;> cases u2 <;> cases v2 <;>
  (simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,g4,g5,g6,g7,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
   all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm])
theorem t400 (a b : GuardWord) : countBoth (orient 0 false false a) (orient 1537 false false b) = g7 a.a a.b a.c b.a b.b b.c := blk4 false false false false a b
theorem t401 (a b : GuardWord) : countBoth (orient 0 false false a) (orient 1537 false true b) = g6 a.a a.b a.c b.a b.b b.c := blk4 false false false true a b
theorem t402 (a b : GuardWord) : countBoth (orient 0 false false a) (orient 1537 true false b) = g3 a.a a.b a.c b.a b.b b.c := blk4 false false true false a b
theorem t403 (a b : GuardWord) : countBoth (orient 0 false false a) (orient 1537 true true b) = g3 a.a a.b a.c b.a b.b b.c := blk4 false false true true a b
theorem t410 (a b : GuardWord) : countBoth (orient 0 false true a) (orient 1537 false false b) = g5 a.a a.b a.c b.a b.b b.c := blk4 false true false false a b
theorem t411 (a b : GuardWord) : countBoth (orient 0 false true a) (orient 1537 false true b) = g4 a.a a.b a.c b.a b.b b.c := blk4 false true false true a b
theorem t412 (a b : GuardWord) : countBoth (orient 0 false true a) (orient 1537 true false b) = g3 a.a a.b a.c b.a b.b b.c := blk4 false true true false a b
theorem t413 (a b : GuardWord) : countBoth (orient 0 false true a) (orient 1537 true true b) = g3 a.a a.b a.c b.a b.b b.c := blk4 false true true true a b
theorem t420 (a b : GuardWord) : countBoth (orient 0 true false a) (orient 1537 false false b) = g4 a.a a.b a.c b.a b.b b.c := blk4 true false false false a b
theorem t421 (a b : GuardWord) : countBoth (orient 0 true false a) (orient 1537 false true b) = g5 a.a a.b a.c b.a b.b b.c := blk4 true false false true a b
theorem t422 (a b : GuardWord) : countBoth (orient 0 true false a) (orient 1537 true false b) = g7 a.a a.b a.c b.a b.b b.c := blk4 true false true false a b
theorem t423 (a b : GuardWord) : countBoth (orient 0 true false a) (orient 1537 true true b) = g6 a.a a.b a.c b.a b.b b.c := blk4 true false true true a b
theorem t430 (a b : GuardWord) : countBoth (orient 0 true true a) (orient 1537 false false b) = g6 a.a a.b a.c b.a b.b b.c := blk4 true true false false a b
theorem t431 (a b : GuardWord) : countBoth (orient 0 true true a) (orient 1537 false true b) = g7 a.a a.b a.c b.a b.b b.c := blk4 true true false true a b
theorem t432 (a b : GuardWord) : countBoth (orient 0 true true a) (orient 1537 true false b) = g5 a.a a.b a.c b.a b.b b.c := blk4 true true true false a b
theorem t433 (a b : GuardWord) : countBoth (orient 0 true true a) (orient 1537 true true b) = g4 a.a a.b a.c b.a b.b b.c := blk4 true true true true a b

private theorem blk5 (u1 v1 u2 v2 : Bool) (a b : GuardWord) :
    countBoth (orient 0 u1 v1 a) (orient 1025 u2 v2 b) =
      (match u1, v1, u2, v2 with
      | false, false, false, false => g2
      | false, false, false, true => g2
      | false, false, true, false => g10
      | false, false, true, true => g10
      | false, true, false, false => g2
      | false, true, false, true => g2
      | false, true, true, false => g10
      | false, true, true, true => g10
      | true, false, false, false => g8
      | true, false, false, true => g9
      | true, false, true, false => g3
      | true, false, true, true => g3
      | true, true, false, false => g9
      | true, true, false, true => g8
      | true, true, true, false => g3
      | true, true, true, true => g3) a.a a.b a.c b.a b.b b.c := by
  cases u1 <;> cases v1 <;> cases u2 <;> cases v2 <;>
  (simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g10,g2,g3,g8,g9,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
   all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm])
theorem t500 (a b : GuardWord) : countBoth (orient 0 false false a) (orient 1025 false false b) = g2 a.a a.b a.c b.a b.b b.c := blk5 false false false false a b
theorem t501 (a b : GuardWord) : countBoth (orient 0 false false a) (orient 1025 false true b) = g2 a.a a.b a.c b.a b.b b.c := blk5 false false false true a b
theorem t502 (a b : GuardWord) : countBoth (orient 0 false false a) (orient 1025 true false b) = g10 a.a a.b a.c b.a b.b b.c := blk5 false false true false a b
theorem t503 (a b : GuardWord) : countBoth (orient 0 false false a) (orient 1025 true true b) = g10 a.a a.b a.c b.a b.b b.c := blk5 false false true true a b
theorem t510 (a b : GuardWord) : countBoth (orient 0 false true a) (orient 1025 false false b) = g2 a.a a.b a.c b.a b.b b.c := blk5 false true false false a b
theorem t511 (a b : GuardWord) : countBoth (orient 0 false true a) (orient 1025 false true b) = g2 a.a a.b a.c b.a b.b b.c := blk5 false true false true a b
theorem t512 (a b : GuardWord) : countBoth (orient 0 false true a) (orient 1025 true false b) = g10 a.a a.b a.c b.a b.b b.c := blk5 false true true false a b
theorem t513 (a b : GuardWord) : countBoth (orient 0 false true a) (orient 1025 true true b) = g10 a.a a.b a.c b.a b.b b.c := blk5 false true true true a b
theorem t520 (a b : GuardWord) : countBoth (orient 0 true false a) (orient 1025 false false b) = g8 a.a a.b a.c b.a b.b b.c := blk5 true false false false a b
theorem t521 (a b : GuardWord) : countBoth (orient 0 true false a) (orient 1025 false true b) = g9 a.a a.b a.c b.a b.b b.c := blk5 true false false true a b
theorem t522 (a b : GuardWord) : countBoth (orient 0 true false a) (orient 1025 true false b) = g3 a.a a.b a.c b.a b.b b.c := blk5 true false true false a b
theorem t523 (a b : GuardWord) : countBoth (orient 0 true false a) (orient 1025 true true b) = g3 a.a a.b a.c b.a b.b b.c := blk5 true false true true a b
theorem t530 (a b : GuardWord) : countBoth (orient 0 true true a) (orient 1025 false false b) = g9 a.a a.b a.c b.a b.b b.c := blk5 true true false false a b
theorem t531 (a b : GuardWord) : countBoth (orient 0 true true a) (orient 1025 false true b) = g8 a.a a.b a.c b.a b.b b.c := blk5 true true false true a b
theorem t532 (a b : GuardWord) : countBoth (orient 0 true true a) (orient 1025 true false b) = g3 a.a a.b a.c b.a b.b b.c := blk5 true true true false a b
theorem t533 (a b : GuardWord) : countBoth (orient 0 true true a) (orient 1025 true true b) = g3 a.a a.b a.c b.a b.b b.c := blk5 true true true true a b

private theorem blk6 (u1 v1 u2 v2 : Bool) (a b : GuardWord) :
    countBoth (orient 0 u1 v1 a) (orient 513 u2 v2 b) =
      (match u1, v1, u2, v2 with
      | false, false, false, false => g3
      | false, false, false, true => g3
      | false, false, true, false => g3
      | false, false, true, true => g3
      | false, true, false, false => g3
      | false, true, false, true => g3
      | false, true, true, false => g3
      | false, true, true, true => g3
      | true, false, false, false => g7
      | true, false, false, true => g6
      | true, false, true, false => g3
      | true, false, true, true => g3
      | true, true, false, false => g5
      | true, true, false, true => g4
      | true, true, true, false => g3
      | true, true, true, true => g3) a.a a.b a.c b.a b.b b.c := by
  cases u1 <;> cases v1 <;> cases u2 <;> cases v2 <;>
  (simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,g4,g5,g6,g7,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
   all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm])
theorem t600 (a b : GuardWord) : countBoth (orient 0 false false a) (orient 513 false false b) = g3 a.a a.b a.c b.a b.b b.c := blk6 false false false false a b
theorem t601 (a b : GuardWord) : countBoth (orient 0 false false a) (orient 513 false true b) = g3 a.a a.b a.c b.a b.b b.c := blk6 false false false true a b
theorem t602 (a b : GuardWord) : countBoth (orient 0 false false a) (orient 513 true false b) = g3 a.a a.b a.c b.a b.b b.c := blk6 false false true false a b
theorem t603 (a b : GuardWord) : countBoth (orient 0 false false a) (orient 513 true true b) = g3 a.a a.b a.c b.a b.b b.c := blk6 false false true true a b
theorem t610 (a b : GuardWord) : countBoth (orient 0 false true a) (orient 513 false false b) = g3 a.a a.b a.c b.a b.b b.c := blk6 false true false false a b
theorem t611 (a b : GuardWord) : countBoth (orient 0 false true a) (orient 513 false true b) = g3 a.a a.b a.c b.a b.b b.c := blk6 false true false true a b
theorem t612 (a b : GuardWord) : countBoth (orient 0 false true a) (orient 513 true false b) = g3 a.a a.b a.c b.a b.b b.c := blk6 false true true false a b
theorem t613 (a b : GuardWord) : countBoth (orient 0 false true a) (orient 513 true true b) = g3 a.a a.b a.c b.a b.b b.c := blk6 false true true true a b
theorem t620 (a b : GuardWord) : countBoth (orient 0 true false a) (orient 513 false false b) = g7 a.a a.b a.c b.a b.b b.c := blk6 true false false false a b
theorem t621 (a b : GuardWord) : countBoth (orient 0 true false a) (orient 513 false true b) = g6 a.a a.b a.c b.a b.b b.c := blk6 true false false true a b
theorem t622 (a b : GuardWord) : countBoth (orient 0 true false a) (orient 513 true false b) = g3 a.a a.b a.c b.a b.b b.c := blk6 true false true false a b
theorem t623 (a b : GuardWord) : countBoth (orient 0 true false a) (orient 513 true true b) = g3 a.a a.b a.c b.a b.b b.c := blk6 true false true true a b
theorem t630 (a b : GuardWord) : countBoth (orient 0 true true a) (orient 513 false false b) = g5 a.a a.b a.c b.a b.b b.c := blk6 true true false false a b
theorem t631 (a b : GuardWord) : countBoth (orient 0 true true a) (orient 513 false true b) = g4 a.a a.b a.c b.a b.b b.c := blk6 true true false true a b
theorem t632 (a b : GuardWord) : countBoth (orient 0 true true a) (orient 513 true false b) = g3 a.a a.b a.c b.a b.b b.c := blk6 true true true false a b
theorem t633 (a b : GuardWord) : countBoth (orient 0 true true a) (orient 513 true true b) = g3 a.a a.b a.c b.a b.b b.c := blk6 true true true true a b

def directional (x : Site) (a b : GuardWord) : Nat :=
  ∑ u : Bool, ∑ v : Bool, ∑ y : Bool, ∑ z : Bool,
    rebate (countBoth (orient 0 u v a) (orient x y z b))

theorem subtotal0 (a b : GuardWord) :
    directional 0 a b = 4 * rebate (g0 a.a a.b a.c b.a b.b b.c) + 4 * rebate (g1 a.a a.b a.c b.a b.b b.c) + 8 * rebate (g2 a.a a.b a.c b.a b.b b.c) := by
  simp only [directional,Fintype.sum_bool,t000,t001,t002,t003,t010,t011,t012,t013,t020,t021,t022,t023,t030,t031,t032,t033]
  ring

theorem subtotal1 (a b : GuardWord) :
    directional 1536 a b = 12 * rebate (g3 a.a a.b a.c b.a b.b b.c) + 1 * rebate (g4 a.a a.b a.c b.a b.b b.c) + 1 * rebate (g5 a.a a.b a.c b.a b.b b.c) + 1 * rebate (g6 a.a a.b a.c b.a b.b b.c) + 1 * rebate (g7 a.a a.b a.c b.a b.b b.c) := by
  simp only [directional,Fintype.sum_bool,t100,t101,t102,t103,t110,t111,t112,t113,t120,t121,t122,t123,t130,t131,t132,t133]
  ring

theorem subtotal2 (a b : GuardWord) :
    directional 1024 a b = 4 * rebate (g3 a.a a.b a.c b.a b.b b.c) + 2 * rebate (g8 a.a a.b a.c b.a b.b b.c) + 2 * rebate (g9 a.a a.b a.c b.a b.b b.c) + 4 * rebate (g10 a.a a.b a.c b.a b.b b.c) + 4 * rebate (g2 a.a a.b a.c b.a b.b b.c) := by
  simp only [directional,Fintype.sum_bool,t200,t201,t202,t203,t210,t211,t212,t213,t220,t221,t222,t223,t230,t231,t232,t233]
  ring

theorem subtotal3 (a b : GuardWord) :
    directional 512 a b = 3 * rebate (g4 a.a a.b a.c b.a b.b b.c) + 3 * rebate (g5 a.a a.b a.c b.a b.b b.c) + 3 * rebate (g7 a.a a.b a.c b.a b.b b.c) + 3 * rebate (g6 a.a a.b a.c b.a b.b b.c) + 4 * rebate (g3 a.a a.b a.c b.a b.b b.c) := by
  simp only [directional,Fintype.sum_bool,t300,t301,t302,t303,t310,t311,t312,t313,t320,t321,t322,t323,t330,t331,t332,t333]
  ring

theorem subtotal4 (a b : GuardWord) :
    directional 1537 a b = 3 * rebate (g7 a.a a.b a.c b.a b.b b.c) + 3 * rebate (g6 a.a a.b a.c b.a b.b b.c) + 4 * rebate (g3 a.a a.b a.c b.a b.b b.c) + 3 * rebate (g5 a.a a.b a.c b.a b.b b.c) + 3 * rebate (g4 a.a a.b a.c b.a b.b b.c) := by
  simp only [directional,Fintype.sum_bool,t400,t401,t402,t403,t410,t411,t412,t413,t420,t421,t422,t423,t430,t431,t432,t433]
  ring

theorem subtotal5 (a b : GuardWord) :
    directional 1025 a b = 4 * rebate (g2 a.a a.b a.c b.a b.b b.c) + 4 * rebate (g10 a.a a.b a.c b.a b.b b.c) + 2 * rebate (g8 a.a a.b a.c b.a b.b b.c) + 2 * rebate (g9 a.a a.b a.c b.a b.b b.c) + 4 * rebate (g3 a.a a.b a.c b.a b.b b.c) := by
  simp only [directional,Fintype.sum_bool,t500,t501,t502,t503,t510,t511,t512,t513,t520,t521,t522,t523,t530,t531,t532,t533]
  ring

theorem subtotal6 (a b : GuardWord) :
    directional 513 a b = 12 * rebate (g3 a.a a.b a.c b.a b.b b.c) + 1 * rebate (g7 a.a a.b a.c b.a b.b b.c) + 1 * rebate (g6 a.a a.b a.c b.a b.b b.c) + 1 * rebate (g5 a.a a.b a.c b.a b.b b.c) + 1 * rebate (g4 a.a a.b a.c b.a b.b b.c) := by
  simp only [directional,Fintype.sum_bool,t600,t601,t602,t603,t610,t611,t612,t613,t620,t621,t622,t623,t630,t631,t632,t633]
  ring
end Short2755.Primary.RootGame.Alias29.FastPairs
