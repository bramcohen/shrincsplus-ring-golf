import Alias29ContactsPairTwoCaps
namespace Short2755.Primary.RootGame.Alias29.FastPairs
open PhysicalRanks Finset Contacts
set_option maxRecDepth 5000
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

def orient (x : Site) (u v : Bool) (w : GuardWord) : End := ⟨x,u,v,w⟩

theorem t000 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 0 false false b) =
      g0 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g0,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t001 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 0 false true b) =
      g1 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g1,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t002 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 0 true false b) =
      g2 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g2,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t003 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 0 true true b) =
      g2 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g2,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t010 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 0 false false b) =
      g1 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g1,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t011 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 0 false true b) =
      g0 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g0,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t012 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 0 true false b) =
      g2 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g2,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t013 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 0 true true b) =
      g2 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g2,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t020 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 0 false false b) =
      g2 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g2,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t021 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 0 false true b) =
      g2 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g2,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t022 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 0 true false b) =
      g0 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g0,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t023 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 0 true true b) =
      g1 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g1,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t030 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 0 false false b) =
      g2 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g2,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t031 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 0 false true b) =
      g2 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g2,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t032 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 0 true false b) =
      g1 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g1,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t033 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 0 true true b) =
      g0 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g0,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t100 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 1536 false false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t101 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 1536 false true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t102 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 1536 true false b) =
      g4 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g4,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t103 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 1536 true true b) =
      g5 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g5,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t110 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 1536 false false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t111 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 1536 false true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t112 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 1536 true false b) =
      g6 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g6,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t113 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 1536 true true b) =
      g7 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g7,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t120 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 1536 false false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t121 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 1536 false true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t122 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 1536 true false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t123 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 1536 true true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t130 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 1536 false false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t131 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 1536 false true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t132 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 1536 true false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t133 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 1536 true true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t200 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 1024 false false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t201 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 1024 false true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t202 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 1024 true false b) =
      g8 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g8,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t203 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 1024 true true b) =
      g9 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g9,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t210 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 1024 false false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t211 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 1024 false true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t212 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 1024 true false b) =
      g9 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g9,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t213 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 1024 true true b) =
      g8 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g8,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t220 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 1024 false false b) =
      g10 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g10,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t221 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 1024 false true b) =
      g10 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g10,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t222 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 1024 true false b) =
      g2 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g2,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t223 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 1024 true true b) =
      g2 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g2,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t230 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 1024 false false b) =
      g10 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g10,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t231 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 1024 false true b) =
      g10 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g10,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t232 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 1024 true false b) =
      g2 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g2,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t233 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 1024 true true b) =
      g2 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g2,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t300 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 512 false false b) =
      g4 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g4,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t301 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 512 false true b) =
      g5 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g5,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t302 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 512 true false b) =
      g7 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g7,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t303 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 512 true true b) =
      g6 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g6,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t310 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 512 false false b) =
      g6 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g6,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t311 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 512 false true b) =
      g7 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g7,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t312 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 512 true false b) =
      g5 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g5,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t313 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 512 true true b) =
      g4 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g4,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t320 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 512 false false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t321 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 512 false true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t322 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 512 true false b) =
      g4 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g4,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t323 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 512 true true b) =
      g5 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g5,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t330 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 512 false false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t331 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 512 false true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t332 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 512 true false b) =
      g6 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g6,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t333 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 512 true true b) =
      g7 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g7,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t400 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 1537 false false b) =
      g7 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g7,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t401 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 1537 false true b) =
      g6 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g6,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t402 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 1537 true false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t403 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 1537 true true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t410 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 1537 false false b) =
      g5 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g5,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t411 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 1537 false true b) =
      g4 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g4,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t412 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 1537 true false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t413 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 1537 true true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t420 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 1537 false false b) =
      g4 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g4,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t421 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 1537 false true b) =
      g5 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g5,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t422 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 1537 true false b) =
      g7 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g7,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t423 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 1537 true true b) =
      g6 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g6,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t430 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 1537 false false b) =
      g6 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g6,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t431 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 1537 false true b) =
      g7 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g7,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t432 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 1537 true false b) =
      g5 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g5,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t433 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 1537 true true b) =
      g4 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g4,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t500 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 1025 false false b) =
      g2 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g2,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t501 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 1025 false true b) =
      g2 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g2,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t502 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 1025 true false b) =
      g10 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g10,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t503 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 1025 true true b) =
      g10 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g10,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t510 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 1025 false false b) =
      g2 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g2,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t511 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 1025 false true b) =
      g2 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g2,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t512 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 1025 true false b) =
      g10 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g10,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t513 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 1025 true true b) =
      g10 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g10,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t520 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 1025 false false b) =
      g8 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g8,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t521 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 1025 false true b) =
      g9 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g9,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t522 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 1025 true false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t523 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 1025 true true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t530 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 1025 false false b) =
      g9 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g9,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t531 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 1025 false true b) =
      g8 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g8,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t532 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 1025 true false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t533 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 1025 true true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t600 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 513 false false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t601 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 513 false true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t602 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 513 true false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t603 (a b : GuardWord) :
    countBoth (orient 0 false false a) (orient 513 true true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t610 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 513 false false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t611 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 513 false true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t612 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 513 true false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t613 (a b : GuardWord) :
    countBoth (orient 0 false true a) (orient 513 true true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t620 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 513 false false b) =
      g7 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g7,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t621 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 513 false true b) =
      g6 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g6,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t622 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 513 true false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t623 (a b : GuardWord) :
    countBoth (orient 0 true false a) (orient 513 true true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t630 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 513 false false b) =
      g5 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g5,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t631 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 513 false true b) =
      g4 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g4,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t632 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 513 true false b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem t633 (a b : GuardWord) :
    countBoth (orient 0 true true a) (orient 513 true true b) =
      g3 a.a a.b a.c b.a b.b b.c := by
  simp [countBoth,sectionCount,capT,capR,capS,freeR,touches,pick,targetAt,orient,
    End.sib,End.mid,End.leaf,End.opp,step,g3,boxCap,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  all_goals split_ifs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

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
-- probe orig032 1231
