import Uniform2754ChainWarmProofTraceStream32Q16S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q16
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 32 16 1 3914122112914903339345742 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 := [113642742019670628118039525626772377914962308015818233,17364599295283456466402399698173133983014631464460925,470244750806124146198792902502981870161229160424956,2891306450046991891855920905280846736541052278041,8901775799057454068689449111899596489224168866,17063302990783625908468114281232823226556345,22488643873294322277879959482271159153059,21500059794945320874843383056607583049,15359539891234024676277427066314085,8049994509281870854777076262407,0,0,0,0,0,0,0]
def low1 := [74374848274042892380737639,70767209076599780180119180,71688980940791783291439741,80072299865901634967119495,84615806861185878565671502,118953551435524508006751792,63261515520023493713899155,54756477371266841129449219,29759220224117725026319121,11163163591543932023445587,0,0,0,0,0,0,0]
def wild2 := [28499361149839050068061674774555770338,21253991002834713255938345452186939257,7272527231766973512027152347096008291,2010906506034655322090395790628402475,392909552663258118536858750234823025,53008971709944633117753364999995116,4977267013812103899131387110891240,322549954006014146335724510916346,13801162662926927558351080764823,345872567777091808811588603551,3684675675702258362927153680,2566265146626281718583074,1335578555957802795786,503744043472863113,130190497427010,20641172147,1514939]
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2

theorem rows1 : (List.range (s.q+1)).all (part s 1 w1 cached1) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15] ++ ([16]))))))))))))))))) by decide +kernel]
  iterate 16 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt1 : (List.range (s.q+1)).map (gross (reject w2 r1) s.q) = low1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt1 : (List.range (s.q+1)).map (bill1) = wild2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  pinned (advance h1 (by decide) rows1) fineAt1 lowAt1 billAt1
#print axioms h2
