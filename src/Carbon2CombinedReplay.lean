import Carbon2ReplayHarness
import Carbon2Step9SkipTC
import Carbon2StepU64SkipTC
import Carbon2Check28BSkipTC

set_option maxHeartbeats 0
set_option stderrAsMessages false

#eval Carbon2Replay.replayModules #[`Carbon2Step9SkipTC, `Carbon2StepU64SkipTC, `Carbon2Check28BSkipTC]
