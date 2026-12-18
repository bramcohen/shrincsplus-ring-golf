import Alias29EndRoot
section
namespace Alias29.FastEnd
set_option maxRecDepth 38000
set_option maxHeartbeats 600000000
def memoOut8x28x0 : Memo := (.put 28 0 0 (0x7bf4e38fcc6baa44fdeb4ab07ddca9d91d55b7c2ea7889f56a473eba1bc0b0f305909b8188ca1a2d4b9730d17fc30de91ce3112f96619f879c72a1c377162bc55d364c011dca3633b660b2f56e54160d12b393afa4cc4d51b475dcc299850e1f12b3f1ca03ab5ffb8cf841e82a77313c8))
theorem passOut8x28x0 : memoOut8x28x0.test (stageF book8 previous)=true := by decide +kernel
end Alias29.FastEnd

end
