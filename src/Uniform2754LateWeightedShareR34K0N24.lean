import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR34K0N24

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,24,34⟩
def factors := Factors.ofNum 5607 10966 6336

private def p34 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d55867858beddf600d55867858beddf60000000000000000000d75867858beddf600d75867858beddf60000000000000000000d95867858beddf600d95867858beddf600d1ae8166eee957400d15867858beddf600d3ae8166eee957400d35867858beddf600d5ae8166eee957400d55867858beddf600d7ae8166eee957400d75867858beddf600d9ae8166eee957400d95867858beddf600dbae8166eee957400d9014856b0e6bd3⟩
private def g34 := p34.grid factors row 34 Table.last
private def v34 := p34.nextRatio factors row 34
private theorem ck34 : p34.check factors row 34 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h34 : Suffix factors row 34 g34 v34 :=
  Suffix.extend p34 (by decide) (Suffix.last factors row) ck34

private def p33 : Recipe := ⟨876,65538,0xd5bc0000f334f78000000000000000000000000000000000000d7208a2f92d8bb1000000000000000000000000000000000000d74b8cd001a9fae00d9023f43f4a53fc00d3f616dd4c8a20600d958b2c1a5e324300d54f36481f034fd00d9cb64bcae521a200d5bc7070b9c712300db30e1174e4569800d7220cfe31acc0d00db8b137e365550900d757be67ab375bc00db954a54721566900cf4b1dd30618b4d000000000000000000000000000000000000d9277cc6e3f984e000000000000000000000000000000000000d97fe3c24768b4b000000000000000000000000000000000000d9b889349b2b9c200d7792785f00979d00d74e564dc2d748100d7f75e5dee0224400d7be500bbf015e900d94f48c4433842300d927c80834095f000d9bc68ae09d0c3e00d981e98c3da526100db1debc3b5b4f2c00d9c8dbd74ff30cb00db1071931885a4800d1721f643d6e411⟩
private def g33 := p33.grid factors row 33 g34
private def v33 := p33.nextRatio factors row 33
private theorem ck33 : p33.check factors row 33 g34 v34 = true := by decide +kernel
private theorem h33 : Suffix factors row 33 g33 v33 :=
  Suffix.extend p33 (by decide) h34 ck33

private def p32 : Recipe := ⟨1167,65538,0xd992d8f93fe979700d94dae8be5a49d400d9b410aaffcc4ad00d965f6dfcb0e94400d9c3aa3d95b4af900d967567c9e9d6c200d9ad1af4eb5ad3100d93b21ded23b20300d9398dc59453a3100d7265687ad56f5700d1cce0274dc5ad100cd3dfb9470ad41f⟩
private def g32 := p32.grid factors row 32 g33
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 g33 v33 = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) h33 ck32

private def p31 : Recipe := ⟨441,69933,0xd7a44117f98792a00d7aa9caf1a6ff0d00d7aec9a3874e72700d5cd25c599378e800d5f9b58ef90f40900d7098cc7a33ec2b2ecdfc8396b05b4f900d1cbce83e3655de00d341048c3759da400dd6280ecd81503e00d935016a3014b3d00dd42002fdeac5f400d913b5a1e7d6f7000dd0cece75539cad00d7b1a1e917d57c200db857cbf723cbcd00d7119b1d197629900d98fb1529904f6000d378c7d1c46ad6400d1551c96b5d0db200c79a6b0acae11d300d7a56ef943e958f00d7abca9064d1b7300d7aff784d1b038c00d5cee19fb1837c800d5fb7169115b2ea00d70a6ab4af64b9b2ecf0a93ed9d47b3800d1cf65acb58f9fe00d342d020a06efb400dd08c952d95823d00d935bcc001ca6da00dbe2adf8a0dd5ba00d914654a1d7a67100db94846e844a71400d7b2cfca623742800db26795f009f27b00d712790a259c20a00d92fc3a176d0c9c00d37a93662d7ff7300cfe6272aba9a28d00c7a706d1e0ef22f⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨744,77967,0xd56ad3cf69fba5d00d570e6366e7fb900000000000000000000d354b6b872fd6bd00d3760fdc1856a760000000000000000000cb54ba2a7d4628500cf0514ae3ea441300dba133a3b368a2400d75dbb0594c1ce600db51b165f4db0d200d714556ce2b6d2a00d9ed89d63aae9ab00d57516d872c78e900d93424b8864fa6200d38c0a43036a40e00d7098980e7e84c700cf9738ce0b927c400cd1ab3db0bec2de00c3a812c7d781c520000000000000000000d56d11887b176ae00d573276d0f7f0260000000000000000000d3576df82313b0600d378d8e6831d3440000000000000000000cb66102e6442d9d00cf0927ed12b0e3800db39f271c74012800d75f8ad9b59bfa900d9fe7d7da8d153600d715d97d3de1eb700d9765f1bb3bb25900d5775a6fdae80e900d7d612b341a3eef00d38ede97b2c329e00d5975e9ea89880100cf9ba2af685cf3b00cbadef1b27a93b200c3acc34a6cc3e06⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨792,83604,0xd308a0b7737768c000000000000000000000000000000000000cfc58e2e2ec81c9000000000000000000000000000000000000c906659b800288600d972269358f489b00d52e2b9fc7a87c700d9164e82ff35e9700d3b98ea3925d23700d77434d25f8c0f000d30cb123f3f029a00d5a13512ac3452400cfeed4b70c3930c00d331a14f752aa0600cb59b7fcc8cc44b00c92a11ec26b143e00bf6220336401503000000000000000000000000000000000000d30b4d8b204b981000000000000000000000000000000000000cfcb465f18c2279000000000000000000000000000000000000c9134d938bed7b900d917e628d4df6f900d530bc7b24dafb800d7a70b7629d30b600d3bd8b07b72b71800d71bfe494a79a0b00d30f632e174da8700d5406b8b9f0323f00cff4bd0ca46590c00d1d95e1aeaa05ab00cb60b25d9334e3c00c7cc64e99a18cc300bf6a1c8b0040dad⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨869,87995,0xd5a0513a746703200d1bc4f5f9736ecd00d52998e2ffef5d600d1316ef08dba88300d3730319c85b92b00cf534f2eb56ad9100d1791bb6b40861a00cd0b1fbc767b78100cdcada2d2a48a0900c59c44837e2d7e000c39777a1961ca8600b9a75081adfabab⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨751,92102,0xcb57ddd009d39ac00cb63df8ee9b353200cb6bc24e737883c00c771b585ee2358100c7bd414b2f8590400c7e84cd4c285c0a00bdb8187de76fa4100c15397e4a66585100c1d336b4ddc9b7900d36692ae857d81d00cf199ebda4a754c00d1e3ac624b3f96000cd6cae0f2c084d200d1167a03da7a84100cb7121aa83e1e3900cdf5b3b41dbaa7800c901ceb799e3f8b00c9dbf2560a0f58500c310a8c2124560a00bf8ce4299e305c100b70beeeec29646b00cb5a76d3f930f8400cb667892d910b0b00cb6e5b5262d5e1400c7762b286cf0c3b00c7c1b6edae52fbf00c7ecc27741532c62ebddddf7303aec3000c159b6c6f8fad7600c1d95597305f09e00d376f8c85bee6ee00cf1b448d4e4ae4e00d1fd490b629bd9000cd6eeb996e1d09800d12709e5ce057ae00cb73baae733f41200cf0d4a5fa3cd7de00c9040988d94aaea00cb09d27504fb1f300c313b8333b9009d00bfb301e410dcd6300b712633e5c850a9⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨760,95587,0xc763c8d7651c90c00c770511fb29363b0000000000000000000c37ce11cde3311600c3cce9f858907ec0000000000000000000bb388b3cd5c9ffe00bd95e731f14fe2400cf983c7aaed9d0600cb3bb8112f3d18d00cf08e50ae2e21be00c98837a7daffc1b00cd2408e7e24172600c7790e61ddd3b4b00c9ffca2b9e43f0f00c5013c1ea47e4ae00c70ab8d2d53fe7500bf32f48da5ac17600bbc8944f1a28c0400b32fe16c82566ea0000000000000000000c76972681a753d800c7760a1148cba1c0000000000000000000c385d3f788ddda100c3d63859842cf660000000000000000000bb5bae73d51630700bda5160d498865100cfac08b9db083a600cb3fb3fc6f29f8100cf17c0d2cfc301100c98d7aebd5dd5b600cd362d91b18f25a00c77ed1cd9f489f900cb12c334c1e70c700c50600594e742d600c7254abdb5dbe5a00bf3b1faae57c51200bbf0e14a2b7cb5300b33c984076dd03f⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨738,97537,0xc3736566092da6c000000000000000000000000000000000000bfb3bce70a7ee7a000000000000000000000000000000000000b7de171e22ddafa00cbb0b4a00e4112f00c74bcca608e86a800cb13747d8dc17da00c5945e19d559e6700c92a7e38d0c806100c37dfad5863dd8a00c7045d3f84b8d5c00c10049a086fff3500c319a56eaf0b7b700bb131412d21b75b00b7f0fa6a018f9b600af10f9f7f09e3db000000000000000000000000000000000000c382c8e690da741000000000000000000000000000000000000bfcd24c9d38bc5b000000000000000000000000000000000000b91efe99ab453cd00cf8dca8d041aa2a00c756dadccbf6cc900cdfa753e9892b1f00c5a2abb60fd0a6800cd1268798b2f62500c38d7b48676a93600c9deb632b95697900c10d58b26a0ea3100c702ebad78bbb6300bb2b5cf74f8fd0300bbc8e0b563df5d000af42551421d0470⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨1844,98491,0xcb9800300c32c2900c3668d04ad3e29200cb0128a60b212c100c1b24ec96c7377c00c9132784106f02400bf9781990ae2f3e00c5d5aec54c71b6700bd07436f3a19b9300c1e02112a55b88f00b5c5c749943d83100b78cb61d57d53ee00ab0dacc8af090d3⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨1087,124680,0xbda1cf6d232c95300bdb44e148ca04f700bdc073aa627139e00b94f9becc871f3e00b9955e3a6078faf00b9bd1da53fcca2d2eaf6f629ba198a2300b30103a4a6a531300b36128ae1cde7fc00c92f1928e40b1c100c351664aa45babd00c72d8dc5f8a310200c13f567c870666900c3f526e07cae1c600bdc8ba3487eb75200c14859feb13dacf00b9d65699be1e14100bbe8692651d8c1700b39c001047928d700b168dfb8069b7ac00a73901b447d81ff⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨277,121394,0xb98b233c9a4f43c00b99bdae20d0cc750000000000000000000b552f63f56ece8500b59c66ffa25479b0000000000000000000abd23260702b16900af2a69353831c2300c50ab0ab5a3c1b500bf24d7d287c021900c3105723be4c6fd00bd1cfd4932f5d9d00bfd43de0fa29b8f00b9a78ddece7398800bd442d9c5287b5400b5cd8fc33574b1000b9137c6deb0b04400afc756977a90f9200ad673241a8f1c3e00a34bc36533795c1⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨316,119395,0xb58b860a6ee3798000000000000000000000000000000000000b17cfe6c4962245000000000000000000000000000000000000a950d8d4e9b5beb00bfe88392ce537f000bb0c667b11898b500bdfc20be265512100b90abdfb733774800bbc03e08522baeb00b59863ca16dd76700b940cd6a9be58af00b1c2f6e2ffa9b7200b51f28f9ace7cef00ab8b959f433cfa900a972ad4aaa45314009f1f2a79f91f6e1⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨354,118350,0xbbd39c1623c347700b5ffef3cf5e0a8600b9ea74c174c592000b5009496eab123400b7b39de96fc05df00b18a2b03de99bf600b53525a397fdae800ad9a962195bf49600b105930de6843c200a5e715709e3feee00a54411203bbb89700995b771674809be⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨301,118914,0xad52d00aa3816fb00ad60c2be37a489e00ad69ebe0acd961900a912fe495cbffcb00a94d0d8327ba99500a96e22602640ad32e9deb3f5db27d1b000a18878a5e4122a300a30fa03151c678100b7c871b6bb6e89c00b1ee8148b51c64000b5da9f4d684814800afe9cb3805990d600b39d2797d575e5e00ad70299a257edc300b117ef2f429334b00a98320699b6cbb200ab9a693c371e9d700a33dc3df75d871c009fef4bb079fd79e0095c7ee592f39355⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨246,119770,0xa9461c36398db9400a9534428b368e130000000000000000000a511d9ff67604e500a54ea0c029c4f6900000000000000000009b58b64f63889dc009dcb46e1d48269a00b3b67cd2a7d780200add631d6249400d00b1c546002ef8f3b00abcf6d3e3fe3c2100af8a589ef25cef800a95c7684c82a79200ad11119274efaf800a577527e5459c8c00a7c3218954432d4009f5fb107a985e9d009d1bf54e486f4030091fc5988fe268d2⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨282,119906,0xa5468187c05716f000000000000000000000000000000000000a131585ef8e2d7f00000000000000000000000000000000000097fff24be5ae96300afa5cf38a6732ed00a9c171ec3127a6600adb459c4b9c290800a7bc0f8034471c900ab7e0cdaec39f5400a550deb5308209700a90d1ca473c26d600a16ae9472cd142c00a3d374e89bbdaa9009b32185065deb3600992a91e18c464d2008dbb7eeda1749f1⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨321,119968,0xab9ae3204a627b100a5b2c72e27e170900a9a8bec1e25af6200a3ad42fe0ba565600a773047424f9e6b00a143ba83c1b12c400a501aa838e4ff4e009d47dffae3f1901009fa838f93a53ac20095761f05311fe76009505541e972fe1400890a91012d39de8⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨266,121029,0x9d1471bd250feaa009d1fe6575a46f32009d276c63fd24de20097b56e99dfef2c3009909145ea6b792b0099237f341417b8e2e8d828b1cd70d71f00912fa3023400c710091a372d826000c200a791cca26b39b6b00a1a45398028ffcc00a59a3df70ae0f28009f988e09185ff1200a35e09b453af3fc009d2c8c98592f590009fcf9ed3042154100993442a7bac0ce5009b4ada07ad43d0b0091ea539108c2318008f8da6ce8a203280085607b4ea718058⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨210,122039,0x9908e1ff48f5477009913a54c11d72aa000000000000000000093b2618efb18b5c009509a7309723e8d000000000000000002e8b1178a2de6c24c008d6556aca33578d00a380406b80da242009d8e00280d5c8b800a185b1a099f2b99009b80b07ee1a1f60009f4c3b2152bd3d200991b2b93f1904da009bc244aa6d84da900952a1ad66cb2adc00976b273353fd9bf008f109f5052daf5d008bc97f923b6414c00818c68977de7d7b⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨242,122148,0x9508684b80250430000000000000000000000000000000000008fe44033e7039300000000000000000000000000000000000008797d01faa71644009f6f6d15959092900997a886f8598ca5009d750ee49f696c200976ef919b4424ba009b4059fce208294009510db283cb19e20097ba600330a9c8b00911ff7dc4b437620093788c03f3247be0089de95634c820050087e4c04ba1efb88007d5f63630b436ed⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨270,122110,0x9b63ef74e2b915700956ca6d078186100099697e300b8e018009361aa327ececd3009736248fd8d42f5009105e774d70a8690093a73c63294bd9d008d04c7c2867cab7008f574486820238700852bc198b4b811a0083af7d93c5aac1c0077b6f0b3b71617c⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨195,123029,0x8bc086079a89c35008bd30f1ebb9ef66008bdf3b8f468f43a00875fea65034c4ed0087a9aae269928880087d3b0bade344212e7d4226dcd9cda97007fed00e45e090300081534b1cc76fe3b00975aab3dea0019500915fc5c2264205d00955c49fa5d3ca6b008f507649333c5fd0093248750b780f9f008be786c4e47a84a008f7e09866356c5a0087ee5b45e12c78f008b0f2861ce7f34700818c152a7b9754f007f54cd7d4a3eba000752d1d81195a7cc⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨148,123827,0x87b01e443c742670087c18fb760b809c0000000000000000000836167b7c70bbb30083aed1037ded061000000000000000002e79d03440830d1bc007d25a2ba60841b400934a9ecaacc222f008d4cffc2a305d8600914a9cab36a6e5d008b3d7087c655472008f16322911b52120087cdc17710de30e008b750c32ce78a150083e2a44d535f68800872c02eeaf57cc5007dbccc514d728e4007b8f2434c17f2fb007155e6b8b877f9a⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨186,123700,0x83b25f24b46117f0000000000000000000000000000000000007f8d99fd0912580000000000000000000000000000000000000775c6b836dd1895008f3c1b050bc61a100893d65875b65026008d3d19e2850cdc300873022e124ff9fd008b0d68ac883efbe0083c01bda5deb69c0087710ffe7fd7cd3007fd728619fd1c64008339b87e5fd029200798c738464c5b050077a8ef6ce16a245006d31d5e6fc4904c⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,123450,0x8b32ddc90a70b3b0085330632395c51400893474e94527027008326dcd2be24bbe00870659affc2f992007fb1ab359e2b7c6008363f4e366f5779007bafd9b0c74999b007f21165a09e394c007500ac686434e7e00737189799d065510067865ae1da64944⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,123992,0x7b73ead27e2ddb8007b829bd87af157d007b8c69c3786ee760077265ee748edef70077614520bd86cbf0077829128e5e6f11006b9a34e6336b1cd006f8e524e0944c5800711140f11e977c50087272368e246c1000812643aea1e62db008525f1c512b638e007f171008d95e2640081eaa13f00c499e007b92e7e8ea10237007f3edf63d4f3bfb0077977e196f244930079c4fd6dfa850c80071403f2cd7630aa006d3324f48e69693005d498faf9325dcd⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,124521,0x775ab9bc4ec9a4e007768bb4a6ca372900000000000000000007315655e020ff40007353fb5d7071e6a000000000000000000067344d7ec27133b006b8c888593e9e5a008310972576600fd007d0ee8dba05369100810e8bfe2efd699007b004af15ef6d4f007dc42b0975f10a60077726613d63a666007b2c23f2afc80fb00737d32f8e55a4220075d5da94d2717b7006d40715864ae107006332e29ba452d2b0053892611b945fca⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,124425,0x734cecb2dfed5190000000000000000000000000000000000006f1f9e09be3364d000000000000000000000000000000000000632f6ad34a4530c007df62528cbcceff0077f33387f914fbd007bf34c04c7d5ee60075d99c1291eb9740079a33c510c5cd6d007357b0c11ef534a007718c5422732b11006f5a8f6de95038e0071c049bcfd306760067cd1480cc726890057be8007a2afc6e00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,124520,0x79cf107df6e8c010073cc32a701953640077cb5cd7aa85d6e0071b2fac9abfbbf000757e508e45cfd56006f3624a3cadfcdd0071f0062f085cba7006b18b3625c808ba006d60a0de8823ef2005f60a0494e5d9630000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,126092,0x69c95792cc3b4f30069e6057801050ee0069f6427945d8bd80065069dd9e9806c50065664152e34232f00659556ff12528d40055b3b834b9ba8ea005b0a68e76a9bd4f005b6cb53828041610075a307000f3255b006f9e27db98201d0007397dbc4efff7d7006d7db1cbb60eb53007145257bb36648d006b00a97c7d1f3c6006d7f5d51f6a380e0065b315ed1049ea800677ce5d3a7d8e7b005ba6d2338512f930000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,128551,0x6571edf52879651006588c07677489ad00000000000000000005f75d659ab167c00061111aa58d01a130000000000000000000514833d32da445e005712b6a43952c4000716775da8eb922a006b6044547ab11da006f565d13b82075100693ca61aadd716d006d0908a183f52a8006597d8f79ad001e006930a0c39f83e9500614622e29e8271a006342c9a52e99b060057b3fff9eff0a040000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,130688,0x612aa5679b9c1a80000000000000000000000000000000000005b3e1d588c0e1670000000000000000000000000000000000004d526e9e5b09292006d26a8e255578c900671ea63712cbb63006b13ab19329fa8c0063f90a0440a238e0067a0e8c85f0c15100613a4b17096c0430063d4642c34a8184005bceb94e149fd0a005f071d33d6ddd5400534869e2a90b7880000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,132659,0x67d0df672b06b9c0061c13402e71e02a0065ab73f1ff32a3a005f83b85261fe1c300633aa9340133e1a005bce83b736558a2005f52344a7c1cefd005718f340052b1d00059759e2717a61d4004994967ac0e4e2e0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling21 : ℕ := 7286027676050217016666214088372961932990749290747963408831
theorem bound21 : Shared factors (atLoad row 21) ceiling21 :=
  h0.shared (n := 21) (by decide) ceiling21 (by decide +kernel)

def ceiling22 : ℕ := 8299198954585225525782590295062162017875585305155002620000
theorem bound22 : Shared factors (atLoad row 22) ceiling22 :=
  h0.shared (n := 22) (by decide) ceiling22 (by decide +kernel)

def ceiling23 : ℕ := 9405779877433265003978454974735615700091391457916384952670
theorem bound23 : Shared factors (atLoad row 23) ceiling23 :=
  h0.shared (n := 23) (by decide) ceiling23 (by decide +kernel)

def ceiling24 : ℕ := 10610999787609182591203335030659371855786556776243069434461
theorem bound24 : Shared factors (atLoad row 24) ceiling24 :=
  h0.shared (n := 24) (by decide) ceiling24 (by decide +kernel)

#print axioms bound21
end Fast.ShareR34K0N24
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
