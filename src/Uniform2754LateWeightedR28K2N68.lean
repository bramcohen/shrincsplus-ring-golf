import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K2N68

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,68,28⟩
def factors := Factors.ofNum 4261 5115 4417

private def p28 : Recipe := ⟨0,65537,0xcf919c87328b6d800cf414a05c20924700d1919c87328b6d800d1414a05c20924700d3919c87328b6d800d3414a05c20924700d5919c87328b6d800d5414a05c20924700d7919c87328b6d800d7414a05c20924700d9919c87328b6d800d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨36,65538,0xd713b627d35b57c00d7146c0fe3fa71000d714e38876b042800d75323064f5349100d758d0db916f7fa00d75c0d3b5f18af800d730326762d7b7700d75e0230a95d31a00d776df75951046000d94e6914731392c00d5442c914b7a66400d9b8dc809a9041400d5aaff5c0039cb400db20533543bb10500d71534ed874753e00db73e2fb8c3720400d75e1ae374f1f8100dbcc4ca1644d25000d786170e9a7eefd00dbbc768e8778ffb00d1bde0db557ca9b00d710436c300ec7400d710f95440ade0800d71170ccd363b1f00d74e9d6c903b99100d7544b41d257cfa00d75787a1a000ff800d72a5fa78fa210300d7582f70d6278a500d7710cb5c1da9ec00d5c7db2155cc52300d540488151a308500d72c8a6206a7ce000d5a5cc5e9c24eea00d7891a83beb943800d711c231e3fac3600d7faa45979173a200d7599549b5da48100d937871921868b400d780444ec74948a00d918e316e3c2dec00d183aa090ab555a⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨57,65538,0xd7541b98385ee2100d755c4fec6794a80000000000000000000d722549ada2d83900d72a1323bb10f920000000000000000000d3aa562f3506db800d5198b1c0925c1a00db61cec24fb53c800d743c826786be0400db7aa263aa75d6400d757fd3d442527600db84769ed776c8800d756e794546d5a000db708e38a3741e800d72f0a8156239ff00db1a830127b0cea00d5488f68f1b780000d724a536e92740700cf83b33c91cf72e0000000000000000000d749a94dfbd329d00d74b4d9a19221620000000000000000000d71684d2d242d7e00d71e2c282797d510000000000000000000d37561815a7cb5e00d3fc565d2120f5b00d7e849348aa1f8c00d73b7d29eaef82200d905ab1a529117200d74ea6ac4749c6b00d90ce9f3e82cb0a00d74c6cb5955cceb00d7ff8e6891687af00d72314ccbcf0c5900d78794e6190763a00d52ca2f8f68591d00d384dab22d26faa00cd898670a9e067d⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨45,69846,0xd5d35ddd8e431f0000000000000000000000000000000000000d5387e2ceae39c8000000000000000000000000000000000000d1a25138979069e00db6d6693b0f551200d73f3ed41dbbb9a00db4fc252967d30e00d720ebf6056c7e400db1fa7c8307463700d5d6603a622ce0d00d9b8d234d385edb00d542a86c78493b500d905a8e4a222d5200d30bd2de22a93f700d3c90bd5fa5060200cb8547789a2c3f5000000000000000000000000000000000000d5b188ff5db3f07000000000000000000000000000000000000d516a68a49c2417000000000000000000000000000000000000d12fd19c9dd7a0d00d7fd02e97e495d900d72f505d8d18f4900d7d51b89b3c8c8a00d7105c26419ceb300d792fb9a21076ac00d5b47547acc5f5200d735e3ecafa1aa500d5207b8b7c6db7400d56fbdd8641188b00d19f254f3cf86f900d1316b76a41381b00c9a4243a0923d94⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨171,77141,0xd74ec4f7064183d00d56ee4ca52a2ab000d7184d7133c89c500d526849200745b000d5af060ea5ef82300d398d4d9f48e5b600d524ae06c3a5ce700d1c598ffc7fa81800d328adb44c0da0000cdec8166295acc900cd5a74254c3c0be00c5c9a3ecf0cff23⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨389,82513,0xd1336d2e819302400d13aa8f2fab62f400d13f692315af38d00cf01193551c659a00cf212b52e031a4300cf337155e405f1400c7860eb540744f300c9dbeda44a0264800cb3a31840ca13dc00d7a5888806ef21500d359b42db014e3200d741dd65ac37d5100d300f3fd82a1d2a00d5b8318c98fa11600d142a5b7bd0c9f100d3febaedda42c5300cf3f09d5838ab6400d1984687683554300cb68d8abe9acb2d00cb2293c6542a06c00c1cfe033ee40a3e00d1312e9971ca9a600d1386a5deaedc7700d13d2a8e05e6d0e00cdfd26e30e549de00cf1ea58f159599800cf30eb921969e6900c776f53b88adb1c00c9d460e76e1f15c00cb366b259eaf96600d5291304bcf90f400d357805ede8e08800d3c7db0487d0d2000d1fe96cfef9b7b200d338eba3c4acdf300d1406722ad4437200d16d7deb0c365ae00cf3c8411b8eeaba00cf270654ab42ba600cb65124d7bbb0b700c78b9abea8ed73800c1bdba424c4b0d9⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨446,86165,0xcdc480298dba6bb00cdce5e8cc4d20c20000000000000000000cb7879c7f1d6b0f00cba27b2466b56c50000000000000000000c5513b7004e5bcb00c74aa4703a8baeb00d556f9888d7074d00d1149ac6f9dcf4100d3f59652509434700cf892aecab2a89e00d347a7b8c7aa89f00cdd536c5e5207ef00d16e533a7f9bbb600cbbe4fba89494e000cf21dd57ee5a00100c7cd82283c6ca3a00c752b7ad1a713ec00bf23cf3a14ee4050000000000000000000cdbcf8c6950e80000cdc6c9e04801ff90000000000000000000cb6fab5499f919300cb9978eb9c99e4f0000000000000000000c5349809b76c5a200c73b29149ed381300d1e4e168d26bcdd00d110dd0c668427700d1645547fd6f2e800cf838e6995e01e100cfd31c03dfbc84500cdcd990bfa2f8e400cf0691abb49d9a900cbb52ca795c579800cba227a986b4cee00c7bd50a1505c31400c3d74ef8acd59ad00bde623b9ac8c071⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨483,88270,0xcb41f2b348ef8a8000000000000000000000000000000000000c90fc783da95869000000000000000000000000000000000000c329537d636eaa200d1feaec0ad4cba500cd981144229f74100d16cbc47f8d045500cd1b00606c16d7700cfcfef33f1c039400cb477904c6dffa800cdf68e7dcd1ca8f00c9286f3919e58d600cb78e672e53e2ad00c3ffec160d52e8200c3a897d04b73b6d00bb3f6e412a48f6a000000000000000000000000000000000000cb385eee824890d000000000000000000000000000000000000c904758b62a015a000000000000000000000000000000000000c305b0f2eb04b0300cf6994a06ff5fe600cd8eb62e2564a1000cf03906b166f01d00cd13ee1a77cae2100cd4b4310117639800cb3dd36d936757d00cb68df927759f9700c91cd1527dfa2b800c91077f0a52083400c3d846aff61468c00c128c9c176f77f500b9fa59d8423023e⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨420,89960,0xcbfde5ee01a5fe200cb131223684298e00cb66eece1de767900c9738658f1593b000c9bd56a39fc164100c79abb0705b507200c7cfd88c17f28ae00c55229bae4919c300c540743fe9bd71e00bfaaa80be136c8c00bd63b16fa27618800b5c1db68e6d7ee4⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨298,91982,0xc3d310388abc83a00c3e198f5acc2d1b00c3eb24a26de74cc00c12beab664eec1e00c15bbc35d5a31ae00c176fb3fad3ea4386b96838aa7a96af000bb9ca7a3f2d2d0f00bd105d5bd46276d00cbca53061ff5a8c00c768031cc91122f00cb3761cbe64a65200c5d79ffe1c5d45200c96fa0b8230a91900c3f1a57e685384300c7622abd9d8875900c188455ba74c44200c3a7fe2a1bf451100bd38c7b06034cb900bb8dab8970ff29400b35226d2f6a49bf00c3dd241ff50185e00c3ebacdd1707d4000c3f53889d82c4f000c13511246a5d8e400c164e2a3db11e7300c18021adb2ad70986b99e8c2c6f1c50400bbaefcf8cdd289200bd19880641e252f00cddc4896f56641000c76e94bf57479a500cd439558eba87f800c5e056529ea372f00cb7e087c5a2a13a00c3fbb965d29886800c9700b7a5b9cb6700c1916bc9acbb10600c5b89b57b25cbbc00bd41f25acdb4a7a00bd9d40aa2bb4a8d00b36e2b438c14006⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨623,93543,0xc11bea73ebec47400c12416aa81cc7ad0000000000000000000bd809c33d66356b00bdb88d96733a04b0000000000000000000b73747ffa0baa6900b924a5dfd09fcdb00c91c2412a5aacd600c3bb50e685aba4d00c77c0d9a4338aa700c31dd51606c5c6800c5bb15a9b6187db00c129c73bb208bf300c3ae5994cf41b8600bdddce0f0806ce100c119aa94a2e424300b9960d022cc27e800b91a36c875bdf6600afbafa81fc6fe300000000000000000000c129527e7e0bc4e00c1319c8991b36010000000000000000000bd9a4ed1c7f2eb900bdd2fbff95df57a0000000000000000000b77ac5bf0d53a9200b9466d8ca41324700cb27465c80b8a6900c3cc5af8ee4ddec00c98af202b6aafb000c3295cc442993f700c7cc725b048323500c137616d72ad4be00c5bf36876c00c3900bdf8b3a2f59f9d500c324b40bc5e624d00b9b98f0d169640200bb2545be009b10000b1191d7b86a531f⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨706,93930,0xbd62761e3c5645a000000000000000000000000000000000000bb05e5a780d3929000000000000000000000000000000000000b50f6729d9c2bcc00c5589f225dc5d3d00c10c5fb9c0d1c8500c3cbf29a650570700bf59cd4af8851e800c30cd62254b08f100bd6a2e5694f911b00c10826792576b6700bb23c3292c8ad7000bd61ed529c52fac00b5c7532632f9f4800b5648ea2119b94300abf7c3907b840bf000000000000000000000000000000000000bd7e95824035a13000000000000000000000000000000000000bb2230a6c560a57000000000000000000000000000000000000b55897c73cea45800c766201eae827c400c11d56b008b30c700c5ddf87401cace900bf71454059c5cca00c5175ee65d121a300bd868fa6672345000c312803b14b685400bb40f8e8ba876e600bf6fcba741031b200b70b751985fffe300b7728758db5c34d00ad5a764dbc78702⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨786,93909,0xc3b23c5ccdbf7a000bd645c31067dc1400c321c88c81ab36300bbcebf8b5bc55df00c15227bfc8177ff00b9ea75616d53a7b00bf48ab73f46e4bc00b78af4c13bdd9b200bba69266353abd700b32769abeadca9300b3a29ee7775924000a97f19fd2230570⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨479,98744,0xb743da5a3e6b01900b74d9f44dec81e500b75409cca91f90b00b3a25fd0c0cefd800b3ded05032bd4f600b500a02a6cfe9c986ad37d5949f79ec100af36603c6dff20d00af9581bf212c61f00bf9a238facc34da00bb18ff8ac89435a00bf04537904a68f400b9587c29223658700bd215554cfa69b600b75868d82d10a5f00bb0c14e2bef543800b50b8d5489e474b00b74ae9cc46a58b500afcfba4c389e50f00af73d0d76bfcc4200a71f2329b529d9a⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨326,99612,0xb3a2a647e0dbbe400b3addd8e41729360000000000000000000b11e285eb19080800b143164fba44d8f0000000000000000000a9f33801c6c742600abbaca35f44ad6e00bd0950834a119f200b7660fcf017cb7100bb4e790fbfc277c00b5b49b1a7cf123700b9739f03d5e75f100b3b5ab9eac2293f00b75e7f8692e4da000b15ba0f75d7aefa00b3ced2a7af79b7800ad3050f5ea695f700abf4e4bd177a5b800a36b68a33928b10⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨379,99741,0xb115bd44821a48c000000000000000000000000000000000000ad95b68f1101e4d000000000000000000000000000000000000a7ae9a0fbfa0ef300b9581c8dd0ba9fc00b3cc82c4a36af9600b7b1e15a2ab499100b31929d8a383d6800b5e3c9b483739f100b11b43d2bf49e7100b3cac15c0491abd00adbec8cbb823d0800b12e444c530beed00a95bcee811c0b2600a93f1112cb2ba1d009fa1bccffdc8d45⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨455,100093,0xb5c4185436110bd00b12b53ace7b15ec00b51bb007d4d66b500af6b80a7ff3073e00b339893a25f92a800ad69819f203bd3300b122c59fcd8214300ab0fe71ba44a25800ad6965d87530d7100a568198eece5de700a574ed732d117ad009bb30cfe74b8209⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨322,101344,0xa9a4e17f3e6be0f00a9b1ac525f81c2d00a9ba13220b024af00a7038316c366d4400a729f5f7705260700a73fde4dcfcb9f8869f627db513a79f900a16aabb11ca0d4c00a1da24625a8980000b328fc7e106cf2c00ad830214d9dc7cd00b16f1244ed89b0100abcdbc535f8db5400af8c690d3b70a9900a9bfcc775c60f4900ad62c2ff28f927700a74dc5275c949d700a99f47034e8617600a30f2e89e8a4b0c00a1be10ba9971f190099463762fb70ad0⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨295,102340,0xa70c2617eaf503c00a713748d1d9cb440000000000000000000a35f2257d4ec41e00a38d966a4556b7900000000000000000009d2ac51d10d90c8009f06891409c801100af7b2a1908eb04d00a9e84be6ee0a18400add0e0399dbc8d400a921464bef8809200abf4e443509d6f900a7188a4dcfa90bb00a9c815f6b04a13e00a3ac796cd277c9b00a720911ff3a3235009f679aa78874e69009f36e952adfaf350095af4a1a96c3226⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨355,102499,0xa36016e1950e92b0000000000000000000000000000000000009ff11ad86c925cb0000000000000000000000000000000000009b05260ed03106400abe5191a8d653fb00a735f0757ce124700ab296ffda0fe83400a56fd73f78c108c00a941f62fc2e965a00a367376b077beb600a727e8d14f2b60000a11228e13cda80700a379e09b8d4c396009ba0f95f768ec1f009b8ff4c400a75030091f9c214abbc6a9⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102720,0xa93ac575cfc61e700a38e718b8bc15dc00a780e68e36cefe300a1d752fdcc9477c00a59e422c5c54777009fc83d220a3dd6200a376552016772d2009d4e8bf74acd7c3009fc73bafd35fa0c0097b815440713e520097d9764e122a9fb008def1ffc8ec7527⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103439,0x9d0c2d31374083b009d13e792ef90209009d190fd8b214fe900994bf331ee9fab70099799406964e9c40099935f70d1d56270091bde38aef79df90093dc80a88e62d9300952dc512b0bfe9400a593df5d6047003009ffdcd5c4371ab500a3e93a3e56bf690009f2a0a3eb945c5400a3035021107493a009d1c7a2c19be794009fc8b5e50ca2b0e0099a3955daf54573009d09e504a56d4f20095560e6001ed3eb00950be1d938e2cb6008b755dbf63dd66a⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103713,0x9957e5630243c78009960e2bc0425e9c000000000000000000095c6d42e3ebb66d0095ff3cc35fef3ae00000000000000000008f82bbf9e1bd44e00915d93aaca6a8a500a1f8c909557de87009d3e3d1494beb4c00a13195d88052f2a009b7481d19363485009f46114e719db270099670b878820c6b009d26e915bd80b7b00971212e62eb38a5009975dc0af4351720091d28ae70f8aca600917b3f16b6e3fec0087fa3e9a26e2760⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103168,0x95b44fc8f7db0e00000000000000000000000000000000000009331d6bf9ed3eb60000000000000000000000000000000000008d14e5333b1f4d5009f345e3edd5e9630099850a22fce9176009d773692d18b1ce0097ca3cce74540f8009b937f4cd1a129e0095bd04c9caa2edb0099707e28a67bf170093514f407ac06a40095d1939a2515959008ded74f4c0f7f2a008d515f2542c4c23008112e7835783bc9⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103103,0x9b6dbae090cc7dc0095ccffb58a87b2f0099bc3586705100000950ea0e01f2516e0097d94196b8a0abe0093022bae86be9470095a38eaf7f52927008f6c425a9219ed20091df06bd0b9543600895bd2ffef9e05700858537c56922bf70079890d3bb43bdf2⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,104432,0x8df8e9d1cb7cb16008f0864b1ffd26ed008f0f26e418cc84d0089f433e54f6428d008b3827c81fa7116008b56b4acf3b2aa6007fc938e48e4d36200850a362183e71c200856b2bc52be38980097a7e2274dbf69e009309b62d2e341660095f90e4d76714350091308006365662b009502d000668aaf8008f13c1cfae0bb020091aa1e918f0872c008b6a018a20b6417008d9a5f84269a4810085a47e2a072cf50007d6e995fef66e8b00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,106434,0x8b08d51691628aa008b13f3c782e0cc70000000000000000000870818b472f3ab0008746ae8f2583eaa00000000000000000007b5866303c03b47008112824931bc14e0093cf770997de7aa008f2037ff547fd6200930e792556659b7008d42e21851bc24c00910e8ba470b6e49008b1b56fc2288138008db79286bea7b7900876d4d417280f510089c2540034ebf220081b2299debd37100000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,107750,0x87164a216c8722b000000000000000000000000000000000000832a36a40fb63040000000000000000000000000000000000007763223815b4cc0008fe641ee31b3705008b2cd334dc5c28e008f1854850a49b9200894cc30302f92a6008d14d4556b00b3b00871f6af768ae80b0089bd3f800c1fb660083657ff59d3b26e0085c5c20408a430d007d482b4ba5665280000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,108830,0x8bf05f7809846db008731c7ff875aec2008b1ab27af39d19300854d66d2a063760008911532f1dac2fc008316edb032919bf0085a3c79fa18a1f1007f335f3ec94398e00817445a81a0f2e40073a88ddc9bca66d0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 2708669306371382608613537262291006025684289756426066790687736855

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K2N68
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
