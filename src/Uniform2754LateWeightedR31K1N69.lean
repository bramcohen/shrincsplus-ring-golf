import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K1N69

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,69,31⟩
def factors := Factors.ofNum 4259 5102 4413

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d34078fafb9968f00d34078fafb9968f00d34078fafb9968f00d54078fafb9968f00d54078fafb9968f00d54078fafb9968f00d74078fafb9968f00d74078fafb9968f00d74078fafb9968f00cf909739ba7fc3200cf4078fafb9968f00d1909739ba7fc3200d14078fafb9968f00d3909739ba7fc3200d34078fafb9968f00d5909739ba7fc3200d54078fafb9968f00d7909739ba7fc3200d74078fafb9968f00d9909739ba7fc3200d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨44,65538,0xd5d5507d9b9c70800d5d60ee110088a10000000000000000000d72fdc5b1921af800d73270671e1868a0000000000000000000d752d577fb4dba800d766a54d7813fda00d9114e87e3048b600d5099642c67ad6400d96ccfd763c52b000d562a71d4cfd13f00d9e67d5d81cbcf200d5d69096ed3ead400db439dbe7cb3b2c00d734133eb3b63cc00dba704f59a3c75300d772c54ea42d8dc00dbc6e2d20b2210c00d315e59a9b0bcf10000000000000000000d71f5fd7e7a3e9900d71fd66af875fcc0000000000000000000d773d636670543a00d7770c5edfb41580000000000000000000d79d0c906fc583a00d7b5ba117b90f8600d57369fac13debf00d5457428fb3359700d5efb8eb2c8de4600d5b27eccaa8862000d74a641d091d3e200d7202733ac6b64400d7b6f915342d75000d779161528310d100d91d06fe91f287500d7c4d46ef15f4fc00d91f356498052c900d3296bcd164c3e4⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨56,65538,0xd73a2d1f0b4731e000000000000000000000000000000000000d71b56a0f41199f000000000000000000000000000000000000d520ce8acab87b700db368683e74515600d71d834f5a8b1da00db51fbb58049dff00d734cfb21e0f02d00db6212099bbb59b00d73b232eb8b8c1700db5911482dcd80000d71faa6fbbf270d00db13b37c43d30df00d54beb87c44aab300d7537c1dbc3559100cfa43711cf84de4000000000000000000000000000000000000d780b653cfd9424000000000000000000000000000000000000d75a7f0d04ff608000000000000000000000000000000000000d55d77bb6fe0c2b00d7ab0bd33a75a4900d75de36fd2c55f000d7d16aa47cea6f500d77a5b7f1006b4800d7e84c0c3c4375b00d781e8d2970415f00d7dcf530e22275400d75fe2f1363790300d77c520073a3f4200d5932b770b3eb9f00d3be181a58c2f8400cff11b0ef93dd5a⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨162,68748,0xd7ca057072a7c4f00d76517d4931b6cd00d7ab8b8e684d48b00d747a6a4f75461b00d7751cb3cb1204000d70f629f47f12dc00d724beadb386eb800d57cd8e81b7f03e00d565202a29bc74800d34443b176b867000d1315a1244c36b200cbc572b9cf10cca⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨350,75601,0xd50d3c6346caefa00d512099ab371b7000d51530eb2575f7500d31a16493d482dd00d335039ece7e49100d3445b59203bb9200cd1638231a9c95000cf440da186027bc00cfa86e7d08063b200db14c2df50fdebc00d5d50c9808e9a1900d9d0ebe1cd9bbbd00d5824d4cf47da8900d9668827abc767900d51756efb2fde3400d7e5c414748e7c400d34e17be4dc4b1d00d5e9bf620484b1500cfe5dd2dd4de24100cfea8f15613057c00c747acfcd5aa10d00d50b4760cb1f31a00d510149837c5f9100d5133be8a9ca39500d31778d9410289500d332662ed238a4900d341bde923f614900cd0bcf97315a45200cf3ed95b916153c00cfa33a37136513400d782c0381af651400d5d1ffd208d562f00d74609d0396b6da00d57fc199601622400d5f84793d7ae3cd00d51561ed375225500d557157e20fbfc500d34b7a4e517f0d500d35ae41c20011f000cfe0a8e7e03cfc200cd446798bea4e5000c734be0ada49d72⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨514,80492,0xd1d9ecee630cd2200d1e1fbbc2261e680000000000000000000cfcb9a0d8f809c900cff42de0ff999190000000000000000000c9c638ce591bbb300cbbbc35b08c911100d92015d7be6410100d3dd0f2cdc9ea9b00d7c586a7444d3b000d36f0f7969670bb00d7449b790579c2700d1e78db2049772000d594aa3767e281300d1077520363be3200d36db2aaa322f6e00cd350d63805611200cbcd369197b51aa00c39dbd0b3ee68760000000000000000000d1d20e9987eb40d00d1da11d14f757420000000000000000000cfc1377759557ad00cfe9959f7deeda60000000000000000000c99e7f1ca3cc29e00cba64c254d1718c00d59451272f6ede300d3d67b6ce2167c500d53f91eec74ee4200d369bd1a9bfb47e00d3cac309818f62700d1df9be27ffaf0800d31f3f0b539c09300d10217f83a05f7b00d1048e226d8406000cd29d436043e0b000c93db4f24de7aae00c351179c84fcd71⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨486,84027,0xcf767aa23f5a29f000000000000000000000000000000000000cd5996738bf4d68000000000000000000000000000000000000c78e44e2357f98800d5ffd8cf376fec800d1a105ea0e6b36100d58117e4fa934f800d131b42531e339700d5048403d066f6c00cf7bd01482015ca00d32dfbe1f051a2400cd73d83d964df8300cfe70f4613e1cf200c956c3368492a8f00c92328a5b4dceae00bfb88f8e6961da2000000000000000000000000000000000000cf6b21c6fa88ec5000000000000000000000000000000000000cd4b0f793310110000000000000000000000000000000000000c75c7602765e4ec00d3683bf418e384800d1973a1a1390d1700d310479e2c5f16a00d129e1bb47973e800d1719738741b91d00cf70650dfd09d5100cfaebeb2b92b6c100cd64fa5f0b6e1f900cd5d4f1d2eb7eca00c93b15014357e9e00c593c83e62237f600bf5af9eb1786565⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨414,87115,0xd11d9acaf1f918600cf394358b6be75d00cf9fa91dc50fd2c00cdb640252167e4900cf0c04dc7799da600cbfa3f225bf824f00cd22b84fa4416ff00c9b5619437e2f1a00c9a1bd36877529400c51bec2a6a8758000c1e013d779a51ca00bb3262b88e9b6e5⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨280,90179,0xc92a7188c9fd2c500c93366891ad27f100c9394883607112c00c588882f2c1e0fa00c5c66160e9a609000c5e99eeaaabbcac88bde940e40d200b500c113227aa863e4000c16b0660973264700d1146cea8c4993500cbb5c8fb204e5fd00cf7f516de71974600cb24fc21d026f4900cdcf31bbe2c841100c93d4a8691a589000cbc8c809b893c1000c5fffba947a876f00c9173742592307a00c1a0d0809351dc500c10f594451e362300b7d3eb59699fa6b00c92b2f11ff897da00c9342412505ed0700c93a060c95fd64200c589e8b9a51546d00c5c7c1eb629d40500c5eaff7523b301f88bdf1ba24a41c72600c1148b8410bc3b700c16c6f69ff8abbd00cf60818969eaa0500cbb6b54d1a0d27300cdebc7e889443eb00cb259c3945b307c00cd2a9f01d2407d600c93e080fc731da500cb2965e3178a1ea00c700ae19e04fd7300c77376d008c578600c1a23989fbaa33b00bf65b08a8aa733a00b7d86385398d091⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨382,92456,0xc5712548cc024a100c57b76d18843b1b0000000000000000000c1fc098b4adca1400c32261d48bcacae0000000000000000000bbae2739994e10600bd87f4fb49221ae00cd6536fe0c26b5f00c918031ec085bc400cbe3833313714fb00c76d9fced9cf2ae00cb1da9314409a8400c582a4e1354fa0d00c9193032be645e100c33a972825ee0bb00c57552832fdd8ed00bf0f7e4faac5eda00bd8b9bb7948dff700b54821179468c580000000000000000000c57aeeffb07c68f00c58544ea7961a770000000000000000000c306c5354b130cf00c32b3065e7a9b950000000000000000000bbcbc5d5b6bd5f900bd9b2a218e142aa00cf9114eedec4b6d00c91e93fcde515d100cf0f71cfd49245000c7764061511c26a00cd40bda840d497d00c58c75f698470a500cb3bb80df9a5d1800c3436eb12d5f25900c7a32ad52c0e54000bf193aea4f8acf000bfbc30a6efdc2f700b540ea847253ec9⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨797,93278,0xc1d21105e0e7694000000000000000000000000000000000000bf5c5e8fa96bebe000000000000000000000000000000000000b976d2a2c51292700c9bbfc6e49ed8fe00c55ac14ace5170d00c92a68f78c3c73000c3c22ed7924456f00c75fbc47aa5dee900c1dbfb35baff65d00c55ca87bf8fd9e700bf836636d5019f000c1d876f3dbfe1df00bb3377e3a3746f400b9f978775b7a8f400b15eb3c5147e5c0000000000000000000000000000000000000c1ebe48fd9b5f85000000000000000000000000000000000000bf75eccd960a95c000000000000000000000000000000000000b9b3f39adf358ad00cbf2823e1521ac600c56af3490b441c300cb4f0e3b72851f500c3d81e9384f94e400c98aedf6b759d7600c1f5f7f795ee11500c787796cb26143700bf9d70948eff03e00c5093e07b72911500bb55e8da754354400bd1bc59941e336200b1ca71e41a47225⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨880,93488,0xc932fa071c1d62500c1cadd650f9125c00c79ba93ae90258a00c12a9c42d4da9dc00c5e32d838c90c4500bf3d453c3fbb38600c3d8e4fdbe285bb00bbffbe5c1009e8c00c13347e46bdf67d00b77fadee29de74d00b9388bce6b1a79400af0176743bed1ab⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨535,98528,0xbba3598f1dcabc500bbaff89e260be2f00bbb842af49c14c600b910079b9d3d27d00b9372609dc3828200b94d701fdd9f9ca00b19bc60113f885c00b3986aa5993b81f00b509f4f567ab62a00c507624c8120f4c00bf6a12b7ea6d85500c34f1b3724cb0cb00bdbcde7fec94cf300c175571f8b9a3e000bbbde86f49d7cb400bf5ae2e0e291e3800b95b950083fbdd500bbae48530f4528500b52fbf5ce734fba00b3ea84f2cd904df00ab830b9aef3ffb4⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨329,99446,0xb9101ef71df75ff00b917608b103b1e40000000000000000000b575f929cca5f0300b5a5e094f5ebd1e0000000000000000000af4b12cc8dccaaa00b1246918bdb105600c156aaa2bb1fd7900bbcf37fdf90c8c800bfb0c428c424fb300bb1af5ad892992100bde1ee2feab444900b91c6d278b41c5900bbc7f4baea4d8b100b5c5b585b1398df00b92eb310ac1974400b190933a0696c5400b14ed386a0bd34d00a7e5f8ae027b442⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨384,99575,0xb56a9adb26fb86e000000000000000000000000000000000000b30a3aaad300756000000000000000000000000000000000000ad1dfee5274becb00bdbe3d7ae361f2b00b92b10781156ee200bd19d9e12622c7e00b76dee5c5c04d0900bb3b0bdefd8fae800b571c64c142deea00b92bbeff14343fa00b324f026dd657d400b58d2409726af4c00adcc597fc939c3400ada995b4cdcf46000a518732747ceb0e⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨459,99920,0xbb2666481d9683100b586692f80db9bc00b9722df5cd2be8600b3db1d7d333dcc000b79a2b4d10bec0c00b1d9fa2a14e967a00b57db4dad25d10c00af663cc77c2a04900b1dd13dd97173a900a9def428a11a7dd00a9f2d6208f13bb900a124abeff398866⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨329,101169,0xaf1509eb19f98e800af1d6cc20d9ac9200af22eebdabac16a00ab5745ce27ca18800ab89edff21296fa00aba6cb185761c2388a3d756a150a8dd600a5e29255f85b3ea00a73b6ae61dbb2bb00b7845cc7152c01500b1fac54797e036600b5e0ecd98d9e3d700b12ef1c717c67a700b504552ab0ccb6d00af26af5a50b61a600b1d385ab7d061f600abb91bf3b7922ac00af131997c90b5e200a768c96d9e3729100a729209dc8fe515009db4d5d097ce580⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨300,102178,0xab6239a6190374b00ab6bd4b54e103b30000000000000000000a7d1c0283454ba700a907880f7d850020000000000000000000a18d8abda4172a000a35d829362c2bec00b3f1eedb6c8110500af40fd98eb42f3f00b331c658ee1ad4200ad7d0a0ad9911c400b14a32a6c0a9d7500ab728400b98bbf600af2d80ee7a458c800a91be9bdc9a6e6f00ab7f03add0667dc00a3dea2bfa6c7ad300a39ebdc1bbab535009b20e2a95936cf9⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨359,102359,0xa7d28ba096a199c000000000000000000000000000000000000a54a62afe0196a80000000000000000000000000000000000009f5c67b0a29707200b13fd71f0725d1400ab9916f82d36a4500af88cd5004c426b00a9e64b5dd09178300ada9fb1113c81cf00a7dbf126447a6cd00ab886190c733f4800a56c3e003e6b32100a7f681112084e0b00a115f9ab4e9653a00a10bc60f2e8923e009754218565a4d33⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨428,102605,0xada0cba2b7276a700a907feafe1f0bbe00abfe48adca864c700a738b2e342c1c4800ab1307d3bb9858d00a52f435a1290c2d00a7f1fdd4b7aedb400a1bde92604a9d0900a52fa1f71626d3f009d26b2a249a73a8009d3f47b1f2c8ac800936c9a8eaa3e3fb⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨299,103670,0xa16324f85a9295f00a16de02ddf38ba800a174ec77af44e20009db08ba4b27a236009def999ba27ac3e009f09c38a21c660488972ccec99d64cae00992e1645c0789fe0099895012f325e7e00ab10dac1acc749d00a554ab90421f84800a949d1090857b1f00a38d8fc947b33fa00a75ca4c7b1cc25300a179b9b792258d100a532344b58ce5e2009f1529bb774780a00a162cd5bc88db3b0099c124cb81147bb009987704075766e80091167c18c762c4c⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨276,104455,0x9dc93bd2da90710009dd58a4d25114f100000000000000000009b28c5e486f86f0009b4f248c848f3d100000000000000000009501304536f13860095bc6beaf75030600a75d28cf09ec72300a1af75dc6e65c5a00a5a3b1e9d2a43b9009ff56331ccaa38f00a3bc05f381d4ba6009dde1ab58f23fab00a18e1749e337aa7009b68a571c0a3fd2009df338dc9eef1ce00972e25d5dd094b20097149472a02d0f3008d75ee152d0aa8b⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨333,104434,0x9b2fdb56fd9f03600000000000000000000000000000000000097a99e1e0bc43bc00000000000000000000000000000000000091c73ebb5e434ae00a3c1ed394275a06009f1428d8fb3863700a30ef2d7f7d1c4c009d420f208cd0ef300a1208c2514ce3d1009b35e7292c8ab35009f059812bd756480097d4435262178ea009b4b79cbe4c7c820093657d2fab7477700936a6723d54b89c0089bfa0e0506f416⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104534,0xa126e8160a0d816009b66fb1c210b4b4009f629bf1f6343920099a1cd7e839cd9a009d7802d0df508f000978f25fef127f18009b4fbc0beee97eb00952292be431dfd5009796704d11aa4ff008f83c4fd2c5ad4c008fb57acf31168dc0085c4964f948654d⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105176,0x93dd6084cc1971e0093eae6296bea6ee0093f3ec49d1ac48a009126b6a0d9b76ff00914e581b287d0a0009164bf8de82c98600899651b1370c08f008baa93a46e2198c008d0d419de8cb86f009d7f6fe970f3ec10097d19b64ec3cad9009bc92cd3dd164db00970c1a60e0b796b0099de1c76b591bff0093f9e6206324cbf0097a0dfdf3c28241009172d4013327d4e0093e557f421da828008d30c0f494ad0de008bfbc0604678128008358f0587b18bff⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105385,0x9128ac8badd9de8009130a1377ef10b900000000000000000008d7d7760a0c59b1008daef2b9a0b897b00000000000000000008705eccb64ce3ac00890d8fe897550050099d65b308d9bcc500951cdddb26293d3009917cb26617c9cc009347bc02ef5d8c600972560a8e6682a90091361421a163109009504b730f83e55f008dcf503b2e2c4af00914287dfa96786c0089753b6debc34b00087ded6572e3fc0c007b88fb4c5abc710⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105219,0x8d66e4fa939263600000000000000000000000000000000000089ddb81337ec5e200000000000000000000000000000000000083272c61da48746009715edf6c3023b3009150789ddeb95ea00954b353038399ec008f83f85f1e0cde000935bc9c25bfcbdb008d6e7c8ba531e2900913428979b467d7008b0a0bcf32a7835008d6f09011a5560f00854c6190dde1fa30081239e027bde69c0075288928798b6e8⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105698,0x93461cfbd9e2915008d8a07001b0133e0091815544a129b42008bc1390cc3421d0008f8c86e372ea6a000899b4733ff8e899008d4e280e3e3ef2a00870ccfe448d7c1600895807ce31ac928007f5c4f392e974e800791f170739beffe00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107813,0x8579ad85332154b00858cb18853f0dac00859775d11c7f704008144acde775adf40081a04361d5176ba0081cd5a8a49e46370075ae62be76a1059007b072606cb4c34d007b683e4b5ec4755008f6f8799b78220f0089b8691d0e54992008da6a88f3fd06050087e5817808af6b1008b9d2a1ad88242000859ecbe49f3dd5200893c1657d16d8790081e9d6f38b15e6a0083ff51a2cc80efa007ba1a5291c4ccb50000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,110644,0x816f778809212f80081808ac27a45f9f00000000000000000007d358393fad9068007d8e2b23e251ff4000000000000000000071442f4d13559d200770f59bdf21adb7008b7f494fccf12df0085c64828bd3b4070089ac64fae84abba0083e525797c906c70087943b445fb377900818be001f5384fe00852d8c2d62ce8f7007dc4d20d4e72f83008108225e9749d3a0077aea9a2c2b31960000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,112605,0x7d6676cbe478785000000000000000000000000000000000000794a2dd2df8b46f0000000000000000000000000000000000006d4e4a0973fe5d70087798b0226febb10081bc1ea405011e600859ea00e62eb624007fd1a55b4074ba400838023fe1424597007d73c8ab319ec9900811ba61aff1598a00799abf995d2591f007bfedc11e5f267000734464b32470e4b0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,113919,0x836747ab7506baa007da485b24581a850081857a7dc7a8bec007bb2777bb6de95a007f61ddb0bc15bc800795110fd6db98fd007bf7433f55b96b700754b50551b38a9400779885a31964e3100698fa29417fc97a0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 539456059601442737805426194086688310018953166456883472777432203

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K1N69
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
