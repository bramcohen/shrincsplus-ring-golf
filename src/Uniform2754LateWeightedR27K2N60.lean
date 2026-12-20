import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K2N60

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,60,27⟩
def factors := Factors.ofNum 4280 5233 4452

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d348b37b4161ca100d348b37b4161ca100d348b37b4161ca100d548b37b4161ca100d548b37b4161ca100d548b37b4161ca100d748b37b4161ca100d748b37b4161ca100d748b37b4161ca100cf9ae05a11ba3ca00cf48b37b4161ca100d19ae05a11ba3ca00d148b37b4161ca100d39ae05a11ba3ca00d348b37b4161ca100d59ae05a11ba3ca00d548b37b4161ca100d79ae05a11ba3ca00d748b37b4161ca100d99ae05a11ba3ca00d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨55,65538,0xd5cfde9a59c4e0e00d5d09cfdce30fa70000000000000000000d72c05cb0a69ce100d72e99d70f608730000000000000000000d74cde758cd9d0500d760ae4b09a013600d90e390b77a99f200d50699794ed791900d968adf12a8b29e00d55ea547d67d94c00d9e0e0dcd0b8c4d00d5d11eb3ab671d900db3faadac69b32900d7303caea4fe5b500dba0e865d6923df00d76cce4c35b9a3900dbbb4b79a290bc600d1d09d8e4cceea70000000000000000000d723f6655175ab800d7247003c96c5930000000000000000000d77965b6d73735000d77cb0fb724eaae0000000000000000000d7a1419c1c8b01000d7ba9152cc440d100d578a6c8703ea2300d54ac456b8ef63200d5f6b0e8897ac8100d5b990374c201a700d74ef6c27cecbe500d724c2df7de356500d7bcbd9731aa61b00d77ec816ffe49eb00d9201638514c31600d7ca0ef64bab75b00d91e816751d8d9500d1faaa583c41f21⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨71,65538,0xd73065e1aaa9365000000000000000000000000000000000000d70ffd80b311429000000000000000000000000000000000000d5076cc6a263e9a00db2ea89984895c500d716335ebc6f8ec00db48e4457641cb700d72c59f7c5e801500db577f96f1f4faf00d73159329babd9d00db4c9c87aa3cde700d71444d05cb9a0400db04bee939dfbc900d531f9d62bf835900d712bf045f561bf00cf3baaeeac5dcb8000000000000000000000000000000000000d77f2236af4b268000000000000000000000000000000000000d755eb63a8c1a9e000000000000000000000000000000000000d547c49ab82c9ba00d7aaf1440e8c10d00d75e6e4a651a0ad00d7d093baabdac7900d77a3f0c8fa71f200d7e5f7a05d335bc00d7805912483495700d7d7b30405633b200d75b62bedf7254000d7712400311134800d57e217261e1a2100d371f3f522d7b6a00cf7fac171874915⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨185,69015,0xd7c0ef83272025c00d75dd6fbe09d33b00d7a0d6fd89c291900d73f01edf05b30500d7688db0093a97400d7053d13603555f00d716589c6cec44200d5661c49ab6209900d547212b327cd9f00d31bd683e7e4ec000cfcdc758efeee8300cb367ce6fc15add⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨336,76182,0xd3ee995555ecc9600d3f7d7d9733cc4b00d3fdea1c071246800d1f1f6fa05ab3bb00d3124d496718d5600d320ba86eb7d6ea00cba1107483d228b00cf0a270ac580d1c00cf62043cfb249f000db06db32c277a4500d5bc3d1b5830bc400d9b562d58fab30b00d569f4409975d9b00d94c7b7ba428cc800d50106821b4a2eb00d7b8409b8850c7500d329e21ff8f2c4a00d5a8bace416a91200cf97ca42edcef3400cf581f418e1ebeb00c5cf612fa9202ec00d3eb9313252542b00d3f4d19742753e100d3fae3d9d64abff00d1ee047bd3193f000d310540a4dcfd7000d31ec147d23470500cb921dc35606e8100cf066a5e7a0e01b00cf5e4790afb1cee00d778f39b9d26dab00d5b9d4aa90d179d00d73ad70884133b400d567f5e6470e79800d5e02304efa333e00d3ff06c205ccd6d00d53f6a27c10fe6500d327e8e0dfa9c6500d335771b1f18c8900cf940d96a25c23000cbd53cbe92c16e800c5b8616692be20e⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨478,81279,0xd1a024a435ec82300d1a7a00ca3b1d520000000000000000000cf849118c8c95c200cfa96af803d49400000000000000000000c94deda58d2957d00cb5f372c6304b8700d906cdf5a4bb4ae00d3b1941eaa3958600d798fe572b9518800d3495c41800ff0d00d7200cc1e0eda5e00d1acccd206e450f00d55f083f0ebccf700cfc1baea161781400d331d6fad08f32200cbf485c9b67763400cb47fa8d19b62ca00c31c32901db3bee0000000000000000000d19a5895748030b00d1a1cb0a15fbb100000000000000000000cf7d25bea6e1e8b00cfa1d71c626080c0000000000000000000c933390dc639fe600cb50b63494baa0700d57a90fed88be7800d3ac94c5b8329d900d527db3f33b23c100d3455d407d60bfb00d3a200ea7f7427f00d1a6f1b616340be00d1ffe0a72a75c0000cfba0d5a5807d4e00cfbfff731a84c6800cbe5507a7f6c58200c7d0a339bc58b4500c1db5db0eaa2c3d⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨476,84843,0xcf3c27a3e227298000000000000000000000000000000000000cd1a2c814fe0451000000000000000000000000000000000000c71e92ed494bfa300d5c016ad59be0a600d16baa2044d085500d54d531901e75c300d10746d6b340db300d3bc19d1372c90a00cf40eb4907b4d5300d1f81c78f65d14900cd314948f5752ae00cf889fde743eff100c906f7a3f4b8abc00c791138e22203f000bf21a843708b5df000000000000000000000000000000000000cf342d80944030d000000000000000000000000000000000000cd1043f129444dd000000000000000000000000000000000000c5fcc3d69beb28e00d343af8589d3fb700d1648a3b2a3a0d600d1e3e20161e99cd00d101aa0e783b4f700d1436ff459e7a0f00cf38e3adbde705400cf713bafd4a884500cd2721de414e98400cd21674f52923f500c7e9ed6c2fd227900c51de670141b78400bdd52906a564d3e⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨446,87893,0xcfedbdc7b9df12300cf088e3877a644500cf6375f7c3f982000cd6df198e58aa0600cdc383f89d81dd600cb9f35c17ab948000cbdf1fba6d62ac600c95beed126aae6400c94a42745ec5a1800c39716f7463559e00c1431f42516e03000b97d268c02781b8⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨305,90987,0xc7d5cbb61a36fcc00c7e47d0740dfb6c00c7ee235a8fa0a0600c526da4a01bca7200c5580d74c59033400c5741602af9a93276bd3feaff9b3c14100bf7d49955f932bc00bffb4e106c101f600cfc43f25ee336ba00cb64cf4d673d63a00cf36460ece07ca200c9d7e3b7d460e5900cd71190a6ac365400c7f4b65eb2f42ab00cb631aef934fb5600c585dffe9a7535500c79ae450cf77fbb00c12436df974199500bf5681bade46a6000b71584424f50b7d00c7d6f4aef54e66900c7e5a6001bf720800c7ef4c536ab80a100c527e7294a8314000c5591a540e56a0200c57522e1f86100176bd45f8bc2e23d7700bf7f45919c8b5b000bffd4a0ca9084ec00cf24a76419d55d700cb658cea0d791b000cd941558379d78300c9d8e23f685677800cbe339fdc8e5b9800c7f5df578e0b94800c9d5d3a50a8bc8600c586ecdde33ba2400c71694f0628728c00c12534ddb5bdb1000bdcb2b2cc38068100b7184dd99a98f28⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨369,93376,0xc5168d7b8402f6400c51ec9860ae65bb0000000000000000000c16c1c0c0de6ab800c1a4916bdecb1110000000000000000000bb17c24599dbd2b00bd0591e4c2e640000cd199c94a4036a100c7b7ad629620cdc00cb78ad41e2f370f00c71b2b05888642800c9b534ddfd0543800c5248536c70ca9600c7a2e247108256f00c1ca329c018a9fe00c508b266dfab3a200bd7099687aefa3b00bbed81873bb61a400b37f18df5cbde3f0000000000000000000c51d56b361c234b00c525962cf1802ed0000000000000000000c177f67aeb9907b00c1b08168f92d6af0000000000000000000bb292fd6a75117d00bd11f734004945500cf40b298256703600c7c0ffd30017c1200cdacf50deffb4af00c7213cb2e5c9a8600cbf1e35c6c8b66600c52b54348f06c8e00c9dd05befd84ee300c1d63046c8d197c00c72d6f69b6e675e00bd7d2e98f8ee9e900bf190034c45bdc500b37c8594f6f9c6b⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨817,94317,0xc15137b39686055000000000000000000000000000000000000bde0f4b2d07cbc2000000000000000000000000000000000000b7d4f32d393ebca00c95046c33fdaca200c5056ae6f53536000c7be25a259cb9d400c34e5c265d7877c00c701f48041cb79800c158e09404c56af00c3f1a8506582b4100bf0e01bdad76a1d00c142777d4a8d90900b98e24dc67b4fbe00b9282a748307b2400af88114b2e63c5c000000000000000000000000000000000000c16242f7503798a000000000000000000000000000000000000bf00d242286e333000000000000000000000000000000000000b90e989d815f09c00cb7ef315894fa0500c51074e7637f9f500c9fc11cb8a5228300c35d21870c1349000c925c1f7aeed3f100c16a08938f1860f00c71b5d5a670cc0300bf1eae92e7d1c0900c36f3922e64e86b00b9b80fd7440804500bb514598fed75bd00affe671be6fe3c5⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨911,94585,0xc7c42b408e35c6800c149578f484b72900c72b1462680a94f00bfa5efa769c205e00c5583db181d1e5e00bdb4ce546ec399200c347b5c2d8e10b000bb516743e3e6f0e00bf96ae4cdb2f91d00b5cd4cf5ffbd9bf00b7630fbc24f7b9800ad0b62cfeed4454⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨526,100074,0xbb15961d2e70e2300bb1e67608ae16d400bb2431e20aef35f00b754f3ebe27f77400b7890beb74181d900b7a6ba96f2ab0f876afd22fe778341da00b1d7e1ea344810400b3368c4e9eeca7900c37328f3e06d82000bdf9e9c8490f5b400c1cfe08bd09fba400bd30ac75fe1c10b00bff82f2f7c9ef8000bb2823e77fbce3600bdc4956fb4a3a7300b7b9906ede845c400bb087d599979e6e00b3643544a0853d900b30ca5aea5fdfeb00a9859665e97abc9⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨314,100969,0xb7572a3d89e7c4100b760f2aac86fbdf0000000000000000000b3befa3eb2d137a00b3fd0ff3ac550540000000000000000000ad64dc1ed5f8ccd00af4537526fb3b9500bfcaecdc7fff4e400bb33ae088b78b5c00bf1ccfd74b4d7e500b970b137ccef74900bd35b0667f6001200b767c2b830981bb00bb1bba02aede56900b5132f230a113b200b76629be151d97a00afc5decb666206e00af5a3b9155a5c1900a5d901e213d57c8⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨368,101035,0xb3b521e50d8fefa000000000000000000000000000000000000b13246902d51f09000000000000000000000000000000000000ab29038de64cb1e00bd1c32842e7f2ef00b77a17520a6131c00bb611fa9075228300b5c63a16481124d00b981fb8c088ad6000b3be6cd4933851700b7649996d47f54d00b153ee9d8c971fe00b3c3bea147fc31500abf043d3621c14c00ab9f3b38c916af800a303c9015d13a89⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨448,101286,0xb965502923d507400b3d6b08f0160c3100b7ba6b058007e4e00b3198c97bc18b6c00b5e0039f0853ab800b1118c13bcf91eb00b3b21ead54bb94a00ad8c8e9b38cc16b00b102d40f07e627e00a7e35294e71412200a7cfade4d2f9280009dfbd956d1a2166⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨302,102492,0xad30ad47751ad1900ad3a5b4bf5ef65600ad40b6c9ad1ea6a00a9674e1471a232e00a99f617111d553e00a9bf54ee55c3b5576a1bc0af1309134400a3d3e4e6cb80e3d00a534c14a24b9ef200b5c224d7d2a744400b123e2eba2a434e00b512925e453f07800af57275abeb32b300b3230c06fc1aaa100ad450b962954b8800affb2db068158fd00a9d39b57740201200ad1a8ac578633cc00a56289c32ba6a1300a50e88c55e287fe009b7271fe841c5d0⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨279,103482,0xa9746faa46a88b400a97f2caeb28bd7f0000000000000000000a5d1e498619e4a300a70a0d79532a40c00000000000000000009f6cf1684ea785600a146afd1ccd081d00b31375c3fa178f300ad613afe13814cc00b14d61ee4c0da4b00ab9c6fc98df8dc900af609d02502d82c00a986a711d9f317200ad38d359d380d1a00a7201691974cb5500a97b165c83c982b00a1c73126a7624ea00a16b660db3d0d1d0097daa90a5455082⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨343,103630,0xa5d5db344970bcd000000000000000000000000000000000000a33e5ea50e74bb90000000000000000000000000000000000009d32871c18420d800af51b6f9b8a2f8c00a9ade5eeb3c574000ad98e4014b5c2b900a7f6ee3b7b3ae4e00abb2afff6039aec00a5dffd5c18eaeb800a985c52a04e957f00a361fd2dc2ee9d500a5de78cb284de63009df7a3d998a74d1009db80a24637a31b009509d60a7e3a297⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103816,0xaba41587f9df57500a708fa4a9ff292500a9fb5f42fb5d2d200a5351cb14000f9500a90c462104780d000a324850349b864400a5d8f4e5ae5aa32009f9d461c49aecde00a313ba786b09bb10099f5848249f966c0099f15c215449e5b008fe96fa3de1067a⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104536,0x9f48cc4387bf0b7009f52b52920e29f3009f59522878919f0009b85d37804e4d87009bbe3116885cf8e009bde0e732f1cedf0093d3ae33cbd6a6f00970565b2471a39e00974dc866b0b44a700a9028899579c40000a3453dbd041439000a7354bfedea89ba00a176ee92fbd333b00a541ff22fa75462009f5db350633dd8c00a31430449323519009bf214f48e61520009f32922040fdcc800977bb16a5aac39300970b2d03c3e501f008d68edbbcf33347⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104823,0x9b948ec041f698e009b9fbf6b991509b000000000000000000099001c1e66de06d0099222df1be4fc6c00000000000000000009186d7c0d045e4d0093728cca235e36400a535f4f6ca6823b009f857c17ed2616000a3729db9c0ca171009dc17a1bdf28c9b00a1846716c38d268009ba76c297e6dc8c009f56858e02c8b610099387e16c9b5f06009ba088a299e71000093f6032d134551200936f6f7ad9405ae0089db555b3d76dcf⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104266,0x97efb2c537c35ac000000000000000000000000000000000000954e795dbc2460f0000000000000000000000000000000000008f10b697f3bc2a900a16c9fdc831d09d009bca77f9e58845a009fb6473a33c6d5b009b0a50d734bd5b7009dcf4c6bcd437980097fa303b96e0863009b9d598be214a89009573991d5d152520097f787d11bea4fe008fffa24dc1ad529008f385536db605070081b6f0120e9f409⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104135,0x9da2dee90d30c4c0099072c2943d5490009bf6f934542a40a0097310be23e84851009b07b59b64423c300951d39a6319e2140097c96f1d118afc30091858dc0e34c9200093f7bbf80056028008b526003998633d00873811db9558897007b1b4c468e443c0⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105398,0x910eb29c6075ce800911be29f521ccd70091235a2189d72c0008d01f0e3cb1e8b0008d444dda28d5ee0008d64f9d63e986040081b5df5249904c00087021d02b94aff1008760705547d049b0099d77141d0b9c5a009526b1a303d3ee5009915eae43768af300934db0e8e490247009718915b0c63e6200912870981fc2d0e0093c3dadc42aefb2008d799dccaba4210008fa02c4baf350ef00879834134908844007f07e286adbf2e700000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,107349,0x8d14f2fd3f5838b008d21051b285e8510000000000000000000890935bcb625f5200894b58362396fba00000000000000000007d49d2f2ce0d2af00830a288c8e8ab170095f5db356daede500913749ffaada549009522027905dcda7008f58d1b000a9acf00931df7e989befc3008d290918ef1302f008fc724815aa18ec008974249a1ea2b2e008bc1c3cdda7bfcd0083a5551e7253b7f0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,108620,0x891cdd876d4a10a00000000000000000000000000000000000085275001753c13000000000000000000000000000000000000079541aae563fd06009300cb153b7e19a008d3cf907151c0ce0091255e47b7bd749008b5af1c8289e198008f1de809374c2640089269640e2af6da008bc3afddaed3fbd0085653a8f94313030087c0ab063903629007f3e2fae1e221800000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,109613,0x8f0044e141ae1e700893b18ddd22f011008d218f8c0034f6e0087546e1aaf77070008b14dacd867d7e0008518b9c44f6afc10087a33559429fac200812e6efc21713b700836dd724ea045a10075969637e32ab170000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 4148309545977967199042660188678722371206772163766565603889595301

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K2N60
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
