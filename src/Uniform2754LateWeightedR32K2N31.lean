import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R32K2N31

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,31,32⟩
def factors := Factors.ofNum 5144 9337 5790

private def p32 : Recipe := ⟨0,65537,0xd16e8dc9d2849cb00d1253e3b0ed07d600d36e8dc9d2849cb00d3253e3b0ed07d600d56e8dc9d2849cb00d5253e3b0ed07d600d76e8dc9d2849cb00d7253e3b0ed07d600d96e8dc9d2849cb00d9253e3b0ed07d600db6e8dc9d2849cb00d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last _ _) ck32

private def p31 : Recipe := ⟨441,65538,0xd7a8f570a8316db00d7aa417eb8d21f800d7ab1b94462786b00d7de1aadee289c200d7e8788758ec73c00d7ee60a7e3a8b8b00d7254c6fe77b65e00d778ec84ed6496f00d7a64fc7adb5cb500db16829d6c5757f00d70cc3e633fc33e00db665ac2010dcc200d75890fe5b8e73f00dbc2ac88656469300d7abb02892ef03700dd0fea57994883e00d7f220328cf7f1800dd2773d8f30abc100d7c216dd410f7dc00dba093262082d9b00cfb6ebeaac72acb00d7a9da48949f1db00d7ab2656a53fcf600d7ac006c329536a00d7df372dd16bda500d7e995073c2fb1f00d7ef7d27c6ebf6d00d72693a1b4bd6d000d77a33b6baa69e200d7a796f97af7d2700d95ae156172397700d70d48ad36256cc00d9beae3b65d028700d759418088a3b3500db19247cf27ccc500d7ac95007f5cb3500db53823dfb0557d00d7f33cb2703b2fb00db6ed1234ef8bd500d7c35e0f0e5184d00d9de71b341c913600cfcaac2cd6d5dd4⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨588,65538,0xd79f1bd350c60d400d7a1b06e63349600000000000000000000d73f26cc16726e100d74a767c89dc5ff0000000000000000000d3285ffe7ff991b00d3d14de6a6d8f8900dbe52917e2f49fd00d7b74d484db1a0900dbf2e60eb6d454900d7bf289cb85995e00dbe5a6ff3a1502b00d7a373e342a4d1900dbac309d303b55900d751bc4d4fecbc200db20c647151820200d525c8ac5ffe20a00d3e8aa6522b269900cb9d915bcfef4eb0000000000000000000d7a10849a7e8ffb00d7a39e376a4586f0000000000000000000d740c3a3f9b32ac00d74c19082b064fd0000000000000000000d32aecb9ace5fbb00d3d43f69e2c473500db323de5e88e77000d7b924eb58ea17900db3b9126b06502600d7c11cad22551bc00db33dfddfcaa4dc00d7a5629308843ee00db1051214cd879400d75362773dd829200d96f1d01949992a00d5276044ead37b900d3276aba8b9d6dd00cb50ec0a571da89⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨320,71948,0xd5d222342a470bd000000000000000000000000000000000000d5116e93091f70c000000000000000000000000000000000000cf9e733d583ee2000db9dc92fc35b1cd00d765500062ecad200db6d1cf7fb050bf00d7355a549f28c3100db2781df4e5fa5100d5d5ea881da8f9200d99ecabe5c60a8f00d51d9c4c5101c0f00d79af9bee1beb3800d14a7591b0e1ea300cfe3670d2ace31200c71e3dfbc5321fb000000000000000000000000000000000000d5d4d7f476a657c000000000000000000000000000000000000d5126af981914fe000000000000000000000000000000000000cf945791aac50ae00db07a924c33e9a300d76794ae6a17df700d9d2fc36e67572500d7374a701a64d6600d97b3d75bd5343c00d5d8a46ccb835a600d90b81df9a8d75b00d51ea53f249e4ee00d709d0ecf60c70000d145de1c801df2700cf2afc5a422bd4c00c704ab6fd0ce207⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨440,79432,0xd9249c6d0cc270300d57df1812a6804200d7d2b2676d3e61300d527136d335e98800d74da83e3093cc100d380fb52ac32e8c00d5937214443138b00d17e68b5b6ea9be00d342bfd21b9e0f600cd1dff52511badf00c9e9e1faf51f4e800c19f20a40a1b531⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨527,85330,0xcfe7e31d79b41a900cff5829978f604600cffe751458e901000cd54294b6671bb000cd8a3c7f67b697300cda90c2a7ce5bd23cc524cad2f76db2a00c7d06bea238ef2000c940be474e2284400d782973641185f700d3390732225a78900d71b9218c96f46c00d1bca07cf65dd5c00d56d2bb64185eb400d10246c8b92fa0300d38084dc612940500cdbc9965bdcb22e00cff2babe020954f00c976ed08213915e00c73165c206cb21700bdc752d7a3cb88a00cfe89ccace1597900cff63c46cd5781500cfff2ec1ad4a7df00cd54e754f6c300500cd8afa88f807dc900cda9ca340d370283cc52a2aae021d28e00c7d22051addf84f00c941987b134acdc00d5f284d4d9a683600d33968bf158ee3800d56fc05b5dde4e300d1bd300d879088400d3dbe5dad7c4a5700d102a39f63605eb00d1f9cc5d857f1ae00cdbd576f4e1c68400cf4e965815e996100c977c73be6615f600c591cb8058b3a7a00bdc9d2e2c073ed9⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨624,89606,0xcd2e6ebd1795e4400cd36ac1920bee280000000000000000000c9a184f358bea0b00c9e0dcc1ad296df0000000000000000000c1abadd6e827cb400c516e6a8df0ad5900d50ebe8485e9b6f00cfadfe18c66e14e00d379d29bf8c8ba000cf21c0ebab4d12600d1ccb6b389d710200cd3c6664ccf4c1800cfd11dbef72f65800cb05850796a2a9300cd34aa2b9111d6b00c5a690615a9ba0200c35e378883211e000b9fc4d5a7e25ab40000000000000000000cd2f4f60f64b4d000cd378ee299a8fdd0000000000000000000c9a2fbbdb80cb7300c9e262c84ebb74c0000000000000000000c1b08e56903ffc000c518128b561796700d35e564ae82c35400cfaf1815611f43700d1ebd27bf03be8000cf2284f869c6ac300d12d2c7340580f500cd3d4aa4b69daa800cf325eb946cd2b300cb064ce062dd6ad00cb9b91c476d06cc00c5a7e565e2edadb00c1d2a5b75a7ecb900b9fb8fb0491c1ef⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨663,92003,0xc96eecd2aa4915a000000000000000000000000000000000000c706afa764a2832000000000000000000000000000000000000bf521fd9e1c14eb00d157a8acf1eed5100cd0df9b6ed56b5c00cfd33851a5358da00cb6236295606fc200cf1511cb060338700c976f6896b63e2900cd10552e25f6d3800c7280b818d5727b00c95caae0f7916de00c17f428d9e8e56b00bf809fd7125a06300b5cb4377c6cf94b000000000000000000000000000000000000c970713dbee0053000000000000000000000000000000000000c707dbd1a7029dd000000000000000000000000000000000000bf54e426a1865bf00cfbd8503c4080a000cd0f07d3368726e00cf30ae4b3bc1b4400cb639e448751c5100cd6ad7fd9feb20f00c9787f58dab09c300cb67303f85c5d8200c72946ac756a65800c7d10b29bbe0d5a00c180d1bb335829200bf01928882dd29000b5ca757ab1e690d⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨722,93604,0xcd0bf27c8c88f3700c943b5393b5314c00cb67961008a5c7800c79fa476323d98b00c9a09d736df857800c5a7fe5c485284600c7899ad495a0ebb00c3315a8989b478200c3c961d206bac5f00bd033cbbcc0344f00b9e066dae5d4b5200b131127fe336d52⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨524,95572,0xc19b82e3bf1314e00c1aa83c6a08038300c1b45e5c30ba16100bdba12708cf106300bf0837050349ae900bf20d152e9aaee83cb53bc271328595700b7b82e7b1378ad700b92c56e9e1be7e000c9da5a4d29cf38e00c56ecedb9a0319700c9343fce50e5ec700c3c8d3a3471480300c75502c9aaea19a00c1bb14fad8290c600c529d75d2e4fbf300bf306e007efa16000c121649e3908b1c00b95d73d005b2ecd00b72868b7c4f664700ad950ecca0b986800c1a1e9cd1111ed200c1b0eaaff27f10800c1bac54582b8ee600bdc4a2964b27f1700bf0d7f17e26524300bf261965c8c66403cb56ce3121f1830700b7c7be53dc69f5100b9341ed6463721d00cd1e38acbf5241600c573515544e8d7e00cb73fdc00ac078100c3cea4a571624c300c99b870d3eb1e2300c1c17be42a27e4b00c7676e5603135cd00bf35b6135e158b800c35d3c5cb0f3edf00b9653bbc6a2b90a00b965b3df454117e00adaae842344dbfb⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨774,97303,0xbdacb2445dd6d5c00bdbbefa943106cb0000000000000000000b9da7783f949e8700bb1bc1efe6ebfe60000000000000000000b1ca0348325c23c00b50f7792ed71f9600c5fd583c7c343ad00c186e62aef1b5c300c54525594ed4cf100bfdde3431397a5e00c361acea6d1cd5500bdc691fac659c2a00c135c074525739900bb3adcd0e02a08200bd4ea51cc8ec32b00b5937fba1942c3400b35816d54e0f3ed00a9d9ebb11620a810000000000000000000bdbb19214a436d100bdca7c6c82905fd0000000000000000000b9f266fb330ae6400bb282610fe25221000000000000000003cb3317b9ae5208d600b52723bb389ad9200c93355d5bf11a3a00c1913350aa2c42200c78861c27691f0d00bfeb45426c2d4b900c5aacf9c270cfb900bdd5389026cce2b00c375cdf0601e23000bb4785baca3ccc500bf93d8616cb88a700b5aca361384934f00b59f3e0e09e385e00ab1e9a52f7ddba7⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨902,97986,0xb9ca6dd0d1455b7000000000000000000000000000000000000b7184e85d49e267000000000000000000000000000000000000af653cc9bf277db00c309d2edce7230d00bd96cd5548650c700c1518ed964deb6100bbef270f7aa212500bf6ebc712bfe5f200b9d73ca812b332000bd44703f91ed70e00b745c70b1a87c2800b96cc6fc85d620000b1794d62ef865a600af7b987bd59e6e600a5bcb41e2b64105000000000000000000000000000000000000b9e3d38b91035bb000000000000000000000000000000000000b72e6916744dceb000000000000000000000000000000000000afda3497411814800c540cafbdb52edd00bda876c3e80a14100c3975c53792a83e00bd032c0a9c51fbb00c1ba9288d30749000b9f0eb870660f3e00bf878735b72a7a500b75ccb4b27a75dd00bbb835625dc317400b1aa8f73f1f4a7e00b1ca1753f11ae1500a7212454eef0430⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1117,98169,0xc14c83fe277a0c300b9c0af85dd8677d00bfa562c1d62287f00b91202fc5c5984b00bdc7f80351e58f400b70602f66a0e52300bb8db0a0f3d19c500b361cc79198399200b7a8d9bb3c84d3d00ad69c8217e5e2d700adaac3e8595b0e000a1ee7947fe899bc⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨671,116937,0xb3c49ce9741f24b00b3d6fa2fdc6033600b3e309d994d65ea00af9da3dc480688300afec8ba53b2880500b10cc09a898fa143ca71d722d25433f400a97ebf21545734a00ab05b24bcf365d000bf05b342806c4ad00b9353bd750f29d200bd162ec797bdd6d00b739efd32f1e7fe00b9f3f3a2ee98b4e00b3eb41743b4de5e00b7679857c30aa0a00b11b04619c55a3a00b3347676d85864200ab30bc1e0ad680e00a92858cfeb72117009f27b0c2cf13c15⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨305,114815,0xafcbcd40cfc6c9700afdd46326c252150000000000000000000abc22cfc854e98d00ad0bfc94c4d06b50000000000000000000a3834bd67617ab200a5cb6e22e319d3c00b9f2bc4ad88bb9600b52455e2873d07200b90e2060010f88800b32f06c82c7d7f400b5f2d5c97da74be00afe97c514cd83bc00b37898f36bd63fa00ad28a791299aaba00af6b2fc347db38000a759227a8add59600a53f760cd4c5d9e009b4669eaf1791e7⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨333,113351,0xabeb88e35824ee8000000000000000000000000000000000000a90aad952f46cfe000000000000000000000000000000000000a1226e866c31cfd00b5ef25c51f3415700b121bace8600f0f00b51024950c2ff5300af31788d8a2173e00b300a94554db00300abf9b83aa611ea000af8df1ee2fe64bd00a934ed9a5ad467200ab8ca0eaad0cfce00a33967ebde1427800a158d37f4a975e2009727ae201c80986⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨366,112672,0xb1fe9505818b18d00ad2928b43cbad2e00b11a17f97e8c95a00ab3ae320340b5d200af0aaf05c38412c00a904335e748722700ab97a0b8e64f1f300a52bb7f9565f2b200a77c23057398743009daf65df804843b009d3dc74bcb71a510091a084a38df0df1⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨331,113489,0xa3dd70ed811889100a3efdb27bfb233900a3fbf3533769b8b009facdeb5c57005400a100d12ad86fca400a118f73e0f047b53c95f8c70af8613b2009969863289f2c6c0099ef1105e6572f600af0ac0e4ba6f06300a932daf4069ab5300ad237a6657a5eac00a74073278e82a2c00ab0d55bc277a23200a502185cc68e92900a7889e3e32f740900a1284a2a62798ab00a341f257c4016f5009b2065d28a92a1900990d15c8c70cc8a008f0d688e2838308⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨278,114555,0x9fe60d1f24a846c009ff81dfd33c1cd500000000000000000009bc6f756f8799de009d10f24c09241390000000000000000000936fe292125ffe30095b6da4ea37f18900ab110a1d6cd66b700a5365e591ab8a4300a927e6a4bd5e93700a341b17aae27c8300a71076c5787ae6500a1025dea6350c3700a3946e8eeae56d9009d2f5961f70f6ef009f72fddc58c1bd6009748d685f98ba8b00953bc78ca972bcf008b3499b055ee0f2⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨303,114846,0x9d00ca3642917c3000000000000000000000000000000000000990a4130c68b4440000000000000000000000000000000000009118af1e8bb408100a716ffee8ac533500a13ab389e0fbd1100a52e293ff8c2635009f468163648a90e00a317939ddf3b835009d0834fe3bf4db9009fa53d99961137800993677c431933f9009b9245012ea2f7500932d7bec6025a3e009159a2afdd28f2700871c3393b599b4e⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨335,115003,0xa32036ede9d552d009d42906143313ab00a137a3fcf2a678b009b4e1b74c79df6f009f1f5cf03afd6ce00990c8a3cbf004e3009baa6f122968d1500952a50c20932727009781318b637a8ab008da433b36cdce3f008d4113c10b62338008195171703e0c33⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨296,116074,0x93e839ca406a15a0093fb3b1b516ec4b009503db40f700024008fabe6d827f6a4800910022706bd2bf00091182b9259daffa3c85f731ef09a3a9a0089630c3c8d16c1d0089e51fd179d0b8b009f2a95742a767ba00994a34ab1de4dd8009d3ece053c51305009750b6c55ba3b8b009b1f5230ec444e20095081bc1a0ce299009798005d47cf5900091276c2102ee2bb0093471780e677780008b1a5db83f26d8c008912860474bc4eb007f0b0fd5c5562d9⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨245,117069,0x8fefb3f2d48947d0091011f2656ed1ad00000000000000000008bc7254bc4f52e8008d10dd747dfbb59000000000000000000083726471460d0270085b202b1b78e250009b2eadfdeef8d9800954b2970d96c5f6009940f2e006bf55700934fbf6336c6bad009720ff3cd5bf40f00910798b80cc4af50093a3bc120249c55008d2f26df5a622bc008f79d4fa7a52ca1008743d9eb16d101a008544f86ccb49e83007b33f151147ede1⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨272,117170,0x8d05efde4d70ef5000000000000000000000000000000000000890b2dbf85b8057000000000000000000000000000000000000811b87c0b1741690097333032033437800914e01e0761e28d009546227ad74acfe008f53b275bc670d8009327d754037a9c9008d0d863e18d7a53008fb572e0ecce43000893746084aeb0f1008b9b1b88866eb2b00832b961fcd382880081650985d15165400771ddc62b4889b1⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,117146,0x933c2796914bc0f008d558f04bd63df300914facc417c55e9008b5b6cdb08c1d92008f3011955f7c13400891270d652eb9bd008bbbdaf7edce6c400852c90bb4b52ad500878bdf0394a7494007da95854b2692ce007d416146c7ecc87007191d0affc38921⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,117807,0x83fb24511dccc9a008506de43f95e3c000850d12a11c9294c007fc3be279a9f1c900810add6f47277390081220a1c9b3c8fb0077237b72fc19834007986cecc64adcf2007b00cb9574dc404008f442f8c8c27fb100895d69c906b5ba9008d552b4dbb157dd00875f3a91ffb3b94008b2fcae015189530085112e7e5d494ac0087ab5bc91c227ff0081309a82c6171e90083585e2a091f987007b27bb806d868600079122318aacd42b006f173ae6961357f⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,118155,0x8103eba41b364b300810d30f1bd9cc3f00000000000000000007be8ed98587e228007d219fd672f7b84000000000000000000073a02a19e0791440075ea2091a8790c7008b442202bca12dc00855ce9bd1c453dc008954d1f9fa97a1d00835efd7c65088e700873171a581e2141008113941b2029eec0083bb2de291ef803007d3f513fade696f007f9405ac0ebb26000775fcc3ec9674f80075516cd8bf17be7006b4e47d35497de6⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,117567,0x7d1014091d76f440000000000000000000000000000000000007918a2cfa13168b0000000000000000000000000000000000007106175b654fd67008741e672858cb9c00815ab5acbd0218a0085546e53727ce12007f5f76bd5cf47da0083349e32d97a6bc007d17a79cfdc82af007fc944c77578b520079454a7c49d08ae007bb0f6ac3033302007339c7d2db2ea34006fdd353fa2052ad00612512a6144c1e8⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,117125,0x833e7d257e8aa5f007d57291d98311d4008151aaa6f4763db007b5c9be654de5aa007f31beb08e6e9560079136c4539c2b0e007bbd2ef2748aadb00752ac9a163eddfe007784607e2978ed4006d39749a3f66a790065eae0221276bee0057ce2ef3224bf70⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,118016,0x73c9cf7508c18240073e3476f64636d10073f1b3115b2c606006f580cfb476cdcf006fbdda0acbbebf7006feff86414bb33c0063879fa1afe44b70067dab5729dab485006944bbb87e7c325007f389e91ec6d4cd00794fbabc323bc0d007d47339b414885100774f1d4a317bbd4007b1f1826100a8ac0073fb8678ae518c90077862b3ab925621007107d0fe5c3c1b800731456fdf9a37ae0069786420ced4181005beb3acb8fca6da00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,119597,0x6fa5ef60c0770c0006fbb8d0bda3cd3200000000000000000006b3a20691dd1f95006b9b4285766bf4900000000000000000005f26fccac8018410063e9813ebe6081d007b26f3de48f41d800753af02c088730b00793052c68dea8100073356cec8cebc4e007706ae8f21ab20e006fc9e02739e752700736423b821f3c45006bd71dfb2b81e61006f1613972955968006584361046c62200000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,120593,0x6b8bdbc953bd0b500000000000000000000000000000000000067465017c88574f0000000000000000000000000000000000005b302e8e8a3dbf000770edfdc820aa4c0071202fa6fbf9abd0075154b7e27d071e006f18eb0f86593d70071db7a79481ce2e006b9bf38706c1c6c006f42e1b39cdc20400679d44887af18f4006b07c4405732d2a006124988dc6f68430000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,121296,0x71e9baaaf2cd3ab006d03da7b741ba93006ff1de8b0d9838d0069f6744703e537f006da5a9694016d7c006768e1e34a31588006b160dfafbaf8f7006343522f19bde7d0065a10389d8b2a2400576ba47683469c90000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 36733013619780120911552797679245914506238665899301602608866

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R32K2N31
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
