import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K0N66

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,66,28⟩
def factors := Factors.ofNum 4265 5142 4425

private def p28 : Recipe := ⟨0,65537,0xcf93bb3bc96894300cf42fc2fd453a9c00d193bb3bc96894300d142fc2fd453a9c00d393bb3bc96894300d342fc2fd453a9c00d593bb3bc96894300d542fc2fd453a9c00d793bb3bc96894300d742fc2fd453a9c00d993bb3bc96894300d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨38,65538,0xd714174db309d8a00d714ce2b940044e00d7154645983eee100d75341a8fe0533300d758f72ad7fa39500d75c37ea0b9f59600d72f115db237a5c00d75d1f0ef5a85bc00d7761ded64c749b00d94f28f75b77c2f00d544e2c7e6f241100d9b9bb283eda5f500d5abced2e1f304500db20c4df93ddb2900d7159818a65efa600db7430d25eb4be300d75e485875f80d700dbcc09c6070227500d7856a169cd6bde00dbbaa1f503da47d00d1afa37dd974f2900d710c3e426f8d8100d7117ac207ef44600d711f2dc0c2ded800d74ee568867065a00d7549aea60656bc00d757dba9940a8be00d72974e602fc56a00d7578297466d0ca00d7708175b58bfa800d5cb4b75a86846300d541224d70f8abd00d72eba7ed4c7cee00d5a6cb1b1f3575b00d78bcc3408ea63100d71244af1a4df9e00d7fdc06358b396400d759ec17fe633ff00d9390059872722000d77fcd9eed9b6ec00d9191d9b880087300d177a1e948bda06⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨60,65538,0xd752babb7eaf6f800d75464c945b2c240000000000000000000d7207741171c40300d72837aeca1a7b10000000000000000000d3a112f2d0cf1d900d514da10e582b7b00db610ada2d2994100d74309c02bb8eb000db79982616509d500d756fadc5552ca500db830c3ae22053700d75587d1c88bd1600db6ea175628319600d72d30520b81f6e00db17e9602e371c000d543dbe9c15e57f00d718b8bb0ac4e8800cf6daf1bda6527c0000000000000000000d748b54293d0e1b00d74a5a6444c53b90000000000000000000d7152aad2d6e23000d71cd4bb7cfd5940000000000000000000d36ebbbba8ead1400d3f5a275cbdab8700d7e9d0e5591015100d73b116f2e905d200d90656655f36dcf00d74e029cb713e5300d90d5cbbceca4c300d74b7a124a9f52f00d7ff9bf66afe73500d721bf2c5931add00d786115f68754a000d5294baf0532cde00d376ddb10a04df000cd761118c981734⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨46,69895,0xd5cdc26be43b05f000000000000000000000000000000000000d5331482a4e60d1000000000000000000000000000000000000d192023891f13ad00db6a88e16af9afc00d73ca510f1ba2d800db4cb932941f86700d71e2da33b74f6f00db1c7e9b2d6164b00d5d0c22257fdad500d9b26f5cb0591d100d53d334bd49945800d7ff8842d39984600d30332ea6c6d51600d3ad5410d0df63800cb65f0f71b9e95c000000000000000000000000000000000000d5ada07e49a37e2000000000000000000000000000000000000d51315c4754ede1000000000000000000000000000000000000d126b05592d999b00d7fbb736327ce6600d72d7085ad42fb700d7d35c965249dc900d70e66b604d371300d790b58af42143000d5b08b04df395b700d7331327783337d00d51ce2f1d17fcb500d5697bbbae0e0f500d1955ba9085c2a900d1207b701db053200c9879c770c06943⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨174,77229,0xd74b8f9eefd8b4e00d56a9ff242a293300d71506b31a6699800d5229bdad520f0c00d5a89169d2fbcfa00d3923b439e5efb200d51eb5309a7de8d00d1bbca2bc4a556700d31f5e985c3e4d500cdd90b304439eba00cd3fff2c5b1068c00c5a260077ceb8ca⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨383,82652,0xd12b978bef24b5d00d132b56b909731800d13761f980883dc00cdf0501ef5ff92e00cf1788a70ee80c700cf2969839319b6000c76c2c8beedf3b400c9c3e2f779297dc00cb2b2909fcbab8f00d79de9c08f9262c00d3533beef5b3b0800d73b64e28c3d3b000d1f719a4b02ed4800d5adf9f5d150e4300d13a912ddc76f5b00d3f0491effb30b200cf34c1d37a3b77500d1886a87353437800cb57f840467be1000cb0b75914f28fc400c1aa24dc48ec4b700d1297b83343cbf300d1309962d5af3ad00d13545f0c5a047100cdeb98f4b03025700cf152d11ec0055b00cf270dee7031ff500c75e404ef187d8400c9bcecd8fa7dcc500cb27adfabd64e0300d5254750c5a316c00d3512777cd96eb700d3c11fb0ab491e400d1f3f922a3ae27400d333572b288e80400d1387525218eff000d1652904f43603800cf32663e5753c0b00cf1d4c2552b805a00cb547d31072608300c76e89eff43b26b00c199e4f3f7c68fc⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨440,86349,0xcdb4ade97e1053d00cdbe5283e9933f10000000000000000000cb67cf31bb8756200cb90a29ca77a23d0000000000000000000c5390645195879800c73754648711fcb00d54dfab8594567000d10d1ee8998a3a900d3e72da7c8c643200cf7d6b192c2b54700d33d0c2248d197a00cdc502dea42e66c00d16083fda2513da00cbabb11703cd26300cf145cc0f9af9b600c7b487f282819eb00c737d47b0f30ee100bf0aa6635cb9a700000000000000000000cdadad589ffb96100cdb745760da0e050000000000000000000cb5fae02b3d44b200cb885109e9466490000000000000000000c51ef35d2b9295c00c729387a6c086a300d1daba5ecc136dd00d1099da7471001400d15bfed7e96a1aa00cf782cf81bb51f400cfc67d8beeec1b300cdbded4eb172c8600cdfc315c7a192ad00cba340cf793537600cb91079d89a319200c7a5c40f6394c2700c3b47944d17154b00bdbe7fae45b918e⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨481,88473,0xcb33e21a3c84053000000000000000000000000000000000000c901b1a7a3e5863000000000000000000000000000000000000c31295e84c50e8200d1eccb97cbf1a5f00cd896712e36e93800d15f00930e859f200cd100044d0de77b00cfbcc4acd7561dd00cb393d09bbd11ad00cddf45acccc65cf00c9198071f93568f00cb6463cc98f6dd100c3dec4338bf7ad700c3843fe5ea6454700bb2109087d3dd88000000000000000000000000000000000000cb2b119ba94855a000000000000000000000000000000000000c7eeb3589d20afc000000000000000000000000000000000000c1e4d8fea7e1d3600cf5ed0eebc0e4d800cd80b8bb895b17000cdf653d05219eb400cd0975f52ec4b8300cd3f55a342f8d6600cb305bf13d2724000cb5a15668f4df5b00c90ee2278d4977a00c90323ceb09f2a100c3baeffba6b97bd00c110f5998e935ca00b9cce9eb371cd11⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨426,90160,0xcbea444ff3117f000cb072ce17419d0000cb5833ee4c2321100c96273de17fcb9c00c9a977ae3a2981400c7861acc9c9d32300c7b8cd81452cbbe00c53ecef1bd290c900c52daedc772ca4100bf899bdc791013800bd43ac010e3210400b5929acdab4142e⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨298,92183,0xc3b7787e250892b00c3c54662957b5f100c3ce5758317ce1500c11754b8b0b406600c1446994ee5fe2b00c15e196811c38f082b94775d3202633c00bb79db1c70b531a00bbf3b34721bf6a900cbb33c024e8a80800c75590d9e7306f600cb26f0869c2bb2800c5be29db65af78900c95aeaaab6cfab800c3d484993e5c35400c74c534d04f4ce000c16e663069cde4600c3892ff8cfb873d00bd1f22925ecd64000bb65c2f32d7f97200b32d108d08855df00c3c0b855ac883fb00c3ce863a1cfb0c100c3d7972fb8fc8e400c11fad6baedface00c14cc247ec8b89300c166721b0fef35782b9789966a6b772c00bb8a4cc529619e600bd021277ed35eb900cdc4b6c3464200800c75ba160f3934ba00cd32c8df842153900c5c63022ac6ca6300cb68d96761f732700c3ddc470c5dbe2300c959ac0574cfc2e00c176bee367f98ae00c598fa6e05d014400bd275b66bb239a700bd74212f81ab5ed00b345aefe0898fd4⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨622,93759,0xc108b32d9f096dc00c1106a13d1e234a0000000000000000000bd62ac602caa97200bd9723e2a3f794d0000000000000000000b71827fccbb919800b909e87e2ed53cf00c90b8adbdad732600c3a104464d0e60b00c764e006bb3b6c200c30c09e43fad6d900c59e63b849802d600c115c9279bc5aa200c3901a95825ba7d00bdba15feef26a0b00c103290f0022dd600b9724287d8a17f800b7f727784e10b8200af87e289d2105330000000000000000000c114e227f85178500c11cb46ef550cd70000000000000000000bd79d5df919c71300bdaef8aee2b90090000000000000000000b7543ed44ccc47300b927eb2cf2c6bcd00cb1649877f3926f00c3b09fa02277c3a00c9733526007067100c316918a7b3b58700c7af08298833db400c1222629c9d099100c5a02c26d37fe5f00bdd2577ea03f09100c30d918d225c43e00b991d1fe18aacfa00bb05ae430d79aa000afefe6359a442b0⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨706,94162,0xbd47849bf8379f7000000000000000000000000000000000000b9df3c54e810bfd000000000000000000000000000000000000b3e580ffa1a244f00c5419cfefc1fd2b00bff46546694e67d00c3ac0012d52fcfc00bf41538579aa8a900c1f23ffbdfa272400bd4ec0b9822d9f600bfe6bb0c5cf115e00bb0b7949af9153800bd430ef0a611fb400b59b210a692038600b53b7c3cd3e5ddf00abb9275c1a5368d000000000000000000000000000000000000bd60d2c07bdb951000000000000000000000000000000000000bb08e0d248bdd76000000000000000000000000000000000000b533619fe47c9d500c74e879519aff9900c1099866410867700c5bd307396cfa3500bf568e39c960f7200c503214eda9ad8300bd684ae1d138c3300c1fa473f740ca4800bb2590432acc04500bf500862403d64200b5e16235684388b00b74827d2254871400ad2e7c3528ddb31⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨791,94145,0xc391f1ba0e6bc3500bd4870a02fb9b5400c30b7382d64ed7400bba90187170810900c136cd64796f29e00b9bfe7d116cbcae00bf2c557915ccba900b7655dadf38b73500bb7e6d55608807d00b305f8ae48727e200b36f10f903d8c4e00a949b8d183f6ce6⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨476,99065,0xb7252978434a0ac00b72e1bd7400994200b733fc174c9a03200b3765dd8559ebe000b3ad2809911a1ad00b3cc5ff86bc856c82ad11571a2416beb00af111d3fcf8794e00af658e29c37393100bf780dbeaeb82c700bb0144fcd50a90400bddb9b858e33a4700b93a155811b74ae00bd06ee896ce37d400b737fced353c44400b9e3b4b8f835aaa00b3e02f5d50c9a9200b726cd1fd539b0100af993be4f387e5c00af43a80ba8fe2da00a5ebb19346a5f19⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨321,99921,0xb377262c43582ba00b381576fef417b70000000000000000000affb40c90db1c0e00b11ee8567e1424f0000000000000000000a9b1477286faa2b00ab82f649412f13300bbe140b821ba43f00b7445061af2900b00bb2e4646c1ea68b00b589e337678866600b94e32ffb887e6100b3886f78206984800b7391e492eb329400b13507cf40505df00b399364e886fe2200ad0adc16430acb200abaff4cdf2de91c00a335f3fa52c6de4⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨371,100029,0xafed72fcdd748a3000000000000000000000000000000000000ad652b65385eadd000000000000000000000000000000000000a77442c3f401f1a00b934e7ff60e10f400b39cf1e935e285a00b784395e569066c00b1f66b853e8213100b5aef81d3ac23cf00aff76891b51967000b39650666ad4bf900ad89f766379bdd100b1096b635725c4d00a92ea2964e265f800a9111da1e010682009f6339cdf26e238⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨441,100345,0xb592379b646b07a00b10a1cc0fab31a900b3f75dd12eefa2700af422924534e06900b3151bfbf40f57800ad3ee185acd4cea00afff63da98ada2d00a9dc457eb1964e900ad3b5454661b4ed00a5371ed866bafe500a53f657cb69b3f8009b72a936e1362a5⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨300,101553,0xa971640dd621ce100a97cacbe1a68e5600a98415f35a9cb0900a5c5021767b3e5900a7042d8e9b0733f00a7175d68247f137829f35fa4edb96acb00a13ae40b978eeea00a19b334a4d22c9b00b3066b0c5c1727700ad55ea863b5a08f00b1439e04f05b8fa00ab96e7961188dd000af5c66eb040aa3100a98922817663bee00ad367f110ea164c00a7238a4a60268d100a96915e970329fd00a1d624815e97dbd00a18501dc0dce63500991c1edac7794d3⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨279,102485,0xa5d5397618728b700a5e2124019e96e70000000000000000000a3323f0334aadb000a35ade3af841c3800000000000000000009d064d6415591dc009dcaa1c38c184fc00af4cfc50245952e00a9ad1c9d3bc2cfd00ad97a691c6ef2cf00a7fb90d0262e8ad00abb65588139649e00a5eb03421f7f5b100a98e1c25bba8d9900a375e1216df19bd00a5f63b30014f0f7009f3953e5b5cb7f6009f105617c85644e00957a737d65bd78f⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨336,102565,0xa333af572939e6a0000000000000000000000000000000000009fb23c8a1e1573a00000000000000000000000000000000000099cc93cee47f5ca00aba813e4b61ccca00a70f52b6f2fbb9800ab03dd18015503000a541c84fcfc259c00a9190f69c7108d600a339eed0632b1be00a70222b52659f5f009fdefb0f32a0a7400a349b742eb5b71a009b6dc4d68e6d892009b60e7dd66d99340091bf24855574d4b⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102692,0xa9125c6f09d461e00a35c0e940094c2400a74fa02788cf57400a19be5921adf76f00a5696d549309c1f009f8efe2565606c100a346fb76e5e82d2009d252f1cb92d9e1009f8ef5eb594737800978564e442fdac80097a446613c74bf4008dbe235be5b301c⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103326,0x9bc043caa9bb029009bcdc815afe9eae009bd6cd4f72d0ea400990e50c501b7da80099364d67ae03bb400994ce862f545202009101e268f52c3db0093614ba0a856a520093d1b346a3adc0f00a554a2bfd75c064009fae59bac1558ab00a39c29ef6265636009df66f5ecd71c0c00a1b39a34924ca5f009bdcc68d484252b009f7d4a6a4acd06000995b1d391d497f5009bb2d43312d8a6400950c7f0ca0dc6b6009330fea00bdb121008715a9ac10b0eba⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103956,0x9902b56214fbec300990a5676cb06ce10000000000000000000953cf25e16dc61d00956ccf7f6cc9cad00000000000000000008bcd23d35573fa8008f743631fbb837000a189cbe5aa78ef0009befa99ac15d92d009fd9c934ccd3bf0009b1fdae04438883009df2f4b9eef439b00990f9201291297f009bb85a81dcc924c00958c2b9b0e88dc0009904686a2048de300911b69ba4a3563d008b81df1652128db007f710c14caec916⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104259,0x952a4c5073eae450000000000000000000000000000000000009175cbb23d7c48d00000000000000000000000000000000000087d13ebbf8eea7b009dc1ed6e180075000991ac9ebf08796b009d0d9caa92d3420009747093d3ab8059009b1a0a85b35a2f50095313257fa53e9e0097e9b388562a3280091a7e57e1a9bbba00951151d7595b4c2008bb3c8c0d7b740300835653dbaedd29a00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105226,0x99f8582a457f70a00953bc52988c45a300992a40ee1b242d2009367226e58f131700972fca63a0493d4009141fb429d9706b0093f09d6b3d1ee8b008d89cb20fa6c87f008fd1ef606be141000850e59876310a6f0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107753,0x8d0fd809c6d8e5a008d1ebb1bb7d20a5008d2728f2d20e439008795a71c5ce165700890de96b3a52ef300892ef06f103eb72007b4e0e2ef3de278007f987fe4561912a0081179ccdd8565a600970ca6b7bdd239300914d0d3e3f84859009533c84c40e9e44008f6c23ea99f67c80093273d7db582c3c008d2ce741d0536fa008fad8e7b95d8e73008943cde7ad28c92008b1ceb3fc7d4c8c0081442a9e3a82f2e0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111120,0x87e10bd7317ed8e0087fa89a6de6d695000000000000000000083489f490d6c1940083c4a4f4d1cbe4d000000000000000000075f73fd7b9f584f007ba53b6487bbae0009305f36bf94441e008d407d2ab4bebc6009121ec50ea0f1c1008b50ee03da6d721008f09a3fc6f451f3008905b7a6a346e76008b725a5baf1d613008508813ae62c826008709180725ae442007d4e45353d540ab0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113784,0x83a695d32be513d0000000000000000000000000000000000007f399f418932194000000000000000000000000000000000000730377af8759321008ddba52fbed018600891ffb6b1b0195f008d00c723ad047c3008726b1c0614aca90089c90f3a642d7630083b944e82f37522008737b8a2d54fe36007fa4d1fd7bdd8070081d8226b3f5497b0077f792bc80e32110000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115710,0x899b62a0fd63ace0083ee7b5d85bc0670087b4219e2d1bc600081efb85318e033300857a8062ad671b1007f66026c7b10e090081f10d6b5038e6b007b292ef49bd4c8c007d6606b08851be0006f362ffdc4f0e660000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 30712137405676366278809109344635651835582679950644592688779668581

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K0N66
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
