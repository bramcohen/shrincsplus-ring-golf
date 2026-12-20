import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K2N57

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,57,26⟩
def factors := Factors.ofNum 4288 5284 4467

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d34be791d5b5a9900d34be791d5b5a990000000000000000000d54be791d5b5a9900d54be791d5b5a990000000000000000000d74be791d5b5a9900d74be791d5b5a9900cf9ee1764b2314000cf4be791d5b5a9900d19ee1764b2314000d14be791d5b5a9900d39ee1764b2314000d34be791d5b5a9900d59ee1764b2314000d54be791d5b5a9900d79ee1764b2314000d74be791d5b5a9900d99ee1764b2314000d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨60,65538,0xd5cecd6157ca99c000000000000000000000000000000000000d72d54b31392602000000000000000000000000000000000000d75ebb41543054f00d90d31ce09c0ff800d5059a78c9cf40900d9674d6bb37e13b00d55d4f7509cb61a00d9df030f8767ad100d5cf4f173500bce00db3e5c559fa1b0500d72ef78aa93034300db9ee9236a70d6b00d76adb428049e5100dbb798090d8789000d1b37c77509c61f000000000000000000000000000000000000d72659d55cb0b13000000000000000000000000000000000000d77f1254a33f5ea000000000000000000000000000000000000d7bcc70baa4c53200d57adff9838102d00d54cf74499866d600d5f9a6f9af17b0c00d5bc7dc9e18b43800d750ea43a5ae90700d726ad7fcb003ca00d7bf3c6a22cacb500d7812ea7400239700d9217d39f9895c400d7cc6b552d704d500d91eb18b0cf887400d1de69f22363bf9⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨165,65538,0xd7a18adfcf173a900d758c5a96edf13d00d7c5ed48f79278500d773ccebce1c8f500d7da19badba46dc00d77915f09586f8e00d7cadf1b1c4049600d7535f42980d7ff00d763edba00ea58300d56cd5262b1bfcc00d345be9571a69dd00cf4655acc8db14c⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨421,69151,0xd5e651988c3508000d5ecfd92dcb974100d5f15f531bb39ef00d522ca46cd59e2000d53ac8e903eed7e00d54874e6291cef400cf40445cd7381cd00d1703711a08e7fe00d1e126d155dde2400db845fdbf19604900d753a895f75fd4900db6604f5d3b6df500d734409ee26ee6400db326f39f42724400d5f45b90e931b7700d9d01610730e0cc00d55121ddd1e7ef500d9083ea86dfd76b00d313228639d51a000d33b63af6dc195700c944aa5b3277a8800d5e3980da489ce800d5ea4407f50e3a800d5eea5c8340865700d520bdbb876a3bb00d538bc5dbdff31900d546685ae32d48e00cf36ec931b64f6200d16b8b2cc2a4ec900d1dc7aec77f44ee00d917573a1b40ed200d751eff425faf8600d9024a80700928700d732a9b77cb6a0500d7bb6affa47846e00d5f1a20601867de00d751215a50d29ba00d54f15528bf849000d580898f920b5ba00d310cc93cae050500cfa83b5b8e0cbe800c931dce15a59f98⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨596,76474,0xd3d80a9580c2adf00d3deefdebb4f3e70000000000000000000d1e9bdadad0d1b800d30887acc2e68840000000000000000000cbca8b24761520400cdda24db0aad96d00d9f3a809f67be4f00d5a5aa80f7df2ba00d99e34e30c5ea1200d55647b1274987b00d939b159930ec5500d3e3b0d984184c600d79dface26a3c3400d31571e42aa0e2000d58a9a3144b38c400cf4f7d5ed05ef3000cdb4334349adc0c00c57bbce52836f950000000000000000000d3d1faf670f0f0600d3d8d82ef34d26d0000000000000000000d1e14e793f7b14100d3043b0bc5273b20000000000000000000cba8f8b579e7ec200cdc7eb487eada3100d769d9cf905089700d5a11e7cd764b0f00d72d243a883cf9900d552674789ca10e00d5c97f26951785300d3dd93ab0e1ea6700d52f3e2b06d060600d31117eb753aacb00d321f8dd42e2a7f00cf45efdda331a7800cb355ceda1410e900c5376892d757633⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨482,81741,0xd181158211177db000000000000000000000000000000000000cf6bc4bb77c842e000000000000000000000000000000000000c97aedbf7f5c8b800d7eb93942ca886400d394bba714bfb2300d77be78f77aed0e00d330f2b0ff9691b00d7083981dea812600d1862c0fade626500d539b82a1db014a00cf865722d14bb8800d1ff547068756a400cb5d374e66e985b00cb031ae65ea871300c170d8567181160000000000000000000000000000000000000d17800367f0f1bb000000000000000000000000000000000000cf5fe32864396ba000000000000000000000000000000000000c951eb235ef653100d565a154afaf33500d38d4999e26311e00d515a6e5acce38d00d32ad8f71c9eded00d3838b8df17181d00d17d08f0fa2957500d1cebc8ed0bf50000cf7a2f8ae8da75e00cf7b3f9dcc058f400cb46512a733b42000c773297dca4a99400c12c776044d7b82⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨453,85991,0xd327ae5fe0bc1b600d13d8fbc422090500d1b3307ffb97d3a00cfc1935288995fe00d11b437c206c76400cf063e3a020a45c00cf34047e4a9da6a00cbc455016a975c700cbb134abd80af4e00c709c3c9c8a853400c397867c1896be200bbdcc0cf2e75674⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨314,89868,0xcb2d7f1f434163700cb36c6bcdd209fd00cb3cdef961a36e000c77d44a133e221f00c7bd3b0bbfdedd500c7e1acf700ab55b70bf8ebf4d9e3e03600c1e99c8624db7fc00c3471338d5e02b000d318b9f44090cb700cdbd3283cf6c55e00d185fe6f101394000cd2a3747086292f00cfd62fb07ced87600cb4105f3e7aaf5400cdc9c37ce5525e600c7f8cd65992c4e000cb09fcbd05ddaba00c3796cb46f5398500c1a80cc8e5acfe900b95284bc130041800cb2e3c6583d790100cb3784031db6cc700cb3d9c3fa2399ab00c77e9fe8b950f6b00c7be9653454db2000c7e3083e861a2a770bf96a3a9ba0b6c100c1ec2ebf02ecf3500c3485c5544e8e4d00d16cfd8dffd2ca400cdbe1d66fbe63ed00cffe364e9b1193700cd2ad72ad79f4d400cf35339c1e88dc800cb41c33a284121e00cd303eb10a96baa00c7fa28ad1e9b22c00c96a9246a0f2b3a00c37ab5d0de5c52100c11d8ee15ce4a2400b95601aee1bcf79⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨428,92789,0xc7660ae7696daaa00c7708e0758fbc680000000000000000000c3d37565cb0131900c50e58afd77848f0000000000000000000bd4a08551e3368400bf4acdec1d9fc6700cf64bd5ff5298c200cb1735279bd994400cde0076507b232900c969d2f7c40337300cd18315805fed5000c777df425f93e8700cb0d6d12718bdb300c526c122145ace400c753dd740362fc000bfd5c66b12df16500bf204ecf14fe82800b5b6d9ffad3a8db0000000000000000000c7679c62d54a36400c77223e34519fe20000000000000000000c3d5a8f94e8787f00c50f806551493350000000000000000000bd49f146f9ae66c00bf4c0427d8d067900cdd0deddf320b7700cb185fc54255fc400cd3ac0883aac55600c96b5671be3ed9800cb712625366242f00c7797819af7de8000c965e8b0965d33200c527f1acf6af9ee00c5c9dc307019ad800bfd73ab124de86400bd86e9a3086a45a00b5aa2c802e3d881⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨455,94084,0xc3af91995dbbd87000000000000000000000000000000000000c131f1724d26de3000000000000000000000000000000000000bb1621556dfbc2000cbacf53a6523ef100c74dce8d7e7c03900cb1d23772248def00c5abbed31e4e4f400c94a1d66372c65400c3b962b44b3117c00c73e114cb4864e900c1581f79e0fd5e400c3992c4e6ec12a100bbf04ac7dd0e1a200bb5ecc90cba513f00b1f1c70ad7c8c29000000000000000000000000000000000000c3ba16d9ac78aa5000000000000000000000000000000000000c13af9e69481cca000000000000000000000000000000000000bb26c437bc46e0300cdeb2a4a7d0ec5300c7553f9f9548ab800cd467d3bc921b0300c5b5526cc7b7b7200cb79fce9a9ecb5700c3c3f004fd022e300c96c318ef43448b00c16140429c585d900c5d482db4e90ed400bd012b4375c8ad400bd91abfb4b2d64800b1ece0d82c6e2f0⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨993,94580,0xcb21ab6ac1824e300c39970798403caa00c97f0064d0a86fe00c30541e17d188a100c7b7fc010abeee700c10c0627f61631b00c5a0d3a421bc7b500bd9503c75d3993900c1fe70acc23650700b7fa9850545c53300b9b3f7d61b34aff00af17117c5c447c9⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨584,100582,0xbd4c8dc985bc19800bd576f763d4d07300bd5e9503692523e00b9897c87e4458d200b9c840cb9625fbe00b9ec0445eb1086e70b1f774f03601a1600b50260b20ce964a00b5547695751c9f600c5c8270bc8b39d000c136d660b46f98700c51b2d9bd64119800bf7369916e74d4900c3305031bf100ec00bd637379770d83200c10bc4fc317c84f00bb015b016a9d91e00bd2b5e90d56d7f500b586b342237200300b51ce05afa5bae300ab97b91730e363b⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨308,101712,0xb98f2034c130a1800b99af79f4ee916c0000000000000000000b5f5660d38bcfee00b71f68488f7bdbf0000000000000000000af803de93f3177d00b160554272987f800c313c62cce966dd00bd70dc9c2e1d46a00c153403f245b83b00bbb56cb8da419c900bf6bd8cc3090b2500b9a3378eff0a0f100bd468f4a72d152700b737d9e2bc7a07800b98e7fe124456f800b1eda79b81d933200b16e324b3e2f7b300a7e4c40c51161c5⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨364,101860,0xb5ef428c1117ecb000000000000000000000000000000000000b351643bc1fe446000000000000000000000000000000000000ad3aef58325830d00bf4c290cb5102ae00b9b8b9dd0c12bbb00bd98d8a47804d7a00b905ebc7098cb2700bbb8faa295cc56d00b5fa4087904f52a00b9904580eb5a1af00b3787ffacb67ff300b5ee9233da8897000af09f520984fff300adacd51fae641fa00a506ba1179fbe4c⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨444,102045,0xbb9656e5bc0c7ff00b70b0656c00e92500b9f2e662a050a2d00b53c7559156d2d700b90b936c0a5b50c00b32f1915b76e4bf00b5dcf1928c96c1100afae56dcfb6698c00b3168ad9aaadd3a00a9fad3cf428bc0100a9d5ae9fb3adf7b009ff6a311ff3211b⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨306,103143,0xaf4a53e6c24b72100af550d9d632b58700af5c18ebbaa1f0900ab7df332051267f00abbacd79773f98a00abdd79c3ef29ed270a3bf9331c565e9a00a5e32da74ea58fb00a7400900ddd81d100b7f38e4a4968d7d00b3435e1340f7ee800b72e89bb74d337a00b17920d5fe0589200b53d8e313a5405a00af60e5804a2cad700b3111cd9a673d4e00abf37a575e0c18800af29fcbb7376dd500a7700b766d7e9bc00a70cd906eec6dd8009d66e4c0be1da95⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨270,104039,0xab8cb118dbba1c600ab986c1708d7ec50000000000000000000a7e6d0fc607256900a91703efd5c01370000000000000000000a16f0ee40b245b600a34c5be85525f7800b52b5a97ff3ba5e00af7f5220a6870b200b3681845e8cac9700adbc8427ea02a5600b179a8a0d47e38200aba097fe0c614cc00af4b4b7017b0f6200a92eb9bb4af2c8100ab8a4d9b7caafb000a3d268d70ff086500a366a0c82dff9c20099c9b0a7ce5bee5⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨336,104113,0xa7ec4ae092ef55b000000000000000000000000000000000000a547f6d2e4bfd8a0000000000000000000000000000000000009f2fecc72478da100b167f3e2fda243f00abc9c99f097263000afb17cfaa5bdb2f00ab0a2b33710ebd200adc96086ba1024600a7f733c06d0c78800ab95f966381057f00a56de9491f0185400a7ea5d65460a2e9009ffa7170ddea980009facb32393a08c30095f8c84f1194694⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104248,0xadb7b10035ad36c00a915328d3bb766700ad083e43d0e1ad600a74197ba2b023f100ab157c77a97125f00a52d9097f480c6e00a7e45d6ecdbc43800a1a39fae4e03c4b00a515990163e0c58009bebe54155c3fe0009bd7fcf9eb9bcea0091c568859dee1af⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104952,0xa14cd7ee43d054700a1570f45e6d0c7500a15de09efcb0077009d83b7189a244c0009dbcf26c8af87e4009ddd4d1f57388240095bc19309b06a7f0097f975a8adee1d7009943ba01597c5ab00ab09ffa289a801500a54e79bf451105400a93cb8c655388f400a37f7994982ae8500a747643afbb2e5200a1626471f52968600a515ddeca190e29009df1a2654bc002900a12e6138bc50a9b009970c186e9a421f0097f0904da1ac6eb008f4b716062b7ae7⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105239,0x9d92b6dbdb1d168009d9e1d10cb63e59000000000000000000099f4d08e419dc28009b1cb109aa618c30000000000000000000936d9caa32b06eb009561881f06d238600a7398a6fd8cc68f00a189ce181bdae4e00a5752240e94ba83009fc3ff4be671fab00a3844cf4a5c897d009da5ef5aa04883700a152fce0791837b009b332740f8cbe0c009d95440860d23f10095e1cf7f2f49b250095518a0d3fef6cd008bafb404579de3a⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104676,0x99e67f4b2c2df490000000000000000000000000000000000009743352a58007da0000000000000000000000000000000000008ff912131ea5cf300a36b2d050dd6bfe009dc872ffb7f32f300a1b28971cad1f8e009d07c10c90887b7009fc84abc98c64530099f10b4b04dafa0009d935b1a89e03b900976837036472f5b0099e437744dbcc440091e40df9cb313d5009119d33fce263f8008374ea79a112740⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104515,0x9f9bc2c0003ae41009b029f7f7f94e7e009dec58441ec99bd00992a5405744a9ac009d00928a9dc0d44009714c52e2b9a3060099b947280f66c97009375254b59fe25f0095df20f4834600c008d37ed53c45458b0089096663968de4f007bcd67ce92bf332⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105746,0x93038873d7032e700931054637a20b9a009317933bf5cbb8d008de72a363f7b776008f33267dd008cf0008f52722f2b5b8f900839182cf0771ffa0087db57e471f3da50089449fdefc7c3d3009bc9ea1f51eaa0000971e2fc3abb383f009b0ce997b917e91009542a132340809b00990df0e0ada7bdf00931c8316a1e9ce20095af144a4abab4a008f663795f7155a100918623ae1cfe70c00897807cbbe37296007fad222fcdb14c400000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,107668,0x8f06e4b6620e9dc008f12863ee37bb61000000000000000000089ef79f7edc28be008b36cb8ce68e22000000000000000000007f2e6f61ccb5cf00083ea28c0c0673dd0097e23622e9f005a00932b15c5b1c37f4009715afe24aa215b009149f4837e366830095105f7673c6fd7008f1a3f1cba4f6ed0091ae1ca17fd1f64008b5db0c5360fd2f008da2fb19d71f3ec00858414c51d116be0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,108920,0x8b0c15f86b7b57600000000000000000000000000000000000087123f3b6c7c3190000000000000000000000000000000000007b37dc929ffd0200093e892ecf5d9379008f2d8aa9c7c51b20093162e193dedac6008d48cf268bce41500910dc9856d30edb008b1561f7bcbd22e008da74fc4a67d59800874d02c4c35b01b0089a03411473f8e3008124fcae0154bff0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,109879,0x8fe3243a30da400008b2911f49aece07008f103075b3d64f700893fe8c55a6e832008d032dc92702bff0087065bb5ca575650089865274ab20cca0083181a1a1305a980085527f9baeae295007774d2ca35b99020000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 6928593827490953886028646401507114616986264595405005942237133720

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K2N57
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
